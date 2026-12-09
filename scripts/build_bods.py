import csv
import datetime
import io
import json
import os
import re
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path
from zoneinfo import ZoneInfo

# ==============================================================================
# UKBus BODS GTFS Builder v3.0
# ------------------------------------------------------------------------------
# Upgrades:
#   1. Full 7-day independent schedules (Mon..Sun bitmask) following UK calendar
#      + calendar_dates exceptions (Bank Holidays, school terms/holidays,
#      Fri-only late buses, Tue/Thu-only rural buses).
#   2. Exact per-stop departure times for EVERY trip (including mid-route
#      pull-outs and short workings with accurate short destination labels).
#   3. Special detour / branch route variants preserved per direction alongside
#      the main corridor, with automatic distinctive-stop labeling.
#   4. 100% backwards-compatible JSON fields (sched.wk/sat/sun, offsetMins,
#      prefix_index.json, routes_summary.json, stops_grid) so existing UI works
#      without interruption before frontend upgrade.
# ==============================================================================
FEED_SCOPE = os.environ.get("BODS_FEED", "north_west")
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"

OUT_DIR = Path("_site/data")
ROUTES_DIR = OUT_DIR / "routes"
GRID_DIR = OUT_DIR / "stops_grid"

# 7-day bitmask (matches Python weekday(): Mon=0 .. Sun=6)
# Mon=1, Tue=2, Wed=4, Thu=8, Fri=16, Sat=32, Sun=64
DOW_COLS = (
    "monday",
    "tuesday",
    "wednesday",
    "thursday",
    "friday",
    "saturday",
    "sunday",
)
MASK_WEEKDAYS = 0b0011111  # Mon-Fri
MASK_SAT = 0b0100000       # Sat
MASK_SUN = 0b1000000       # Sun
MASK_ALL_DAYS = 0b1111111

# Bit-packing sentinel for missing departure time (14-bit field: 0..16382 valid)
DEP_NONE = 0x3FFF
MAX_VARIANTS_PER_DIR = 4


def classify_region(lat, lng):
    """Classify UK coordinates into app regions + Bolton quick-filter subregion."""
    if 53.52 <= lat <= 53.64 and -2.56 <= lng <= -2.35:
        return "manchester", "bolton"
    if 53.32 <= lat <= 53.69 and -2.75 <= lng <= -1.95:
        return "manchester", ""
    if 51.28 <= lat <= 51.70 and -0.52 <= lng <= 0.34:
        return "london", ""
    if 52.34 <= lat <= 52.66 and -2.20 <= lng <= -1.42:
        return "west_midlands", ""
    if 55.85 <= lat <= 56.02 and -3.45 <= lng <= -2.98:
        return "edinburgh", ""
    if 51.36 <= lat <= 51.56 and -2.72 <= lng <= -2.45:
        return "bristol", ""
    return "other_uk", ""


def operator_color(op_name):
    """Return (background_hex, text_hex) badge colors matching major UK operators."""
    n = (op_name or "").lower()
    if any(k in n for k in ["bee network", "go north west", "diamond bus north west", "tfgm"]):
        return "#FFCC00", "#111827"
    if "stagecoach" in n:
        return "#0284C7", "#FFFFFF"
    if "transdev" in n or "blackburn" in n or "rosso" in n:
        return "#DC2626", "#FFFFFF"
    if "arriva" in n:
        return "#0D9488", "#FFFFFF"
    if "first" in n:
        return "#7C3AED", "#FFFFFF"
    if "national express" in n:
        return "#E11D48", "#FFFFFF"
    if "lothian" in n:
        return "#8C1D40", "#FFFFFF"
    if "london" in n or "tfl" in n:
        return "#DC241F", "#FFFFFF"
    return "#4F46E5", "#FFFFFF"


def safe_filename(text):
    """Sanitize route_id into a safe URL/filename segment."""
    return re.sub(r"[^A-Za-z0-9_-]", "_", text)[:80]


def parse_time_to_mins(t_str):
    """Convert GTFS HH:MM:SS (including >=24:00:00 night trips) to integer minutes."""
    try:
        parts = t_str.strip().split(":")
        if len(parts) < 2:
            return None
        mins = int(parts[0]) * 60 + int(parts[1])
        return mins if 0 <= mins < DEP_NONE else None
    except Exception:
        return None


def get_next_7_uk_dates():
    """
    Build exact mapping for the next 7 days in Europe/London timezone:
    - date_to_bit[YYYYMMDD] -> 1 << weekday (Mon=1 .. Sun=64)
    - iso_dates_by_dow[wd]  -> 'YYYY-MM-DD'
    """
    today_uk = datetime.datetime.now(ZoneInfo("Europe/London")).date()
    date_to_bit = {}
    iso_dates_by_dow = {}
    for offset in range(7):
        d = today_uk + datetime.timedelta(days=offset)
        wd = d.weekday()  # 0=Mon .. 6=Sun
        date_to_bit[d.strftime("%Y%m%d")] = 1 << wd
        iso_dates_by_dow[str(wd)] = d.isoformat()
    return today_uk.strftime("%Y%m%d"), date_to_bit, iso_dates_by_dow


def parse_service_calendars(zf, today_str, date_to_bit):
    """
    Parse calendar.txt and calendar_dates.txt into:
    - strict_masks[sid]:   7-bit mask active across the exact next 7 UK dates
    - fallback_masks[sid]: day-of-week flags ignoring expired date windows
    - intentional_future_or_exc: set of service_ids that have future validity
      or explicit date exceptions (so school holidays accurately show no service
      instead of falling back to term-time buses).
    """
    strict_masks = defaultdict(int)
    fallback_masks = defaultdict(int)
    intentional_sids = set()
    names = set(zf.namelist())

    if "calendar.txt" in names:
        with zf.open("calendar.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                sid = (row.get("service_id") or "").strip()
                if not sid:
                    continue
                start_d = (row.get("start_date") or "").strip()
                end_d = (row.get("end_date") or "").strip()

                day_mask = 0
                for wd, col in enumerate(DOW_COLS):
                    if row.get(col) == "1":
                        day_mask |= (1 << wd)

                fallback_masks[sid] |= day_mask

                if start_d and end_d:
                    if end_d >= today_str:
                        intentional_sids.add(sid)
                    s_mask = 0
                    for dt_str, bit in date_to_bit.items():
                        if (day_mask & bit) and (start_d <= dt_str <= end_d):
                            s_mask |= bit
                    strict_masks[sid] |= s_mask

    if "calendar_dates.txt" in names:
        with zf.open("calendar_dates.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                sid = (row.get("service_id") or "").strip()
                dt_str = (row.get("date") or "").strip()
                ex_type = (row.get("exception_type") or "").strip()
                if not sid or len(dt_str) != 8:
                    continue

                if dt_str >= today_str:
                    intentional_sids.add(sid)

                target_bit = date_to_bit.get(dt_str, 0)
                if target_bit:
                    if ex_type == "1":
                        strict_masks[sid] |= target_bit
                        fallback_masks[sid] |= target_bit
                    elif ex_type == "2":
                        strict_masks[sid] &= ~target_bit
                elif ex_type == "1":
                    try:
                        wd = datetime.date(
                            int(dt_str[:4]), int(dt_str[4:6]), int(dt_str[6:8])
                        ).weekday()
                        fallback_masks[sid] |= (1 << wd)
                    except Exception:
                        pass

    return strict_masks, fallback_masks, intentional_sids


def match_subsequence(sub_seq, main_seq):
    """
    Check if stop_idx sequence `sub_seq` is an ordered subsequence of `main_seq`.
    Returns list of matched indices in `main_seq` (same length as `sub_seq`),
    or None if `sub_seq` visits any stop not present in `main_seq` in order.
    """
    m_len = len(main_seq)
    matched = []
    mi = 0
    for s_idx in sub_seq:
        while mi < m_len and main_seq[mi] != s_idx:
            mi += 1
        if mi >= m_len:
            return None
        matched.append(mi)
        mi += 1
    return matched


def pick_distinctive_stop_name(var_seq, main_seq, stops_list):
    """
    Find the most informative stop name unique to a special detour variant
    (prioritizing schools, hospitals, stations, retail/business parks).
    """
    main_names = {stops_list[idx]["name"].lower() for idx in main_seq}
    unique_names = []
    seen = set()
    for idx in var_seq:
        nm = stops_list[idx]["name"]
        nl = nm.lower()
        if nl not in main_names and nl not in seen:
            seen.add(nl)
            unique_names.append(nm)

    if not unique_names:
        return ""

    priority_keywords = (
        "school", "academy", "college", "university", "hospital",
        "infirmary", "station", "interchange", "airport", "retail",
        "industrial", "business park", "centre", "center", "village",
    )
    for nm in unique_names:
        nl = nm.lower()
        if any(k in nl for k in priority_keywords):
            return nm

    # Otherwise pick the middle unique stop (most representative of the detour)
    return unique_names[len(unique_names) // 2]


def estimate_headway(sched_dict):
    """Estimate typical daytime headway (minutes) purely as metadata."""
    for key in ("wk", "sat", "sun"):
        daytime = [m for m in sched_dict.get(key, []) if 420 <= m <= 1140]
        if len(daytime) >= 3:
            gaps = sorted(
                daytime[i + 1] - daytime[i]
                for i in range(len(daytime) - 1)
                if daytime[i + 1] > daytime[i]
            )
            if gaps:
                mid = gaps[len(gaps) // 2]
                return max(3, min(120, mid))
    return 15


def build_direction_object(
    dir_id,
    is_variant,
    rep_seq,
    member_patterns,
    patterns_data,
    stops_list,
    main_seq=None,
    main_headsign="",
):
    """
    Merge a representative pattern + all its subsequence patterns (mid-route
    pull-outs & short workings) into a single clean direction object with:
      - Exact per-stop departure tuples [mins, dowMask] or [mins, dowMask, shortDestIdx]
      - Median stop-to-stop offsetMins (for live GPS ETA interpolation)
      - Backwards-compatible sched: { wk, sat, sun }
      - Distinctive variant metadata if is_variant is True
    """
    m_len = len(rep_seq)
    rep_last_idx = rep_seq[-1]
    rep_last_name = stops_list[rep_last_idx]["name"]

    # Choose most common non-empty headsign among full-length trips in this cluster
    headsign_counts = defaultdict(int)
    for pat_seq in member_patterns:
        if pat_seq[-1] == rep_last_idx:
            for headsign, weight in patterns_data[pat_seq]["headsigns"].items():
                if headsign:
                    headsign_counts[headsign] += weight
    if headsign_counts:
        headsign = max(headsign_counts.items(), key=lambda x: x[1])[0]
    else:
        headsign = rep_last_name

    # Collect per-stop exact departures & travel-time offsets
    # stop_deps[m_idx][(dep_mins, short_dest_idx)] |= dow_mask
    stop_deps = [defaultdict(int) for _ in range(m_len)]
    offset_samples = [[] for _ in range(m_len)]
    short_dests = []
    short_dest_to_idx = {}

    def get_short_dest_idx(dest_name):
        if dest_name not in short_dest_to_idx:
            short_dest_to_idx[dest_name] = len(short_dests)
            short_dests.append(dest_name)
        return short_dest_to_idx[dest_name]

    total_weekly_runs = 0
    for pat_seq in member_patterns:
        matched_indices = match_subsequence(pat_seq, rep_seq)
        if matched_indices is None:
            continue

        is_short = (
            matched_indices[-1] < m_len - 1
            and stops_list[pat_seq[-1]]["name"].lower() != rep_last_name.lower()
            and stops_list[pat_seq[-1]]["name"].lower() != headsign.lower()
        )
        short_idx = get_short_dest_idx(stops_list[pat_seq[-1]]["name"]) if is_short else None

        for trip_mask, dep_times in patterns_data[pat_seq]["trips"]:
            if trip_mask:
                total_weekly_runs += trip_mask.bit_count()

            # Collect offset samples from trips starting at stop 0
            t0 = dep_times[0] if (matched_indices[0] == 0 and dep_times[0] is not None) else None

            for p_i, m_i in enumerate(matched_indices):
                dm = dep_times[p_i]
                if dm is None:
                    continue
                if trip_mask:
                    stop_deps[m_i][(dm, short_idx)] |= trip_mask
                if t0 is not None and dm >= t0 and (dm - t0) <= 240:
                    offset_samples[m_i].append(dm - t0)

    # Assemble stops array with accurate median offsetMins + exact per-stop times `t`
    stops_out = []
    last_offset = 0
    for m_i, s_idx in enumerate(rep_seq):
        st = stops_list[s_idx]
        if offset_samples[m_i]:
            samples = sorted(offset_samples[m_i])
            offset = samples[len(samples) // 2]
            if offset < last_offset:
                offset = last_offset
        else:
            offset = 0 if m_i == 0 else last_offset + 2
        last_offset = min(offset, 240)

        # Compact sorted departure entries for this stop:
        # [mins, dowMask] or [mins, dowMask, shortDestIdx]
        raw_items = sorted(
            stop_deps[m_i].items(),
            key=lambda kv: (kv[0][0], -1 if kv[0][1] is None else kv[0][1]),
        )
        t_entries = []
        for (dm, s_dest_i), mask in raw_items:
            if mask == 0:
                continue
            if s_dest_i is None:
                t_entries.append([dm, mask])
            else:
                t_entries.append([dm, mask, s_dest_i])

        stops_out.append({
            "id": st["id"],
            "name": st["name"],
            "indicator": st["ind"] or f"Stop {m_i + 1}",
            "lat": st["lat"],
            "lng": st["lng"],
            "offsetMins": last_offset,
            "t": t_entries,
        })

    # Build backwards-compatible sched { wk, sat, sun } from origin stop (or earliest non-empty stop)
    wk_set, sat_set, sun_set = set(), set(), set()
    source_stop = next((s for s in stops_out if s["t"]), None)
    if source_stop:
        adj = source_stop["offsetMins"]
        for entry in source_stop["t"]:
            dep_adj = max(0, entry[0] - adj)
            mask = entry[1]
            if mask & MASK_WEEKDAYS:
                wk_set.add(dep_adj)
            if mask & MASK_SAT:
                sat_set.add(dep_adj)
            if mask & MASK_SUN:
                sun_set.add(dep_adj)

    sched_out = {
        "wk": sorted(wk_set),
        "sat": sorted(sat_set),
        "sun": sorted(sun_set),
    }

    via_mid = stops_out[m_len // 2]["name"] if m_len > 2 else ""

    dir_obj = {
        "dirId": dir_id,
        "isVariant": is_variant,
        "headsign": headsign,
        "via": via_mid,
        "headwayMins": estimate_headway(sched_out),
        "weeklyRuns": total_weekly_runs,
        "sched": sched_out,
        "stops": stops_out,
    }

    if short_dests:
        dir_obj["shortDests"] = short_dests

    if is_variant and main_seq is not None:
        distinct_stop = pick_distinctive_stop_name(rep_seq, main_seq, stops_list)
        if distinct_stop:
            dir_obj["variantStop"] = distinct_stop
        elif headsign.lower() != main_headsign.lower():
            dir_obj["variantStop"] = headsign

    return dir_obj


def main():
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)
    GRID_DIR.mkdir(parents=True, exist_ok=True)

    today_str, date_to_bit, iso_dates_by_dow = get_next_7_uk_dates()
    print(f"Building 7-day UK schedule starting {today_str} ({iso_dates_by_dow})")

    zip_path = Path("bods_gtfs.zip")
    print(f"Downloading BODS GTFS ({FEED_SCOPE}) from {GTFS_URL} ...")
    req = urllib.request.Request(GTFS_URL, headers={"User-Agent": "UKBus-PWA-Builder/3.0"})
    with urllib.request.urlopen(req, timeout=240) as resp, open(zip_path, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    print(f"Downloaded {zip_path.stat().st_size / (1024 * 1024):.1f} MB")

    with zipfile.ZipFile(zip_path, "r") as zf:
        # 1. Agencies
        agencies = {}
        with zf.open("agency.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                agencies[row["agency_id"]] = row.get("agency_name", "UK Bus").strip()

        # 2. Exact 7-day Service Calendars (Mon..Sun independent + exceptions)
        strict_masks, fallback_masks, intentional_sids = parse_service_calendars(
            zf, today_str, date_to_bit
        )
        print(f"Parsed {len(fallback_masks)} service calendars ({len(intentional_sids)} current/future)")

        # 3. Stops (indexed by compact integer ID to minimize RAM)
        stops_list = []
        stop_id_to_idx = {}
        with zf.open("stops.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                try:
                    lat = round(float(row["stop_lat"]), 5)
                    lng = round(float(row["stop_lon"]), 5)
                except Exception:
                    continue
                sid = row["stop_id"]
                if sid in stop_id_to_idx:
                    continue
                name = row.get("stop_name", "").strip()
                ind = (row.get("platform_code") or row.get("stop_code") or "").strip()
                stop_id_to_idx[sid] = len(stops_list)
                stops_list.append({
                    "id": sid,
                    "name": name,
                    "ind": ind[:18],
                    "lat": lat,
                    "lng": lng,
                })
        print(f"Loaded {len(stops_list)} stops")

        # 4. Routes
        routes_meta = {}
        with zf.open("routes.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                num = (row.get("route_short_name") or "").strip()
                if not num:
                    continue
                routes_meta[row["route_id"]] = {
                    "route_id": row["route_id"],
                    "number": num,
                    "operator": agencies.get(row.get("agency_id", ""), "UK Bus"),
                    "long_name": (row.get("route_long_name") or "").strip(),
                }
        print(f"Loaded {len(routes_meta)} raw routes")

        # 5. Trips (2-stage filtering so active trips are 100% preserved while
        #    suspended/school-holiday routes still retain geometry for browsing)
        raw_trips = []
        route_dir_has_strict = set()
        route_dir_has_intentional = set()

        with zf.open("trips.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                rid = row.get("route_id")
                if rid not in routes_meta:
                    continue
                tid = row["trip_id"]
                d_id = "1" if str(row.get("direction_id", "0")) == "1" else "0"
                srv_id = (row.get("service_id") or "").strip()
                headsign = (row.get("trip_headsign") or "").strip()

                s_mask = strict_masks.get(srv_id, 0)
                f_mask = fallback_masks.get(srv_id, 0) or MASK_ALL_DAYS

                key = (rid, d_id)
                if s_mask:
                    route_dir_has_strict.add(key)
                if srv_id in intentional_sids:
                    route_dir_has_intentional.add(key)

                raw_trips.append((tid, rid, d_id, s_mask, f_mask, headsign))

        # Decide final effective 7-day mask per trip:
        # - If (rid, d_id) has active trips in the next 7 days -> keep ONLY active trips
        # - If (rid, d_id) has 0 active trips but IS intentionally scheduled (e.g. school holiday)
        #   -> keep up to 4 geometry trips with mask=0 (accurately shows "No service today")
        # - Only if feed dates are completely expired -> keep fallback trips
        trips_keep = {}  # tid -> (rid, d_id, effective_mask, headsign)
        inactive_geom_counts = defaultdict(int)

        for tid, rid, d_id, s_mask, f_mask, headsign in raw_trips:
            key = (rid, d_id)
            if key in route_dir_has_strict:
                if s_mask:
                    trips_keep[tid] = (rid, d_id, s_mask, headsign)
            elif key in route_dir_has_intentional:
                if inactive_geom_counts[key] < 4:
                    inactive_geom_counts[key] += 1
                    trips_keep[tid] = (rid, d_id, 0, headsign)
            else:
                trips_keep[tid] = (rid, d_id, f_mask, headsign)

        del raw_trips
        print(f"Selected {len(trips_keep)} trips for full stop-time extraction")

        # 6. Stream stop_times.txt line-by-line using compact 64-bit packed ints
        #    packed = (seq << 34) | (stop_idx << 14) | dep_val
        trip_packed_stops = defaultdict(list)

        with zf.open("stop_times.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                tid = row.get("trip_id")
                if tid not in trips_keep:
                    continue
                s_idx = stop_id_to_idx.get(row.get("stop_id"))
                if s_idx is None:
                    continue
                try:
                    seq = int(row.get("stop_sequence", 0))
                    if seq < 0:
                        seq = 0
                    elif seq > 65535:
                        seq = 65535
                except Exception:
                    seq = 0

                dep_m = parse_time_to_mins(
                    row.get("departure_time") or row.get("arrival_time") or ""
                )
                dep_val = DEP_NONE if dep_m is None else dep_m
                trip_packed_stops[tid].append((seq << 34) | (s_idx << 14) | dep_val)

        print(f"Extracted stop sequences for {len(trip_packed_stops)} trips")

    # 7. Group trips into unique stop-sequence patterns per (route_id, direction_id)
    #    patterns_by_rd[(rid, d_id)][pat_tuple] = {
    #        "weight": total_weekly_runs,
    #        "trips": [(mask, dep_tuple), ...],
    #        "headsigns": defaultdict(int)
    #    }
    patterns_by_rd = defaultdict(dict)

    for tid, packed_list in trip_packed_stops.items():
        if len(packed_list) < 2:
            continue
        packed_list.sort()
        rid, d_id, mask, headsign = trips_keep[tid]

        pat_seq = tuple((p >> 14) & 0xFFFFF for p in packed_list)
        dep_tuple = tuple(
            None if (p & 0x3FFF) == DEP_NONE else (p & 0x3FFF)
            for p in packed_list
        )

        rd_map = patterns_by_rd[(rid, d_id)]
        entry = rd_map.get(pat_seq)
        if entry is None:
            entry = {"weight": 0, "trips": [], "headsigns": defaultdict(int)}
            rd_map[pat_seq] = entry

        w = mask.bit_count() if mask else 0
        entry["weight"] += w
        entry["trips"].append((mask, dep_tuple))
        if headsign:
            entry["headsigns"][headsign] += max(1, w)

    del trip_packed_stops
    del trips_keep

    # 8. Cluster patterns per (route_id, direction_id) into:
    #    - 1 Main Corridor (absorbing all mid-route pull-outs & short workings!)
    #    - Up to MAX_VARIANTS_PER_DIR Special Detour Variants (e.g. school/hospital detours)
    routes_dirs = defaultdict(lambda: {"main": [], "variants": []})

    for (rid, d_id), rd_map in patterns_by_rd.items():
        if not rd_map:
            continue

        max_weight = max(v["weight"] for v in rd_map.values())
        freq_threshold = max_weight * 0.20

        # Pick longest pattern among reasonably frequent patterns (>= 20% of max freq)
        frequent_pats = [p for p, v in rd_map.items() if v["weight"] >= freq_threshold]
        main_seq = max(frequent_pats, key=lambda p: (len(p), rd_map[p]["weight"]))

        main_members = [main_seq]
        remaining = []
        for pat_seq in rd_map:
            if pat_seq == main_seq:
                continue
            if match_subsequence(pat_seq, main_seq) is not None:
                main_members.append(pat_seq)
            else:
                remaining.append(pat_seq)

        main_dir_obj = build_direction_object(
            dir_id=d_id,
            is_variant=False,
            rep_seq=main_seq,
            member_patterns=main_members,
            patterns_data=rd_map,
            stops_list=stops_list,
        )
        routes_dirs[rid]["main"].append(main_dir_obj)

        # Cluster any remaining genuine detour / branch patterns
        remaining.sort(key=lambda p: (rd_map[p]["weight"], len(p)), reverse=True)
        var_count = 0
        while remaining and var_count < MAX_VARIANTS_PER_DIR:
            # Prefer longest variant among top remaining patterns of similar weight
            top_w = rd_map[remaining[0]]["weight"]
            top_cands = [p for p in remaining if rd_map[p]["weight"] >= top_w * 0.5]
            var_rep = max(top_cands, key=lambda p: (len(p), rd_map[p]["weight"]))

            var_members = [var_rep]
            next_remaining = []
            for p in remaining:
                if p == var_rep:
                    continue
                if match_subsequence(p, var_rep) is not None:
                    var_members.append(p)
                else:
                    next_remaining.append(p)

            var_dir_obj = build_direction_object(
                dir_id=d_id,
                is_variant=True,
                rep_seq=var_rep,
                member_patterns=var_members,
                patterns_data=rd_map,
                stops_list=stops_list,
                main_seq=main_seq,
                main_headsign=main_dir_obj["headsign"],
            )
            routes_dirs[rid]["variants"].append(var_dir_obj)
            var_count += 1
            remaining = next_remaining

    del patterns_by_rd

    # 9. Write JSON outputs (routes/<id>.json, prefix_index.json, routes_summary.json,
    #    stops_grid, and meta.json)
    route_summaries = []
    prefix_index_records = []
    grid_buckets = defaultdict(list)

    written = 0
    total_variants_written = 0

    for rid, grouped in routes_dirs.items():
        meta = routes_meta[rid]
        main_dirs = sorted(grouped["main"], key=lambda d: d["dirId"])
        var_dirs = sorted(
            grouped["variants"],
            key=lambda d: (d["dirId"], -d.get("weeklyRuns", 0)),
        )
        if not main_dirs:
            continue

        # Place Main directions FIRST (index 0, 1) for full backwards compatibility,
        # followed by any special detour variants (marked isVariant: true)
        directions_out = main_dirs + var_dirs
        total_variants_written += len(var_dirs)

        sample_coords = []
        min_lat, max_lat = 90.0, -90.0
        min_lng, max_lng = 180.0, -180.0

        for d_obj in directions_out:
            d_stops = d_obj["stops"]
            for idx, st in enumerate(d_stops):
                lat, lng = st["lat"], st["lng"]
                if lat < min_lat:
                    min_lat = lat
                if lat > max_lat:
                    max_lat = lat
                if lng < min_lng:
                    min_lng = lng
                if lng > max_lng:
                    max_lng = lng
                if not d_obj["isVariant"] and (idx == 0 or idx == len(d_stops) // 2):
                    sample_coords.append((lat, lng))

        if not sample_coords:
            continue

        region, subregion = "other_uk", ""
        for lat, lng in sample_coords:
            r_c, sub_c = classify_region(lat, lng)
            if sub_c == "bolton":
                region, subregion = r_c, sub_c
                break
            if region == "other_uk" and r_c != "other_uk":
                region, subregion = r_c, sub_c

        bg, fg = operator_color(meta["operator"])
        clean_id = f"bods-{safe_filename(rid)}"
        route_obj = {
            "v": 2,
            "id": clean_id,
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
            "operator": meta["operator"],
            "color": bg,
            "textColor": fg,
            "generatedDate": today_str,
            "directions": directions_out,
        }

        with open(ROUTES_DIR / f"{clean_id}.json", "w", encoding="utf-8") as f:
            json.dump(route_obj, f, ensure_ascii=False, separators=(",", ":"))

        route_summaries.append({
            "id": clean_id,
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
            "operator": meta["operator"],
            "color": bg,
            "textColor": fg,
            "out": main_dirs[0]["headsign"],
            "in": main_dirs[1]["headsign"] if len(main_dirs) > 1 else "",
            "variants": len(var_dirs),
            "bbox": [round(min_lat, 4), round(min_lng, 4), round(max_lat, 4), round(max_lng, 4)],
        })

        prefix_index_records.append({
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
        })

        # Spatial grid tiles for main corridors
        for d_idx, d_obj in enumerate(main_dirs):
            for st in d_obj["stops"]:
                b_lat = round(st["lat"] * 20) / 20
                b_lng = round(st["lng"] * 20) / 20
                b_key = f"{b_lat:.2f}_{b_lng:.2f}"
                if len(grid_buckets[b_key]) < 450:
                    grid_buckets[b_key].append({
                        "rid": clean_id,
                        "num": meta["number"],
                        "col": bg,
                        "fg": fg,
                        "d": d_idx,
                        "hs": d_obj["headsign"],
                        "sid": st["id"],
                        "sn": st["name"],
                        "ind": st["indicator"],
                        "lat": st["lat"],
                        "lng": st["lng"],
                        "off": st["offsetMins"],
                    })

        written += 1

    with open(OUT_DIR / "meta.json", "w", encoding="utf-8") as f:
        json.dump(
            {
                "version": 2,
                "feed": FEED_SCOPE,
                "generatedDate": today_str,
                "weekDates": iso_dates_by_dow,
                "routesCount": written,
                "variantsCount": total_variants_written,
            },
            f,
            ensure_ascii=False,
            separators=(",", ":"),
        )

    with open(OUT_DIR / "prefix_index.json", "w", encoding="utf-8") as f:
        json.dump(prefix_index_records, f, ensure_ascii=False, separators=(",", ":"))

    with open(OUT_DIR / "routes_summary.json", "w", encoding="utf-8") as f:
        json.dump(route_summaries, f, ensure_ascii=False, separators=(",", ":"))

    for b_key, items in grid_buckets.items():
        with open(GRID_DIR / f"{b_key}.json", "w", encoding="utf-8") as f:
            json.dump(items, f, ensure_ascii=False, separators=(",", ":"))

    print(
        f"DONE! Written {written} routes (+{total_variants_written} special detour variants, "
        f"7-day independent per-stop timetables), {len(prefix_index_records)} prefix records, "
        f"{len(grid_buckets)} nearby tiles."
    )


if __name__ == "__main__":
    main()
