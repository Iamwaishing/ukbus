from array import array
import csv
import datetime
import gc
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
# UKBus BODS GTFS Builder v3.1 (All-UK Complete Low-RAM Edition)
# ------------------------------------------------------------------------------
# Features:
#   1. Full 7-day independent schedules (Mon..Sun bitmask) following UK calendar
#      + calendar_dates exceptions (Bank Holidays, school terms/holidays,
#      Fri-only late buses, Tue/Thu-only rural buses).
#   2. Exact per-stop departure times for EVERY trip (including mid-route
#      pull-outs and short workings with accurate short destination labels).
#   3. Special detour / branch route variants preserved per direction alongside
#      the main corridor, with automatic distinctive-stop labeling.
#   4. Low-RAM C-array packing + full-corridor stop region classification so
#      BODS_FEED="all" (entire UK) builds reliably within GitHub Actions RAM.
# ==============================================================================
FEED_SCOPE = os.environ.get("BODS_FEED", "all")
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"

OUT_DIR = Path("_site/data")
ROUTES_DIR = OUT_DIR / "routes"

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

# 16-bit sentinel for missing departure time inside array('H') (0..65534 valid)
DEP_NONE = 0xFFFF
MAX_VARIANTS_PER_DIR = 4


def classify_region(lat, lng):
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
    return re.sub(r"[^A-Za-z0-9_-]", "_", text)[:80]


def parse_time_to_mins(t_str):
    if not t_str:
        return None
    parts = t_str.strip().split(":")
    if len(parts) < 2:
        return None
    try:
        mins = int(parts[0]) * 60 + int(parts[1])
        if 0 <= mins < DEP_NONE:
            return mins
        return None
    except Exception:
        return None


def get_next_7_uk_dates():
    try:
        tz = ZoneInfo("Europe/London")
        today = datetime.datetime.now(tz).date()
    except Exception:
        today = datetime.datetime.now(datetime.timezone.utc).date()

    today_str = today.strftime("%Y%m%d")
    date_to_bit = {}
    date_list = []
    iso_dates_by_dow = {}

    for offset in range(7):
        d = today + datetime.timedelta(days=offset)
        d_str = d.strftime("%Y%m%d")
        py_wd = d.weekday()  # Mon=0 .. Sun=6
        bit = 1 << py_wd
        date_to_bit[d_str] = bit
        date_list.append((d_str, py_wd, bit))
        iso_dates_by_dow[str(py_wd)] = d.isoformat()

    return today_str, date_to_bit, date_list, iso_dates_by_dow


def interpolate_dep_times(dep_arr):
    """Fill occasional missing intermediate GTFS stop times via linear interpolation."""
    n = len(dep_arr)
    last_valid = -1
    for i in range(n):
        if dep_arr[i] != DEP_NONE:
            if last_valid >= 0 and i > last_valid + 1:
                t_a = dep_arr[last_valid]
                t_b = dep_arr[i]
                span = i - last_valid
                if t_b >= t_a:
                    for k in range(last_valid + 1, i):
                        dep_arr[k] = t_a + round((t_b - t_a) * (k - last_valid) / span)
            last_valid = i


def match_subsequence(sub_seq, main_seq, main_set):
    """Return index mapping if sub_seq is an ordered subsequence of main_seq, else None."""
    if len(sub_seq) > len(main_seq):
        return None
    for s in sub_seq:
        if s not in main_set:
            return None
    matched = []
    m_idx = 0
    m_len = len(main_seq)
    for s in sub_seq:
        while m_idx < m_len and main_seq[m_idx] != s:
            m_idx += 1
        if m_idx == m_len:
            return None
        matched.append(m_idx)
        m_idx += 1
    return matched


def pick_corridor_anchor(candidate_seqs, patterns_data):
    """
    Pick the best anchor stop sequence from candidate_seqs:
    Start with the highest-weight pattern, then promote to a longer superset
    corridor if one runs regularly (>=10% of peak weight) so full trips and
    short workings merge cleanly into one corridor.
    """
    heaviest = max(
        candidate_seqs,
        key=lambda seq: (patterns_data[seq]["weight"], len(seq)),
    )
    peak_w = patterns_data[heaviest]["weight"]
    min_superset_w = max(1, int(peak_w * 0.10)) if peak_w > 0 else 0

    best_anchor = heaviest
    for seq in candidate_seqs:
        if len(seq) <= len(best_anchor):
            continue
        if patterns_data[seq]["weight"] < min_superset_w:
            continue
        if match_subsequence(heaviest, seq, set(seq)) is not None:
            if len(seq) > len(best_anchor) or (
                len(seq) == len(best_anchor)
                and patterns_data[seq]["weight"] > patterns_data[best_anchor]["weight"]
            ):
                best_anchor = seq
    return best_anchor


def build_corridor_direction(
    dir_id_int,
    anchor_seq,
    member_mappings,
    patterns_data,
    stops_list,
    is_variant=False,
    main_stop_set=None,
):
    """Build a single direction/variant object with exact per-stop 7-day schedules."""
    n_stops = len(anchor_seq)
    stop_deps = [defaultdict(int) for _ in range(n_stops)]
    offset_samples = [[] for _ in range(n_stops)]
    headsign_counts = defaultdict(int)
    short_dests = []
    short_dest_idx_map = {}
    total_weekly_runs = 0

    anchor_end_name = stops_list[anchor_seq[-1]][1]

    for pat_seq, matched_indices in member_mappings:
        pdata = patterns_data[pat_seq]
        for hs, cnt in pdata["headsigns"].items():
            headsign_counts[hs] += cnt

        is_short = matched_indices[-1] < (n_stops - 1)
        short_idx = -1
        if is_short:
            end_name = stops_list[pat_seq[-1]][1]
            if end_name and end_name.lower() != anchor_end_name.lower():
                if end_name not in short_dest_idx_map:
                    short_dest_idx_map[end_name] = len(short_dests)
                    short_dests.append(end_name)
                short_idx = short_dest_idx_map[end_name]

        for trip_mask, dep_times in pdata["trips"]:
            if trip_mask:
                total_weekly_runs += trip_mask.bit_count()

            t0 = dep_times[0] if (matched_indices[0] == 0 and dep_times[0] != DEP_NONE) else None

            for p_i, m_i in enumerate(matched_indices):
                dm = dep_times[p_i]
                if dm == DEP_NONE:
                    continue
                if trip_mask:
                    stop_deps[m_i][(dm, short_idx)] |= trip_mask
                if t0 is not None and dm >= t0 and (dm - t0) <= 240:
                    offset_samples[m_i].append(dm - t0)

    # Determine dominant headsign
    if headsign_counts:
        headsign = max(headsign_counts.items(), key=lambda x: x[1])[0]
    else:
        headsign = anchor_end_name

    # Remove any short_dest identical to the chosen headsign
    hs_lower = headsign.lower()

    # Build stops_out with median offsetMins and compact per-stop departure list `t`
    stops_out = []
    prev_offset = 0
    for idx, s_idx in enumerate(anchor_seq):
        sid, sname, sind, slat, slng = stops_list[s_idx]
        samples = offset_samples[idx]
        if samples:
            samples.sort()
            off = samples[len(samples) // 2]
            if off < prev_offset:
                off = prev_offset
        else:
            off = 0 if idx == 0 else prev_offset + 2
        off = min(off, 240)
        prev_offset = off

        # Pack per-stop departures: [depMins, dowMask] or [depMins, dowMask, shortDestIdx]
        raw_map = stop_deps[idx]
        merged_t = defaultdict(int)
        for (dm, s_i), mask in raw_map.items():
            if not mask:
                continue
            eff_si = s_i
            if eff_si >= 0 and short_dests[eff_si].lower() == hs_lower:
                eff_si = -1
            merged_t[(dm, eff_si)] |= mask

        t_list = []
        for (dm, eff_si), mask in sorted(merged_t.items(), key=lambda x: (x[0][0], x[0][1])):
            if eff_si >= 0:
                t_list.append([dm, mask, eff_si])
            else:
                t_list.append([dm, mask])

        stops_out.append({
            "id": sid,
            "name": sname,
            "indicator": sind,
            "lat": slat,
            "lng": slng,
            "offsetMins": off,
            "t": t_list,
        })

    # Backwards-compatible stop-0 summary schedule (wk/sat/sun) + typical headway
    wk_set, sat_set, sun_set = set(), set(), set()
    for entry in stops_out[0]["t"]:
        dm, mask = entry[0], entry[1]
        if mask & MASK_WEEKDAYS:
            wk_set.add(dm)
        if mask & MASK_SAT:
            sat_set.add(dm)
        if mask & MASK_SUN:
            sun_set.add(dm)

    wk_list = sorted(wk_set)
    day_deps = [m for m in wk_list if 480 <= m <= 1080]
    if len(day_deps) >= 2:
        gaps = [day_deps[i + 1] - day_deps[i] for i in range(len(day_deps) - 1) if 1 <= (day_deps[i + 1] - day_deps[i]) <= 120]
        headway = sorted(gaps)[len(gaps) // 2] if gaps else 15
    else:
        headway = 30

    via_mid = stops_out[n_stops // 2]["name"] if n_stops > 2 else ""

    variant_stop = ""
    if is_variant and main_stop_set:
        unique_stops = [s_idx for s_idx in anchor_seq if s_idx not in main_stop_set]
        if unique_stops:
            variant_stop = stops_list[unique_stops[len(unique_stops) // 2]][1]

    dir_obj = {
        "dirId": dir_id_int,
        "isVariant": is_variant,
        "weeklyRuns": total_weekly_runs,
        "headsign": headsign,
        "via": via_mid,
        "headwayMins": headway,
        "sched": {
            "wk": wk_list,
            "sat": sorted(sat_set),
            "sun": sorted(sun_set),
        },
        "stops": stops_out,
    }
    if short_dests:
        dir_obj["shortDests"] = short_dests
    if variant_stop:
        dir_obj["variantStop"] = variant_stop

    return dir_obj


def main():
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)

    today_str, date_to_bit, date_list, iso_dates_by_dow = get_next_7_uk_dates()
    print(f"Building 7-day UK schedule starting {today_str} ({iso_dates_by_dow})")

    zip_path = Path("bods_gtfs.zip")
    print(f"Downloading BODS GTFS ({FEED_SCOPE}) from {GTFS_URL} ...")
    req = urllib.request.Request(GTFS_URL, headers={"User-Agent": "UKBus-PWA-Builder/3.1"})
    with urllib.request.urlopen(req, timeout=360) as resp, open(zip_path, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    print(f"Downloaded {zip_path.stat().st_size / (1024*1024):.1f} MB")

    with zipfile.ZipFile(zip_path, "r") as zf:
        zf_names = set(zf.namelist())

        # 1. Agencies
        agencies = {}
        if "agency.txt" in zf_names:
            with zf.open("agency.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    agencies[row["agency_id"]] = (row.get("agency_name") or "UK Bus").strip()

        # 2. 7-Day Service Calendar Bitmasks (calendar.txt + calendar_dates.txt exceptions)
        service_masks = defaultdict(int)
        if "calendar.txt" in zf_names:
            with zf.open("calendar.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    sid = row.get("service_id")
                    start_d = (row.get("start_date") or "").strip()
                    end_d = (row.get("end_date") or "").strip()
                    if not sid or not start_d or not end_d:
                        continue
                    mask = 0
                    for d_str, py_wd, bit in date_list:
                        if start_d <= d_str <= end_d and row.get(DOW_COLS[py_wd]) == "1":
                            mask |= bit
                    if mask:
                        service_masks[sid] |= mask

        if "calendar_dates.txt" in zf_names:
            with zf.open("calendar_dates.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    d_str = (row.get("date") or "").strip()
                    bit = date_to_bit.get(d_str)
                    if bit is None:
                        continue
                    sid = row.get("service_id")
                    if not sid:
                        continue
                    exc = (row.get("exception_type") or "").strip()
                    if exc == "1":
                        service_masks[sid] |= bit
                    elif exc == "2":
                        service_masks[sid] &= ~bit

        active_services = {sid: m for sid, m in service_masks.items() if m}
        del service_masks
        print(f"Resolved {len(active_services)} active services for next 7 days")

        # 3. Stops (compact list of tuples + temporary lookup dict)
        stops_list = []
        stop_id_to_idx = {}
        with zf.open("stops.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                try:
                    lat = round(float(row["stop_lat"]), 5)
                    lng = round(float(row["stop_lon"]), 5)
                except Exception:
                    continue
                sid = row.get("stop_id")
                if not sid or sid in stop_id_to_idx:
                    continue
                name = (row.get("stop_name") or "").strip()
                ind = (row.get("platform_code") or row.get("stop_code") or "").strip()[:24]
                stop_id_to_idx[sid] = len(stops_list)
                stops_list.append((sid, name, ind, lat, lng))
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
                }
        print(f"Loaded {len(routes_meta)} raw routes")

        # 5. Trips: keep ALL trips active in the next 7 days; if a (route, dir) has
        #    0 active trips this week (e.g. school holiday), keep 1 fallback trip so
        #    the route remains searchable and shows "No service today".
        raw_trips = []
        active_rd_present = set()

        with zf.open("trips.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                rid = row.get("route_id")
                if rid not in routes_meta:
                    continue
                tid = row.get("trip_id")
                if not tid:
                    continue
                d_id = 1 if str(row.get("direction_id", "0")).strip() == "1" else 0
                mask = active_services.get(row.get("service_id", ""), 0)
                headsign = (row.get("trip_headsign") or "").strip()
                if mask:
                    active_rd_present.add((rid, d_id))
                    raw_trips.append((tid, rid, d_id, mask, headsign))
                else:
                    raw_trips.append((tid, rid, d_id, 0, headsign))

        del active_services
        trips_keep = {}
        fallback_rd_added = set()
        for tid, rid, d_id, mask, headsign in raw_trips:
            if mask:
                trips_keep[tid] = (rid, d_id, mask, headsign)
            elif (rid, d_id) not in active_rd_present and (rid, d_id) not in fallback_rd_added:
                fallback_rd_added.add((rid, d_id))
                trips_keep[tid] = (rid, d_id, 0, headsign)

        del raw_trips
        del active_rd_present
        del fallback_rd_added
        print(f"Selected {len(trips_keep)} trips for full stop-time extraction")

        # 6. Stream stop_times.txt line-by-line into compact C unsigned 64-bit arrays
        #    packed = (seq << 40) | (stop_idx << 16) | dep_val (saves ~80% RAM on full UK)
        trip_packed_stops = defaultdict(lambda: array("Q"))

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
                    elif seq > 16777215:
                        seq = 16777215
                except Exception:
                    seq = 0

                dep_m = parse_time_to_mins(
                    row.get("departure_time") or row.get("arrival_time") or ""
                )
                dep_val = DEP_NONE if dep_m is None else dep_m
                trip_packed_stops[tid].append((seq << 40) | (s_idx << 16) | dep_val)

        del stop_id_to_idx
        print(f"Extracted stop sequences for {len(trip_packed_stops)} trips")

    # Remove downloaded ZIP immediately to free disk space
    zip_path.unlink(missing_ok=True)

    # 7. Group trips into unique stop-sequence patterns per (route_id, direction_id)
    #    Pop items as we go + store departure mins in array('H') to keep peak RAM low
    patterns_by_rd = defaultdict(dict)

    while trip_packed_stops:
        tid, packed_arr = trip_packed_stops.popitem()
        if len(packed_arr) < 2:
            continue
        packed_list = sorted(packed_arr)
        rid, d_id, mask, headsign = trips_keep[tid]

        pat_seq = tuple((p >> 16) & 0xFFFFFF for p in packed_list)
        dep_arr = array("H", (p & 0xFFFF for p in packed_list))
        if DEP_NONE in dep_arr:
            interpolate_dep_times(dep_arr)

        rd_map = patterns_by_rd[(rid, d_id)]
        entry = rd_map.get(pat_seq)
        if entry is None:
            entry = {"weight": 0, "trips": [], "headsigns": defaultdict(int)}
            rd_map[pat_seq] = entry

        w = mask.bit_count() if mask else 0
        entry["weight"] += w
        entry["trips"].append((mask, dep_arr))
        if headsign:
            entry["headsigns"][headsign] += max(1, w)

    del trip_packed_stops
    del trips_keep
    gc.collect()
    print(f"Grouped into {len(patterns_by_rd)} (route, direction) buckets")

    # 8. Cluster patterns into Main Corridor + up to MAX_VARIANTS_PER_DIR Special Detours
    routes_dirs = defaultdict(lambda: {"main": [], "variants": []})

    while patterns_by_rd:
        (rid, d_id), patterns_data = patterns_by_rd.popitem()
        remaining = list(patterns_data.keys())
        if not remaining:
            continue

        # Build Main Corridor
        main_anchor = pick_corridor_anchor(remaining, patterns_data)
        main_set = set(main_anchor)
        main_members = []
        unmatched = []

        for seq in remaining:
            mapped = match_subsequence(seq, main_anchor, main_set)
            if mapped is not None:
                main_members.append((seq, mapped))
            else:
                unmatched.append(seq)

        main_dir_obj = build_corridor_direction(
            d_id,
            main_anchor,
            main_members,
            patterns_data,
            stops_list,
            is_variant=False,
            main_stop_set=None,
        )
        routes_dirs[rid]["main"].append(main_dir_obj)

        # Build Special Detour Variants from remaining unmatched patterns
        variants_built = 0
        while unmatched and variants_built < MAX_VARIANTS_PER_DIR:
            var_anchor = pick_corridor_anchor(unmatched, patterns_data)
            var_set = set(var_anchor)
            var_members = []
            still_left = []

            for seq in unmatched:
                mapped = match_subsequence(seq, var_anchor, var_set)
                if mapped is not None:
                    var_members.append((seq, mapped))
                else:
                    still_left.append(seq)

            var_dir_obj = build_corridor_direction(
                d_id,
                var_anchor,
                var_members,
                patterns_data,
                stops_list,
                is_variant=True,
                main_stop_set=main_set,
            )
            routes_dirs[rid]["variants"].append(var_dir_obj)
            variants_built += 1
            unmatched = still_left

    gc.collect()

    # 9. Write JSON outputs (routes/<id>.json, prefix_index.json, routes_summary.json, meta.json)
    route_summaries = []
    prefix_index_records = []
    used_clean_ids = set()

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

        # Inspect EVERY stop along the route so routes entering Bolton at any point
        # are accurately tagged for the Bolton filter
        region_counts = defaultdict(int)
        has_bolton = False
        has_coords = False
        min_lat, max_lat = 90.0, -90.0
        min_lng, max_lng = 180.0, -180.0

        for d_obj in directions_out:
            for st in d_obj["stops"]:
                lat, lng = st["lat"], st["lng"]
                has_coords = True
                if lat < min_lat:
                    min_lat = lat
                if lat > max_lat:
                    max_lat = lat
                if lng < min_lng:
                    min_lng = lng
                if lng > max_lng:
                    max_lng = lng
                r_c, sub_c = classify_region(lat, lng)
                if sub_c == "bolton":
                    has_bolton = True
                elif r_c != "other_uk":
                    region_counts[r_c] += 1

        if not has_coords:
            continue

        if has_bolton:
            region, subregion = "manchester", "bolton"
        elif region_counts:
            region = max(region_counts.items(), key=lambda x: x[1])[0]
            subregion = ""
        else:
            region, subregion = "other_uk", ""

        bg, fg = operator_color(meta["operator"])
        base_id = f"bods-{safe_filename(rid)}"
        clean_id = base_id
        suffix = 2
        while clean_id in used_clean_ids:
            clean_id = f"{base_id}-{suffix}"
            suffix += 1
        used_clean_ids.add(clean_id)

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

    print(
        f"DONE! Written {written} routes (+{total_variants_written} special detour variants, "
        f"7-day independent per-stop timetables), {len(prefix_index_records)} prefix records."
    )


if __name__ == "__main__":
    main()
