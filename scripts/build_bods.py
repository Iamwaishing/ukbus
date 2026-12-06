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

# ==============================================================================
# UKBus BODS GTFS Builder (Real Timetable + Numpad Prefix Index + Nearby BBox)
# ------------------------------------------------------------------------------
# FEED_SCOPE:
#   - "north_west": Bolton / Greater Manchester / Lancashire / Merseyside (~30s)
#   - "all":        All Great Britain bus routes (takes a few minutes)
# ==============================================================================
FEED_SCOPE = os.environ.get("BODS_FEED", "north_west")
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"

OUT_DIR = Path("_site/data")
ROUTES_DIR = OUT_DIR / "routes"
GRID_DIR = OUT_DIR / "stops_grid"

# Day-of-week bitmask for compact schedule storage
BIT_WK = 1   # Monday - Friday (typical weekday)
BIT_SAT = 2  # Saturday
BIT_SUN = 4  # Sunday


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
        return int(parts[0]) * 60 + int(parts[1])
    except Exception:
        return None


def get_representative_week_dates():
    """
    Pick representative dates within the next 7 days:
    - Wednesday for typical weekday (avoids Monday Bank Holidays)
    - Saturday for weekend Sat schedule
    - Sunday for weekend Sun schedule
    """
    today = datetime.date.today()
    targets = {}
    for offset in range(7):
        d = today + datetime.timedelta(days=offset)
        wd = d.weekday()  # Mon=0 .. Sun=6
        if wd == 2 and "wk" not in targets:
            targets["wk"] = d.strftime("%Y%m%d")
        elif wd == 5 and "sat" not in targets:
            targets["sat"] = d.strftime("%Y%m%d")
        elif wd == 6 and "sun" not in targets:
            targets["sun"] = d.strftime("%Y%m%d")
    return targets


def parse_service_calendars(zf, target_dates):
    """
    Parse calendar.txt and calendar_dates.txt into two lookup tables:
    - strict_masks[service_id]:   active specifically on this week's wk/sat/sun dates
    - fallback_masks[service_id]: day-of-week flags ignoring date range (safety fallback)
    """
    strict_masks = defaultdict(int)
    fallback_masks = defaultdict(int)
    names = set(zf.namelist())

    wk_str = target_dates["wk"]
    sat_str = target_dates["sat"]
    sun_str = target_dates["sun"]

    if "calendar.txt" in names:
        with zf.open("calendar.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                sid = (row.get("service_id") or "").strip()
                if not sid:
                    continue
                start_d = (row.get("start_date") or "").strip()
                end_d = (row.get("end_date") or "").strip()

                has_wk = any(row.get(day) == "1" for day in ("monday", "tuesday", "wednesday", "thursday", "friday"))
                has_wed = row.get("wednesday") == "1"
                has_sat = row.get("saturday") == "1"
                has_sun = row.get("sunday") == "1"

                f_mask = 0
                if has_wk:
                    f_mask |= BIT_WK
                if has_sat:
                    f_mask |= BIT_SAT
                if has_sun:
                    f_mask |= BIT_SUN
                fallback_masks[sid] |= f_mask

                s_mask = 0
                if start_d and end_d:
                    if has_wed and start_d <= wk_str <= end_d:
                        s_mask |= BIT_WK
                    if has_sat and start_d <= sat_str <= end_d:
                        s_mask |= BIT_SAT
                    if has_sun and start_d <= sun_str <= end_d:
                        s_mask |= BIT_SUN
                strict_masks[sid] |= s_mask

    if "calendar_dates.txt" in names:
        with zf.open("calendar_dates.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                sid = (row.get("service_id") or "").strip()
                dt_str = (row.get("date") or "").strip()
                ex_type = (row.get("exception_type") or "").strip()
                if not sid or len(dt_str) != 8:
                    continue

                # Apply exact date additions (1) and removals (2) for our target week
                target_bit = 0
                if dt_str == wk_str:
                    target_bit = BIT_WK
                elif dt_str == sat_str:
                    target_bit = BIT_SAT
                elif dt_str == sun_str:
                    target_bit = BIT_SUN

                if target_bit:
                    if ex_type == "1":
                        strict_masks[sid] |= target_bit
                        fallback_masks[sid] |= target_bit
                    elif ex_type == "2":
                        strict_masks[sid] &= ~target_bit
                elif ex_type == "1" and fallback_masks[sid] == 0:
                    # Infer day type for calendar_dates-only feeds
                    try:
                        wd = datetime.date(int(dt_str[:4]), int(dt_str[4:6]), int(dt_str[6:8])).weekday()
                        if wd < 5:
                            fallback_masks[sid] |= BIT_WK
                        elif wd == 5:
                            fallback_masks[sid] |= BIT_SAT
                        else:
                            fallback_masks[sid] |= BIT_SUN
                    except Exception:
                        pass

    return strict_masks, fallback_masks


def estimate_headway(sched_dict):
    """Estimate typical daytime headway (minutes) purely as metadata."""
    for key in ("wk", "sat", "sun"):
        daytime = [m for m in sched_dict.get(key, []) if 420 <= m <= 1140]
        if len(daytime) >= 3:
            gaps = sorted(daytime[i + 1] - daytime[i] for i in range(len(daytime) - 1) if daytime[i + 1] > daytime[i])
            if gaps:
                mid = gaps[len(gaps) // 2]
                return max(3, min(120, mid))
    return 15


def main():
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)
    GRID_DIR.mkdir(parents=True, exist_ok=True)

    target_dates = get_representative_week_dates()
    print(f"Target schedule dates (YYYYMMDD): {target_dates}")

    zip_path = Path("bods_gtfs.zip")
    print(f"Downloading BODS GTFS ({FEED_SCOPE}) from {GTFS_URL} ...")
    req = urllib.request.Request(GTFS_URL, headers={"User-Agent": "UKBus-PWA-Builder/2.0"})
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

        # 2. Active Service Calendars (Real wk / sat / sun service masks)
        strict_masks, fallback_masks = parse_service_calendars(zf, target_dates)
        print(f"Parsed {len(fallback_masks)} service calendars")

        # 3. Stops
        stops = {}
        with zf.open("stops.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                try:
                    lat = round(float(row["stop_lat"]), 5)
                    lng = round(float(row["stop_lon"]), 5)
                except Exception:
                    continue
                sid = row["stop_id"]
                name = row.get("stop_name", "").strip()
                ind = (row.get("platform_code") or row.get("stop_code") or "").strip()
                stops[sid] = {"id": sid, "name": name, "ind": ind[:14], "lat": lat, "lng": lng}
        print(f"Loaded {len(stops)} stops")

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

        # 5. Trips:
        #    - Keep compact metadata for ALL trips so we can extract EVERY real departure time
        #    - Pick up to 16 sample trips per (route_id, direction_id) for full stop geometry
        trips_meta = {}          # tid -> (rid, d_id, strict_mask, fallback_mask)
        sample_trips = {}        # tid -> (rid, d_id, headsign)
        sample_counts = defaultdict(int)

        with zf.open("trips.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                rid = row.get("route_id")
                if rid not in routes_meta:
                    continue
                tid = row["trip_id"]
                d_id = "1" if str(row.get("direction_id", "0")) == "1" else "0"
                srv_id = (row.get("service_id") or "").strip()

                s_mask = strict_masks.get(srv_id, 0)
                f_mask = fallback_masks.get(srv_id, 0) or (BIT_WK | BIT_SAT | BIT_SUN)

                trips_meta[tid] = (rid, d_id, s_mask, f_mask)

                key = (rid, d_id)
                if sample_counts[key] < 16 and (s_mask != 0 or sample_counts[key] < 6):
                    sample_counts[key] += 1
                    sample_trips[tid] = (rid, d_id, (row.get("trip_headsign") or "").strip())

        print(f"Indexed {len(trips_meta)} trips ({len(sample_trips)} sampled for stop patterns)")

        # 6. Stream stop_times.txt line-by-line (memory-safe even for full UK feed):
        #    - Full stop list ONLY for sample_trips
        #    - Origin departure time (lowest stop_sequence) for ALL trips
        sample_trip_stops = defaultdict(list)
        trip_origin = {}  # tid -> (min_seq, dep_mins, first_stop_id)

        with zf.open("stop_times.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                tid = row.get("trip_id")
                if tid not in trips_meta:
                    continue
                sid = row.get("stop_id")
                if sid not in stops:
                    continue
                try:
                    seq = int(row.get("stop_sequence", 0))
                except Exception:
                    seq = 0
                dep_m = parse_time_to_mins(row.get("departure_time") or row.get("arrival_time") or "")

                if tid in sample_trips:
                    sample_trip_stops[tid].append((seq, sid, dep_m))

                if dep_m is not None:
                    cur = trip_origin.get(tid)
                    if cur is None or seq < cur[0]:
                        trip_origin[tid] = (seq, dep_m, sid)

        print(f"Extracted origin departure times for {len(trip_origin)} trips")

    # 7. Pick longest representative stop pattern per (route_id, direction_id)
    best_pattern = {}
    for tid, seq_list in sample_trip_stops.items():
        if len(seq_list) < 2:
            continue
        seq_list.sort(key=lambda x: x[0])
        rid, d_id, headsign = sample_trips[tid]
        key = (rid, d_id)
        if key not in best_pattern or len(seq_list) > len(best_pattern[key]["seq"]):
            best_pattern[key] = {"seq": seq_list, "headsign": headsign}

    # Pre-build stop offset lookup & terminus coordinates per (route_id, direction_id)
    pattern_offsets = {}
    pattern_origin_coords = {}
    for key, pat in best_pattern.items():
        seq_list = pat["seq"]
        t0 = seq_list[0][2] or 0
        off_map = {}
        for idx, (_, sid, dep_m) in enumerate(seq_list):
            if sid not in off_map:
                off = max(0, (dep_m - t0)) if (dep_m is not None and t0) else idx * 2
                off_map[sid] = min(off, 180)
        pattern_offsets[key] = off_map
        first_st = stops[seq_list[0][1]]
        pattern_origin_coords[key] = (first_st["lat"], first_st["lng"])

    # 8. Aggregate real departure minutes (wk / sat / sun) for every (route_id, direction_id)
    sched_strict = defaultdict(lambda: {BIT_WK: set(), BIT_SAT: set(), BIT_SUN: set()})
    sched_fallback = defaultdict(lambda: {BIT_WK: set(), BIT_SAT: set(), BIT_SUN: set()})

    for tid, (rid, d_id, s_mask, f_mask) in trips_meta.items():
        key = (rid, d_id)
        if key not in best_pattern:
            continue
        orig = trip_origin.get(tid)
        if not orig:
            continue

        _, dep_m, first_sid = orig
        off_map = pattern_offsets[key]
        aligned_dep = None

        if first_sid in off_map:
            off = off_map[first_sid]
            # Accept trips starting at or very near the route terminus (skip deep mid-route pull-outs)
            if off <= 12:
                aligned_dep = max(0, dep_m - off)
        elif first_sid in stops:
            # Accept alternate stands at the same interchange (~800m tolerance)
            st_lat = stops[first_sid]["lat"]
            st_lng = stops[first_sid]["lng"]
            o_lat, o_lng = pattern_origin_coords[key]
            if abs(st_lat - o_lat) <= 0.008 and abs(st_lng - o_lng) <= 0.012:
                aligned_dep = dep_m

        if aligned_dep is None:
            continue

        if s_mask:
            bucket = sched_strict[key]
            if s_mask & BIT_WK:
                bucket[BIT_WK].add(aligned_dep)
            if s_mask & BIT_SAT:
                bucket[BIT_SAT].add(aligned_dep)
            if s_mask & BIT_SUN:
                bucket[BIT_SUN].add(aligned_dep)

        if f_mask:
            fb_bucket = sched_fallback[key]
            if f_mask & BIT_WK:
                fb_bucket[BIT_WK].add(aligned_dep)
            if f_mask & BIT_SAT:
                fb_bucket[BIT_SAT].add(aligned_dep)
            if f_mask & BIT_SUN:
                fb_bucket[BIT_SUN].add(aligned_dep)

    # 9. Assemble JSON outputs:
    #    - data/routes/<id>.json (with real wk/sat/sun timetables!)
    #    - data/prefix_index.json (for Smart Numpad auto-disabling!)
    #    - data/routes_summary.json (with bbox for accurate Live GPS Nearby matching!)
    #    - data/stops_grid/<lat>_<lng>.json
    routes_by_id = defaultdict(dict)
    for (rid, d_id), pat in best_pattern.items():
        routes_by_id[rid][d_id] = pat

    route_summaries = []
    prefix_index_records = []
    grid_buckets = defaultdict(list)

    written = 0
    for rid, dirs_map in routes_by_id.items():
        meta = routes_meta[rid]
        directions_out = []
        sample_coords = []
        min_lat, max_lat = 90.0, -90.0
        min_lng, max_lng = 180.0, -180.0

        for d_id in sorted(dirs_map.keys()):
            pat = dirs_map[d_id]
            seq_list = pat["seq"]
            t0 = seq_list[0][2] or 0
            stops_out = []

            for idx, (_, sid, dep_m) in enumerate(seq_list):
                st = stops[sid]
                offset = max(0, (dep_m - t0)) if (dep_m is not None and t0) else idx * 2
                stops_out.append({
                    "id": sid,
                    "name": st["name"],
                    "indicator": st["ind"] or f"Stop {idx + 1}",
                    "lat": st["lat"],
                    "lng": st["lng"],
                    "offsetMins": min(offset, 180),
                })
                if st["lat"] < min_lat:
                    min_lat = st["lat"]
                if st["lat"] > max_lat:
                    max_lat = st["lat"]
                if st["lng"] < min_lng:
                    min_lng = st["lng"]
                if st["lng"] > max_lng:
                    max_lng = st["lng"]
                if idx == 0 or idx == len(seq_list) // 2:
                    sample_coords.append((st["lat"], st["lng"]))

            # Pick strict current-week schedule if available, else fallback schedule
            key = (rid, d_id)
            st_b = sched_strict.get(key)
            has_strict = bool(st_b and (st_b[BIT_WK] or st_b[BIT_SAT] or st_b[BIT_SUN]))
            chosen = st_b if has_strict else sched_fallback.get(key)

            sched_out = {
                "wk": sorted(chosen[BIT_WK]) if chosen else [],
                "sat": sorted(chosen[BIT_SAT]) if chosen else [],
                "sun": sorted(chosen[BIT_SUN]) if chosen else [],
            }

            headsign = pat["headsign"] or stops_out[-1]["name"]
            via_mid = stops_out[len(stops_out) // 2]["name"] if len(stops_out) > 2 else ""

            directions_out.append({
                "headsign": headsign,
                "via": via_mid,
                "headwayMins": estimate_headway(sched_out),
                "sched": sched_out,
                "stops": stops_out,
            })

        if not directions_out or not sample_coords:
            continue

        # Classify region (prefer bolton if any sampled stop touches Bolton)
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
            "id": clean_id,
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
            "operator": meta["operator"],
            "color": bg,
            "textColor": fg,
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
            "out": directions_out[0]["headsign"],
            "in": directions_out[1]["headsign"] if len(directions_out) > 1 else "",
            "bbox": [round(min_lat, 4), round(min_lng, 4), round(max_lat, 4), round(max_lng, 4)],
        })

        prefix_index_records.append({
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
        })

        for d_idx, d_obj in enumerate(directions_out):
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

    with open(OUT_DIR / "prefix_index.json", "w", encoding="utf-8") as f:
        json.dump(prefix_index_records, f, ensure_ascii=False, separators=(",", ":"))

    with open(OUT_DIR / "routes_summary.json", "w", encoding="utf-8") as f:
        json.dump(route_summaries, f, ensure_ascii=False, separators=(",", ":"))

    for b_key, items in grid_buckets.items():
        with open(GRID_DIR / f"{b_key}.json", "w", encoding="utf-8") as f:
            json.dump(items, f, ensure_ascii=False, separators=(",", ":"))

    print(
        f"DONE! Written {written} routes (with real wk/sat/sun timetables), "
        f"{len(prefix_index_records)} prefix index records, {len(grid_buckets)} nearby tiles."
    )


if __name__ == "__main__":
    main()
