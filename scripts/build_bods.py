import csv
import io
import json
import os
import re
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path

# ==============================================================================
# 設定區：
# 第一次測試建議先用 "north_west"（約 30 秒跑完，已包晒 Bolton Bee Network、
# Stagecoach 125、Transdev 1 同全個大曼徹斯特 / 利物浦 / 蘭開夏！）
# 確認成功後，將下面改做 "all" 就會自動同步全英國所有巴士線！
# ==============================================================================
FEED_SCOPE = os.environ.get("BODS_FEED", "north_west")
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"

OUT_DIR = Path("_site/data")
ROUTES_DIR = OUT_DIR / "routes"
GRID_DIR = OUT_DIR / "stops_grid"

# 粗略英國區域邊界（方便 App 做地區分流同 Bolton 快捷篩選）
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
    try:
        h, m, _ = t_str.split(":")
        return int(h) * 60 + int(m)
    except Exception:
        return None

def main():
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)
    GRID_DIR.mkdir(parents=True, exist_ok=True)

    zip_path = Path("bods_gtfs.zip")
    print(f"Downloading BODS GTFS ({FEED_SCOPE}) from {GTFS_URL} ...")
    req = urllib.request.Request(GTFS_URL, headers={"User-Agent": "UKBus-PWA-Builder/1.0"})
    with urllib.request.urlopen(req, timeout=180) as resp, open(zip_path, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    print(f"Downloaded {zip_path.stat().st_size / (1024*1024):.1f} MB")

    with zipfile.ZipFile(zip_path, "r") as zf:
        # 1. Agencies
        agencies = {}
        with zf.open("agency.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                agencies[row["agency_id"]] = row.get("agency_name", "UK Bus").strip()

        # 2. Stops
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

        # 3. Routes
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

        # 4. Trips -> pick up to 15 sample trips per (route_id, direction_id) to keep RAM ultra-low
        trips_to_keep = {}
        route_dir_counts = defaultdict(int)
        with zf.open("trips.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                rid = row.get("route_id")
                if rid not in routes_meta:
                    continue
                d_id = "1" if str(row.get("direction_id", "0")) == "1" else "0"
                key = (rid, d_id)
                if route_dir_counts[key] < 12:
                    route_dir_counts[key] += 1
                    trips_to_keep[row["trip_id"]] = (rid, d_id, (row.get("trip_headsign") or "").strip())

        # 5. Stream stop_times.txt line-by-line (never loads full file into RAM)
        trip_stops = defaultdict(list)
        with zf.open("stop_times.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                tid = row.get("trip_id")
                if tid not in trips_to_keep:
                    continue
                sid = row.get("stop_id")
                if sid not in stops:
                    continue
                try:
                    seq = int(row.get("stop_sequence", 0))
                except Exception:
                    seq = 0
                dep_m = parse_time_to_mins(row.get("departure_time") or row.get("arrival_time") or "")
                trip_stops[tid].append((seq, sid, dep_m))

    # 6. Pick longest representative stop pattern per (route_id, direction_id)
    best_pattern = {}
    for tid, seq_list in trip_stops.items():
        if len(seq_list) < 2:
            continue
        seq_list.sort(key=lambda x: x[0])
        rid, d_id, headsign = trips_to_keep[tid]
        key = (rid, d_id)
        if key not in best_pattern or len(seq_list) > len(best_pattern[key]["seq"]):
            best_pattern[key] = {"seq": seq_list, "headsign": headsign}

    # 7. Assemble clean JSONs + Smart Numpad Prefix Index + Nearby Spatial Grid
    routes_by_id = defaultdict(dict)
    for (rid, d_id), pat in best_pattern.items():
        routes_by_id[rid][d_id] = pat

    route_summaries = []
    prefix_index_records = []     # <--- 專門塞入 UKBusPrefixIndex.build() 嘅超輕量索引！
    grid_buckets = defaultdict(list)

    written = 0
    for rid, dirs_map in routes_by_id.items():
        meta = routes_meta[rid]
        directions_out = []
        sample_coords = []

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
                    "offsetMins": min(offset, 180)
                })
                if idx == 0 or idx == len(seq_list) // 2:
                    sample_coords.append((st["lat"], st["lng"]))

            headsign = pat["headsign"] or stops_out[-1]["name"]
            via_mid = stops_out[len(stops_out) // 2]["name"] if len(stops_out) > 2 else ""
            directions_out.append({
                "headsign": headsign,
                "via": via_mid,
                "headwayMins": 15,
                "stops": stops_out
            })

        if not directions_out or not sample_coords:
            continue

        # Classify region (prefer bolton if any stop touches Bolton)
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
            "directions": directions_out
        }

        # Write individual route JSON (loaded on-demand when user taps a route)
        with open(ROUTES_DIR / f"{clean_id}.json", "w", encoding="utf-8") as f:
            json.dump(route_obj, f, ensure_ascii=False, separators=(",", ":"))

        # Add to summary list
        route_summaries.append({
            "id": clean_id,
            "number": meta["number"],
            "region": region,
            "subregion": subregion,
            "operator": meta["operator"],
            "color": bg,
            "textColor": fg,
            "out": directions_out[0]["headsign"],
            "in": directions_out[1]["headsign"] if len(directions_out) > 1 else ""
        })

        # Add to lightweight Smart Numpad Prefix Index!
        prefix_index_records.append({
            "number": meta["number"],
            "region": region,
            "subregion": subregion
        })

        # Index stops into 0.05-deg spatial grid tiles (~5km) for instant Nearby lookup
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
                        "off": st["offsetMins"]
                    })
        written += 1

    # Write Prefix Index JSON (Tiny file -> Instant Smart Numpad key disabling!)
    with open(OUT_DIR / "prefix_index.json", "w", encoding="utf-8") as f:
        json.dump(prefix_index_records, f, ensure_ascii=False, separators=(",", ":"))

    # Write Routes Summary JSON
    with open(OUT_DIR / "routes_summary.json", "w", encoding="utf-8") as f:
        json.dump(route_summaries, f, ensure_ascii=False, separators=(",", ":"))

    # Write Spatial Grid Tiles for Nearby Tab
    for b_key, items in grid_buckets.items():
        with open(GRID_DIR / f"{b_key}.json", "w", encoding="utf-8") as f:
            json.dump(items, f, ensure_ascii=False, separators=(",", ":"))

    print(f"DONE! Written {written} routes, {len(prefix_index_records)} prefix index records, {len(grid_buckets)} nearby tiles.")

if __name__ == "__main__":
    main()
