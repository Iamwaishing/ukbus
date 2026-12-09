from array import array
import csv
import datetime
import ftplib
import gc
import io
import json
import math
import os
import re
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from collections import defaultdict
from pathlib import Path
from zoneinfo import ZoneInfo

# ==============================================================================
# UKBus BODS + TNDS + NaPTAN Builder v4.0 (Great Britain Complete Edition)
# ------------------------------------------------------------------------------
# Features:
#   1. Full 7-day independent schedules (Mon..Sun bitmask) following UK calendar,
#      calendar_dates exceptions, UK Bank Holidays, and TNDS ServicedOrganisation
#      school term/holiday calendars (e.g. Vision Bus 925 school service).
#   2. Exact per-stop departure times for EVERY trip (including mid-route
#      pull-outs and short workings with accurate short destination labels).
#   3. Special detour / branch route variants preserved per direction alongside
#      the main corridor, with automatic distinctive-stop labeling.
#   4. Smart BODS + TNDS Merge: BODS GTFS takes priority; any service missing
#      from BODS (school buses, council tenders, Scotland, Wales) is cleanly
#      backfilled from TNDS FTP (TransXChange XML) enriched with official DfT
#      NaPTAN stop coordinates & indicators.
# ==============================================================================
FEED_SCOPE = os.environ.get("BODS_FEED", "all")
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"
NAPTAN_CSV_URL = "https://naptan.api.dft.gov.uk/v1/access-nodes?dataFormat=CSV"

TNDS_HOST = os.environ.get("TNDS_HOST", "ftp.tnds.basemap.co.uk").strip() or "ftp.tnds.basemap.co.uk"
TNDS_USER = os.environ.get("TNDS_USER", "").strip()
TNDS_PASS = os.environ.get("TNDS_PASS", "").strip()
# Regional Great Britain bus zips (skip NCSD national coaches by default)
TNDS_REGIONS = [
    r.strip().upper()
    for r in os.environ.get("TNDS_REGIONS", "EA,EM,L,NE,NW,S,SE,SW,W,WM,Y").split(",")
    if r.strip()
]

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

# Compiled regex for ISO-8601 TransXChange durations (e.g. PT3M, PT1H5M30S)
ISO_DUR_RE = re.compile(r"PT(?:(\d+)H)?(?:(\d+)M)?(?:(\d+(?:\.\d+)?)S)?")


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
    if "vision bus" in n:
        return "#16A34A", "#FFFFFF"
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


def normalize_line_key(num):
    return re.sub(r"\s+", "", (num or "").strip().upper())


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


def parse_time_to_secs(t_str):
    if not t_str:
        return None
    parts = t_str.strip().split(":")
    if len(parts) < 2:
        return None
    try:
        h = int(parts[0])
        m = int(parts[1])
        s = int(float(parts[2])) if len(parts) >= 3 else 0
        return h * 3600 + m * 60 + s
    except Exception:
        return None


def parse_iso_duration_secs(d_str):
    if not d_str:
        return 0
    s = d_str.strip()
    if s.startswith("-"):
        return 0
    m = ISO_DUR_RE.search(s)
    if not m:
        return 0
    hours = int(m.group(1) or 0)
    mins = int(m.group(2) or 0)
    secs = float(m.group(3) or 0)
    return int(round(hours * 3600 + mins * 60 + secs))


def haversine_km(lat1, lng1, lat2, lng2):
    r = 6371.0
    p1 = math.radians(lat1)
    p2 = math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return r * 2.0 * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))


def get_next_7_uk_dates():
    try:
        tz = ZoneInfo("Europe/London")
        today = datetime.datetime.now(tz).date()
    except Exception:
        today = datetime.datetime.now(datetime.timezone.utc).date()

    today_str = today.strftime("%Y%m%d")
    date_to_bit = {}
    date_list = []
    date_objs = []
    iso_dates_by_dow = {}

    for offset in range(7):
        d = today + datetime.timedelta(days=offset)
        d_str = d.strftime("%Y%m%d")
        py_wd = d.weekday()  # Mon=0 .. Sun=6
        bit = 1 << py_wd
        date_to_bit[d_str] = bit
        date_list.append((d_str, py_wd, bit))
        date_objs.append((d, py_wd, bit))
        iso_dates_by_dow[str(py_wd)] = d.isoformat()

    return today, today_str, date_to_bit, date_list, date_objs, iso_dates_by_dow


def compute_easter_sunday(year):
    """Anonymous Gregorian Easter algorithm."""
    a = year % 19
    b = year // 100
    c = year % 100
    d = b // 4
    e = b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i = c // 4
    k = c % 4
    l = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * l) // 451
    month = (h + l - 7 * m + 114) // 31
    day = ((h + l - 7 * m + 114) % 31) + 1
    return datetime.date(year, month, day)


def get_uk_bank_holiday_tags(d, is_scotland=False):
    """Return set of TransXChange BankHoliday element tags matching date `d`."""
    tags = set()
    y = d.year

    # New Year's Day (with substitute weekday if Sat/Sun)
    nyd = datetime.date(y, 1, 1)
    nyd_sub = nyd
    if nyd.weekday() == 5:
        nyd_sub = datetime.date(y, 1, 3)
    elif nyd.weekday() == 6:
        nyd_sub = datetime.date(y, 1, 2)
    if d == nyd or d == nyd_sub:
        tags.update({"NewYearsDay", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    if is_scotland:
        jan2 = datetime.date(y, 1, 2)
        jan2_sub = jan2
        if nyd.weekday() == 5:
            jan2_sub = datetime.date(y, 1, 4)
        elif nyd.weekday() == 6:
            jan2_sub = datetime.date(y, 1, 3)
        elif jan2.weekday() == 5:
            jan2_sub = datetime.date(y, 1, 4)
        if d == jan2_sub:
            tags.update({"Jan2ndScotland", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    # Good Friday & Easter Monday
    easter = compute_easter_sunday(y)
    if d == easter - datetime.timedelta(days=2):
        tags.update({"GoodFriday", "AllBankHolidays", "AllHolidaysExceptChristmas"})
    if not is_scotland and d == easter + datetime.timedelta(days=1):
        tags.update({"EasterMonday", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    # Early May Bank Holiday (first Monday of May)
    may1 = datetime.date(y, 5, 1)
    early_may = may1 + datetime.timedelta(days=(7 - may1.weekday()) % 7)
    if d == early_may:
        tags.update({"MayDay", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    # Spring Bank Holiday (last Monday of May)
    may31 = datetime.date(y, 5, 31)
    spring_bank = may31 - datetime.timedelta(days=may31.weekday())
    if d == spring_bank:
        tags.update({"SpringBank", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    # Summer Bank Holiday
    if is_scotland:
        aug1 = datetime.date(y, 8, 1)
        scot_aug = aug1 + datetime.timedelta(days=(7 - aug1.weekday()) % 7)
        if d == scot_aug:
            tags.update({"LateSummerBankHolidayScotland", "AllBankHolidays", "AllHolidaysExceptChristmas"})
    else:
        aug31 = datetime.date(y, 8, 31)
        ew_aug = aug31 - datetime.timedelta(days=aug31.weekday())
        if d == ew_aug:
            tags.update({"LateSummerBankHolidayNotScotland", "AllBankHolidays", "AllHolidaysExceptChristmas"})

    # Christmas Eve / New Year's Eve
    if d.month == 12 and d.day == 24:
        tags.add("ChristmasEve")
    if d.month == 12 and d.day == 31:
        tags.add("NewYearsEve")

    # Christmas Day & Boxing Day (+ substitute days)
    xmas = datetime.date(y, 12, 25)
    boxing = datetime.date(y, 12, 26)
    xmas_subs = {xmas}
    boxing_subs = {boxing}
    if xmas.weekday() == 5:  # Sat
        xmas_subs.add(datetime.date(y, 12, 27))
        boxing_subs.add(datetime.date(y, 12, 28))
    elif xmas.weekday() == 6:  # Sun
        xmas_subs.add(datetime.date(y, 12, 27))
    elif boxing.weekday() == 5:  # Fri/Sat
        boxing_subs.add(datetime.date(y, 12, 28))

    if d in xmas_subs:
        tags.update({"ChristmasDay", "Christmas", "AllBankHolidays"})
    if d in boxing_subs:
        tags.update({"BoxingDay", "Christmas", "AllBankHolidays"})

    return tags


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

    if headsign_counts:
        headsign = max(headsign_counts.items(), key=lambda x: x[1])[0]
    else:
        headsign = anchor_end_name

    hs_lower = headsign.lower()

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
        gaps = [
            day_deps[i + 1] - day_deps[i]
            for i in range(len(day_deps) - 1)
            if 1 <= (day_deps[i + 1] - day_deps[i]) <= 120
        ]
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


def cluster_direction_patterns(d_id, patterns_data, stops_list):
    """Cluster patterns for one (route, direction) into 1 main corridor + up to N variants."""
    remaining = list(patterns_data.keys())
    if not remaining:
        return None, []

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

    variants_out = []
    while unmatched and len(variants_out) < MAX_VARIANTS_PER_DIR:
        var_anchor = pick_corridor_anchor(unmatched, patterns_data)
        var_members = []
        still_left = []

        var_set = set(var_anchor)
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
        variants_out.append(var_dir_obj)
        unmatched = still_left

    return main_dir_obj, variants_out


def write_route_artifacts(
    clean_id_prefix,
    raw_id,
    number,
    operator,
    main_dirs,
    var_dirs,
    today_str,
    used_clean_ids,
    route_summaries,
    prefix_index_records,
    bods_line_stops=None,
):
    """Write individual route JSON and register into summary & prefix indexes."""
    if not main_dirs:
        return False

    directions_out = main_dirs + var_dirs

    region_counts = defaultdict(int)
    has_bolton = False
    has_coords = False
    min_lat, max_lat = 90.0, -90.0
    min_lng, max_lng = 180.0, -180.0

    norm_num = normalize_line_key(number) if bods_line_stops is not None else None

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
            if bods_line_stops is not None and norm_num:
                bods_line_stops[norm_num].add(st["id"])

    if not has_coords:
        return False

    if has_bolton:
        region, subregion = "manchester", "bolton"
    elif region_counts:
        region = max(region_counts.items(), key=lambda x: x[1])[0]
        subregion = ""
    else:
        region, subregion = "other_uk", ""

    bg, fg = operator_color(operator)
    base_id = f"{clean_id_prefix}-{safe_filename(raw_id)}"
    clean_id = base_id
    suffix = 2
    while clean_id in used_clean_ids:
        clean_id = f"{base_id}-{suffix}"
        suffix += 1
    used_clean_ids.add(clean_id)

    route_obj = {
        "v": 2,
        "id": clean_id,
        "number": number,
        "region": region,
        "subregion": subregion,
        "operator": operator,
        "color": bg,
        "textColor": fg,
        "generatedDate": today_str,
        "directions": directions_out,
    }

    with open(ROUTES_DIR / f"{clean_id}.json", "w", encoding="utf-8") as f:
        json.dump(route_obj, f, ensure_ascii=False, separators=(",", ":"))

    route_summaries.append({
        "id": clean_id,
        "number": number,
        "region": region,
        "subregion": subregion,
        "operator": operator,
        "color": bg,
        "textColor": fg,
        "out": main_dirs[0]["headsign"],
        "in": main_dirs[1]["headsign"] if len(main_dirs) > 1 else "",
        "variants": len(var_dirs),
        "bbox": [round(min_lat, 4), round(min_lng, 4), round(max_lat, 4), round(max_lng, 4)],
    })

    prefix_index_records.append({
        "number": number,
        "region": region,
        "subregion": subregion,
    })

    return True


# ==============================================================================
# PART 2: OFFICIAL NaPTAN & TNDS (TransXChange XML) MERGE ENGINE
# ==============================================================================
def local_tag(tag):
    if "}" in tag:
        return tag.rsplit("}", 1)[1]
    return tag


def child_text(elem, tag_name):
    if elem is None:
        return ""
    for ch in elem:
        if local_tag(ch.tag) == tag_name:
            return (ch.text or "").strip()
    return ""


def find_child(elem, tag_name):
    if elem is None:
        return None
    for ch in elem:
        if local_tag(ch.tag) == tag_name:
            return ch
    return None


def find_children(elem, tag_name):
    if elem is None:
        return []
    return [ch for ch in elem if local_tag(ch.tag) == tag_name]


def parse_iso_date(s):
    if not s:
        return None
    try:
        return datetime.date.fromisoformat(s.strip()[:10])
    except Exception:
        return None


def download_naptan_stops():
    """
    Download official DfT NaPTAN CSV (free, keyless) for Great Britain stop
    coordinates & indicators so TNDS TransXChange stops have exact lat/lng.
    """
    naptan = {}
    csv_path = Path("naptan_stops.csv")
    try:
        print(f"Downloading official DfT NaPTAN stop coordinates from {NAPTAN_CSV_URL} ...")
        req = urllib.request.Request(NAPTAN_CSV_URL, headers={"User-Agent": "UKBus-PWA-Builder/4.0"})
        with urllib.request.urlopen(req, timeout=240) as resp, open(csv_path, "wb") as f:
            while True:
                chunk = resp.read(1024 * 1024)
                if not chunk:
                    break
                f.write(chunk)
        print(f"Downloaded NaPTAN CSV ({csv_path.stat().st_size / (1024 * 1024):.1f} MB)")

        with open(csv_path, "r", encoding="utf-8-sig", errors="replace", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                atco = (row.get("ATCOCode") or row.get("AtcoCode") or "").strip()
                if not atco:
                    continue
                lat_s = (row.get("Latitude") or "").strip()
                lng_s = (row.get("Longitude") or "").strip()
                if not lat_s or not lng_s:
                    continue
                try:
                    lat = round(float(lat_s), 5)
                    lng = round(float(lng_s), 5)
                except Exception:
                    continue
                if not (49.0 <= lat <= 61.5 and -8.5 <= lng <= 2.5):
                    continue
                common = (row.get("CommonName") or "").strip()
                locality = (row.get("LocalityName") or "").strip()
                ind = (row.get("Indicator") or "").strip()[:24]
                if locality and common and locality.lower() not in common.lower():
                    name = f"{locality}, {common}"
                else:
                    name = common or locality or atco
                naptan[atco] = (name, ind, lat, lng)
        print(f"Indexed {len(naptan)} NaPTAN stops with WGS84 coordinates")
    except Exception as exc:
        print(f"Warning: NaPTAN download failed ({exc}); TNDS will rely on BODS/inline coordinates.")
    finally:
        csv_path.unlink(missing_ok=True)
    return naptan


def connect_tnds_ftp():
    """Connect to TNDS FTP (supports standard FTP passive mode with FTP_TLS fallback)."""
    try:
        ftp = ftplib.FTP(timeout=90)
        ftp.connect(TNDS_HOST, 21)
        ftp.login(TNDS_USER, TNDS_PASS)
        ftp.set_pasv(True)
        return ftp
    except Exception as e1:
        print(f"Standard FTP login failed ({e1}), trying FTP_TLS ...")
        ftp = ftplib.FTP_TLS(timeout=90)
        ftp.connect(TNDS_HOST, 21)
        ftp.login(TNDS_USER, TNDS_PASS)
        ftp.prot_p()
        ftp.set_pasv(True)
        return ftp


def discover_tnds_zip_files(ftp):
    """Find regional GB .zip paths on TNDS FTP (root or TXC2.1/TXC2.5 subfolder)."""
    want_set = {f"{r}.ZIP" for r in TNDS_REGIONS}

    def list_dir(path=""):
        try:
            items = ftp.nlst(path) if path else ftp.nlst()
            return items or []
        except Exception:
            return []

    def match_zips(entries):
        found = []
        for entry in entries:
            base = entry.rstrip("/").rsplit("/", 1)[-1]
            if base.upper() in want_set:
                found.append((base.rsplit(".", 1)[0].upper(), entry))
        return found

    root_entries = list_dir()
    matched = match_zips(root_entries)
    if matched:
        return sorted(matched)

    # Check common TNDS subdirectories (e.g. TXC2.1, TXC2.5)
    preferred_subdirs = []
    other_subdirs = []
    for entry in root_entries:
        base = entry.rstrip("/").rsplit("/", 1)[-1]
        if "." in base and base.lower().endswith((".zip", ".csv", ".txt", ".pdf")):
            continue
        if "2.1" in base or "2.5" in base or "txc" in base.lower():
            preferred_subdirs.append(entry)
        else:
            other_subdirs.append(entry)

    for sub in preferred_subdirs + other_subdirs:
        sub_entries = list_dir(sub)
        matched = match_zips(sub_entries)
        if matched:
            return sorted(matched)

    return []


def parse_date_ranges(container_elem):
    ranges = []
    if container_elem is None:
        return ranges
    for dr in find_children(container_elem, "DateRange"):
        s = parse_iso_date(child_text(dr, "StartDate"))
        e = parse_iso_date(child_text(dr, "EndDate"))
        if s and e:
            ranges.append((s, e))
        elif s:
            ranges.append((s, s))
    return ranges


def date_in_ranges(d, ranges):
    for s, e in ranges:
        if s <= d <= e:
            return True
    return False


def parse_operating_profile(op_elem):
    """Extract structured TransXChange OperatingProfile dictionary."""
    if op_elem is None:
        return None
    prof = {
        "has_regular": False,
        "dow_mask": 0,
        "holidays_only": False,
        "so_op_work": [],
        "so_op_hol": [],
        "so_nonop_work": [],
        "so_nonop_hol": [],
        "spec_op": [],
        "spec_nonop": [],
        "bh_op": set(),
        "bh_nonop": set(),
    }

    reg = find_child(op_elem, "RegularDayType")
    if reg is not None:
        prof["has_regular"] = True
        if find_child(reg, "HolidaysOnly") is not None:
            prof["holidays_only"] = True
        dow = find_child(reg, "DaysOfWeek")
        if dow is not None:
            m = 0
            for ch in dow:
                t = local_tag(ch.tag)
                if t == "Monday":
                    m |= 1 << 0
                elif t == "Tuesday":
                    m |= 1 << 1
                elif t == "Wednesday":
                    m |= 1 << 2
                elif t == "Thursday":
                    m |= 1 << 3
                elif t == "Friday":
                    m |= 1 << 4
                elif t == "Saturday":
                    m |= 1 << 5
                elif t == "Sunday":
                    m |= 1 << 6
                elif t == "MondayToFriday":
                    m |= 0b0011111
                elif t == "MondayToSaturday":
                    m |= 0b0111111
                elif t == "MondayToSunday":
                    m |= 0b1111111
                elif t == "Weekend":
                    m |= 0b1100000
                elif t == "NotSaturday":
                    m |= 0b1011111
            prof["dow_mask"] = m

    so_dt = find_child(op_elem, "ServicedOrganisationDayType")
    if so_dt is not None:
        for ops in find_children(so_dt, "DaysOfOperation"):
            for wd in find_children(ops, "WorkingDays"):
                for ref in find_children(wd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_op_work"].append(ref.text.strip())
            for hd in find_children(ops, "Holidays"):
                for ref in find_children(hd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_op_hol"].append(ref.text.strip())
        for nops in find_children(so_dt, "DaysOfNonOperation"):
            for wd in find_children(nops, "WorkingDays"):
                for ref in find_children(wd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_nonop_work"].append(ref.text.strip())
            for hd in find_children(nops, "Holidays"):
                for ref in find_children(hd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_nonop_hol"].append(ref.text.strip())

    spec = find_child(op_elem, "SpecialDaysOperation")
    if spec is not None:
        for ops in find_children(spec, "DaysOfOperation"):
            prof["spec_op"].extend(parse_date_ranges(ops))
        for nops in find_children(spec, "DaysOfNonOperation"):
            prof["spec_nonop"].extend(parse_date_ranges(nops))

    bh = find_child(op_elem, "BankHolidayOperation")
    if bh is not None:
        for ops in find_children(bh, "DaysOfOperation"):
            for ch in ops:
                prof["bh_op"].add(local_tag(ch.tag))
        for nops in find_children(bh, "DaysOfNonOperation"):
            for ch in nops:
                prof["bh_nonop"].add(local_tag(ch.tag))

    return prof


def evaluate_txc_7day_mask(
    service_prof,
    vj_prof,
    svc_start,
    svc_end,
    serviced_orgs,
    date_objs,
    bank_hol_tags_by_date,
):
    """Evaluate exact 7-day bitmask for a TransXChange VehicleJourney."""
    # Inherit from service profile when VJ omits a sub-profile
    if vj_prof and vj_prof["has_regular"]:
        base_dow = vj_prof["dow_mask"]
        holidays_only = vj_prof["holidays_only"]
    elif service_prof and service_prof["has_regular"]:
        base_dow = service_prof["dow_mask"]
        holidays_only = service_prof["holidays_only"]
    else:
        base_dow = 0b1111111
        holidays_only = False

    has_vj_so = bool(
        vj_prof
        and (
            vj_prof["so_op_work"]
            or vj_prof["so_op_hol"]
            or vj_prof["so_nonop_work"]
            or vj_prof["so_nonop_hol"]
        )
    )
    so_src = vj_prof if has_vj_so else service_prof

    spec_op = (vj_prof["spec_op"] if (vj_prof and vj_prof["spec_op"]) else []) + (
        service_prof["spec_op"] if (service_prof and service_prof["spec_op"]) else []
    )
    spec_nonop = (vj_prof["spec_nonop"] if (vj_prof and vj_prof["spec_nonop"]) else []) + (
        service_prof["spec_nonop"] if (service_prof and service_prof["spec_nonop"]) else []
    )

    bh_op = (vj_prof["bh_op"] if (vj_prof and vj_prof["bh_op"]) else set()) or (
        service_prof["bh_op"] if service_prof else set()
    )
    bh_nonop = (vj_prof["bh_nonop"] if (vj_prof and vj_prof["bh_nonop"]) else set()) or (
        service_prof["bh_nonop"] if service_prof else set()
    )

    mask = 0
    for d, _py_wd, bit in date_objs:
        if svc_start and d < svc_start:
            continue
        if svc_end and d > svc_end:
            continue

        runs = False if holidays_only else bool(base_dow & bit)

        # Apply BankHolidayOperation
        bh_tags = bank_hol_tags_by_date[d]
        if bh_tags:
            if bh_tags & bh_nonop:
                runs = False
            if bh_tags & bh_op:
                runs = True

        # Apply ServicedOrganisationDayType (school term/holiday calendars)
        if so_src:
            if runs and (so_src["so_op_work"] or so_src["so_op_hol"]):
                matched_so = False
                for org_code in so_src["so_op_work"]:
                    org = serviced_orgs.get(org_code)
                    if not org:
                        # Unknown org ref: fail-open on weekdays
                        matched_so = True
                        break
                    if org["work"]:
                        if date_in_ranges(d, org["work"]) and not date_in_ranges(d, org["hol"]):
                            matched_so = True
                            break
                    elif org["hol"]:
                        if not date_in_ranges(d, org["hol"]):
                            matched_so = True
                            break
                    else:
                        matched_so = True
                        break
                if not matched_so:
                    for org_code in so_src["so_op_hol"]:
                        org = serviced_orgs.get(org_code)
                        if org and org["hol"] and date_in_ranges(d, org["hol"]):
                            matched_so = True
                            break
                runs = matched_so

            if runs and so_src["so_nonop_work"]:
                for org_code in so_src["so_nonop_work"]:
                    org = serviced_orgs.get(org_code)
                    if org and org["work"] and date_in_ranges(d, org["work"]):
                        runs = False
                        break

            if runs and so_src["so_nonop_hol"]:
                for org_code in so_src["so_nonop_hol"]:
                    org = serviced_orgs.get(org_code)
                    if org and org["hol"] and date_in_ranges(d, org["hol"]):
                        runs = False
                        break

        # Apply SpecialDaysOperation (highest precedence)
        if spec_op and date_in_ranges(d, spec_op):
            runs = True
        if spec_nonop and date_in_ranges(d, spec_nonop):
            runs = False

        if runs:
            mask |= bit

    return mask


def auto_split_opposite_directions(patterns_data, stops_list):
    """
    Many council TNDS files mark both morning and afternoon trips as 'outbound'.
    If only one direction exists, detect patterns whose start->end is reversed
    relative to the main anchor and split them cleanly into direction 1 so the
    UI's Reverse (⇄) button works naturally.
    """
    seqs = list(patterns_data.keys())
    if len(seqs) < 2:
        return patterns_data, {}

    main_anchor = pick_corridor_anchor(seqs, patterns_data)
    m_start = stops_list[main_anchor[0]]
    m_end = stops_list[main_anchor[-1]]
    corridor_len = haversine_km(m_start[3], m_start[4], m_end[3], m_end[4])
    if corridor_len < 0.8:
        return patterns_data, {}

    dir0 = {}
    dir1 = {}
    main_set = set(main_anchor)

    for seq, pdata in patterns_data.items():
        if seq == main_anchor or match_subsequence(seq, main_anchor, main_set) is not None:
            dir0[seq] = pdata
            continue
        p_start = stops_list[seq[0]]
        p_end = stops_list[seq[-1]]
        same_score = haversine_km(p_start[3], p_start[4], m_start[3], m_start[4]) + haversine_km(
            p_end[3], p_end[4], m_end[3], m_end[4]
        )
        rev_score = haversine_km(p_start[3], p_start[4], m_end[3], m_end[4]) + haversine_km(
            p_end[3], p_end[4], m_start[3], m_start[4]
        )
        if rev_score + 0.5 < same_score:
            dir1[seq] = pdata
        else:
            dir0[seq] = pdata

    return dir0, dir1


def parse_tnds_xml_bytes(
    xml_bytes,
    region_code,
    today,
    date_objs,
    bank_hol_tags_by_date,
    bods_line_stops,
    stops_list,
    stop_id_to_idx,
    naptan_stops,
):
    """
    Parse one TNDS TransXChange XML document.
    Fast-skips services already covered by BODS (>=25% stop overlap for the same
    line number), and returns extracted route clusters for missing services.
    """
    try:
        root = ET.fromstring(xml_bytes)
    except Exception:
        return []

    services_elem = find_child(root, "Services")
    if services_elem is None:
        return []

    # 1. Inspect Services & Lines early so we can fast-skip expired or BODS-covered files
    services = {}
    all_file_lines = set()
    horizon_end = today + datetime.timedelta(days=30)

    for svc in find_children(services_elem, "Service"):
        mode = child_text(svc, "Mode").lower()
        if mode and mode not in ("bus", "coach"):
            continue

        op_period = find_child(svc, "OperatingPeriod")
        svc_start = parse_iso_date(child_text(op_period, "StartDate"))
        svc_end = parse_iso_date(child_text(op_period, "EndDate"))
        if svc_end and svc_end < today:
            continue
        if svc_start and svc_start > horizon_end:
            continue

        svc_code = child_text(svc, "ServiceCode") or "SVC"
        lines_elem = find_child(svc, "Lines")
        line_map = {}
        if lines_elem is not None:
            for ln in find_children(lines_elem, "Line"):
                lid = ln.attrib.get("id", "")
                lname = child_text(ln, "LineName")
                if lname:
                    line_map[lid] = lname
                    all_file_lines.add(normalize_line_key(lname))
        if not line_map:
            continue

        services[svc_code] = {
            "elem": svc,
            "start": svc_start,
            "end": svc_end,
            "lines": line_map,
            "op_ref": child_text(svc, "RegisteredOperatorRef"),
            "profile": parse_operating_profile(find_child(svc, "OperatingProfile")),
        }

    if not services:
        return []

    # 2. Extract StopPoints in this file and perform fast BODS deduplication check
    stop_points_elem = find_child(root, "StopPoints")
    file_stops_meta = {}
    file_stop_ids = set()

    if stop_points_elem is not None:
        for sp in stop_points_elem:
            t = local_tag(sp.tag)
            if t == "AnnotatedStopPointRef":
                atco = child_text(sp, "StopPointRef")
                if not atco:
                    continue
                file_stop_ids.add(atco)
                common = child_text(sp, "CommonName")
                loc = child_text(sp, "LocalityName")
                ind = child_text(sp, "Indicator")[:24]
                if loc and common and loc.lower() not in common.lower():
                    full_name = f"{loc}, {common}"
                else:
                    full_name = common or loc or atco
                file_stops_meta[atco] = (full_name, ind, None, None)
            elif t == "StopPoint":
                atco = child_text(sp, "AtcoCode")
                if not atco:
                    continue
                file_stop_ids.add(atco)
                desc = find_child(sp, "Descriptor")
                common = child_text(desc, "CommonName")
                ind = child_text(desc, "Indicator")[:24]
                lat, lng = None, None
                place = find_child(sp, "Place")
                loc_el = find_child(place, "Location")
                if loc_el is not None:
                    try:
                        lat_s = child_text(loc_el, "Latitude")
                        lng_s = child_text(loc_el, "Longitude")
                        if lat_s and lng_s:
                            lat = round(float(lat_s), 5)
                            lng = round(float(lng_s), 5)
                    except Exception:
                        lat, lng = None, None
                file_stops_meta[atco] = (common or atco, ind, lat, lng)

    if len(file_stop_ids) < 2:
        return []

    # Fast check: which lines in this file are MISSING from BODS?
    missing_lines_norm = set()
    for norm_ln in all_file_lines:
        existing_stops = bods_line_stops.get(norm_ln)
        if not existing_stops:
            missing_lines_norm.add(norm_ln)
        else:
            overlap = len(file_stop_ids & existing_stops)
            threshold = max(2, int(len(file_stop_ids) * 0.25))
            if overlap < threshold:
                missing_lines_norm.add(norm_ln)

    if not missing_lines_norm:
        return []

    # 3. Operators
    operators = {}
    ops_elem = find_child(root, "Operators")
    if ops_elem is not None:
        for op in find_children(ops_elem, "Operator"):
            oid = op.attrib.get("id", "")
            oname = (
                child_text(op, "TradingName")
                or child_text(op, "OperatorShortName")
                or child_text(op, "OperatorNameOnLicence")
                or "UK Bus"
            )
            operators[oid] = oname

    # 4. ServicedOrganisations (School term/holiday dates!)
    serviced_orgs = {}
    so_root = find_child(root, "ServicedOrganisations")
    if so_root is not None:
        for so in find_children(so_root, "ServicedOrganisation"):
            code = child_text(so, "OrganisationCode")
            if not code:
                continue
            work_ranges = parse_date_ranges(find_child(so, "WorkingDays"))
            hol_ranges = parse_date_ranges(find_child(so, "Holidays"))
            serviced_orgs[code] = {"work": work_ranges, "hol": hol_ranges}

    # 5. JourneyPatternSections -> TimingLinks
    jps_map = {}
    jps_root = find_child(root, "JourneyPatternSections")
    if jps_root is None:
        return []

    for jps in find_children(jps_root, "JourneyPatternSection"):
        jps_id = jps.attrib.get("id", "")
        links = []
        for tl in find_children(jps, "JourneyPatternTimingLink"):
            tl_id = tl.attrib.get("id", "")
            fr = find_child(tl, "From")
            to = find_child(tl, "To")
            fr_stop = child_text(fr, "StopPointRef")
            to_stop = child_text(to, "StopPointRef")
            if not fr_stop or not to_stop:
                continue
            fr_wait = parse_iso_duration_secs(child_text(fr, "WaitTime"))
            to_wait = parse_iso_duration_secs(child_text(to, "WaitTime"))
            run_s = parse_iso_duration_secs(child_text(tl, "RunTime"))
            links.append((tl_id, fr_stop, to_stop, fr_wait, to_wait, run_s))
        if links:
            jps_map[jps_id] = links

    # 6. JourneyPatterns per Service
    jp_map = {}  # jp_id -> (svc_code, d_id, headsign, links_list)
    for svc_code, sdata in services.items():
        std = find_child(sdata["elem"], "StandardService")
        if std is None:
            continue
        svc_origin = child_text(std, "Origin")
        svc_dest = child_text(std, "Destination")

        for jp in find_children(std, "JourneyPattern"):
            jp_id = jp.attrib.get("id", "")
            if not jp_id:
                continue
            dir_str = child_text(jp, "Direction").lower()
            d_id = 1 if dir_str in ("inbound", "anticlockwise") else 0
            dest_disp = child_text(jp, "DestinationDisplay") or (
                svc_origin if d_id == 1 and svc_origin else svc_dest
            )
            sec_refs = [
                (ch.text or "").strip()
                for ch in find_children(jp, "JourneyPatternSectionRefs")
                if ch.text and ch.text.strip()
            ]
            combined_links = []
            for sref in sec_refs:
                combined_links.extend(jps_map.get(sref, []))
            if combined_links:
                jp_map[jp_id] = (svc_code, d_id, dest_disp, combined_links)

    if not jp_map:
        return []

    # 7. VehicleJourneys (2-pass resolution for VehicleJourneyRef inheritance)
    vj_root = find_child(root, "VehicleJourneys")
    if vj_root is None:
        return []

    raw_vjs = []
    vj_by_code = {}
    for vj in find_children(vj_root, "VehicleJourney"):
        vcode = child_text(vj, "VehicleJourneyCode")
        jp_ref = child_text(vj, "JourneyPatternRef")
        vj_ref = child_text(vj, "VehicleJourneyRef")
        line_ref = child_text(vj, "LineRef")
        svc_ref = child_text(vj, "ServiceRef")
        dep_str = child_text(vj, "DepartureTime")
        if not dep_str:
            continue
        entry = {
            "elem": vj,
            "code": vcode,
            "jp_ref": jp_ref,
            "vj_ref": vj_ref,
            "line_ref": line_ref,
            "svc_ref": svc_ref,
            "dep_str": dep_str,
        }
        raw_vjs.append(entry)
        if vcode:
            vj_by_code[vcode] = entry

    def resolve_stop_idx(atco):
        s_idx = stop_id_to_idx.get(atco)
        if s_idx is not None:
            return s_idx
        nap = naptan_stops.get(atco)
        meta = file_stops_meta.get(atco)
        if nap is not None:
            name, ind, lat, lng = nap
            if meta:
                if not ind and meta[1]:
                    ind = meta[1]
            s_idx = len(stops_list)
            stop_id_to_idx[atco] = s_idx
            stops_list.append((atco, name, ind, lat, lng))
            return s_idx
        if meta and meta[2] is not None and meta[3] is not None:
            s_idx = len(stops_list)
            stop_id_to_idx[atco] = s_idx
            stops_list.append((atco, meta[0], meta[1], meta[2], meta[3]))
            return s_idx
        return None

    # Group extracted trips by (svc_code, line_name) -> d_id -> pat_seq
    grouped_routes = defaultdict(lambda: {"op": "UK Bus", "dirs": defaultdict(dict)})

    for entry in raw_vjs:
        jp_ref = entry["jp_ref"]
        line_ref = entry["line_ref"]
        svc_ref = entry["svc_ref"]

        cur = entry
        depth = 0
        while not jp_ref and cur.get("vj_ref") and depth < 6:
            parent = vj_by_code.get(cur["vj_ref"])
            if not parent:
                break
            jp_ref = parent.get("jp_ref", "")
            if not line_ref:
                line_ref = parent.get("line_ref", "")
            if not svc_ref:
                svc_ref = parent.get("svc_ref", "")
            cur = parent
            depth += 1

        jp_info = jp_map.get(jp_ref)
        if not jp_info:
            continue
        jp_svc_code, d_id, jp_headsign, links = jp_info
        svc_code = svc_ref or jp_svc_code
        sdata = services.get(svc_code)
        if not sdata:
            continue

        line_name = sdata["lines"].get(line_ref)
        if not line_name:
            if len(sdata["lines"]) == 1:
                line_name = next(iter(sdata["lines"].values()))
            else:
                continue

        if normalize_line_key(line_name) not in missing_lines_norm:
            continue

        vj_el = entry["elem"]
        base_dep_secs = parse_time_to_secs(entry["dep_str"])
        if base_dep_secs is None:
            continue

        day_shift_str = child_text(vj_el, "DepartureDayShift")
        if day_shift_str:
            try:
                base_dep_secs += int(day_shift_str) * 86400
            except Exception:
                pass

        # Expand frequency-based journeys if present
        dep_times_secs = [base_dep_secs]
        freq_el = find_child(vj_el, "Frequency")
        if freq_el is not None:
            end_s = parse_time_to_secs(child_text(freq_el, "EndTime"))
            interval_el = find_child(freq_el, "Interval")
            step_s = parse_iso_duration_secs(
                child_text(interval_el, "ScheduledFrequency") or child_text(freq_el, "ScheduledFrequency")
            )
            if end_s is not None and step_s >= 60 and end_s > base_dep_secs:
                t_cur = base_dep_secs + step_s
                while t_cur <= end_s and len(dep_times_secs) < 120:
                    dep_times_secs.append(t_cur)
                    t_cur += step_s

        # Optional per-link runtime/waittime overrides on this VehicleJourney
        tl_overrides = {}
        for vjtl in find_children(vj_el, "VehicleJourneyTimingLink"):
            ref_id = child_text(vjtl, "JourneyPatternTimingLinkRef")
            if not ref_id:
                continue
            ov_fr = find_child(vjtl, "From")
            ov_to = find_child(vjtl, "To")
            tl_overrides[ref_id] = (
                parse_iso_duration_secs(child_text(ov_fr, "WaitTime")) if ov_fr is not None else None,
                parse_iso_duration_secs(child_text(ov_to, "WaitTime")) if ov_to is not None else None,
                parse_iso_duration_secs(child_text(vjtl, "RunTime")) if find_child(vjtl, "RunTime") is not None else None,
            )

        # Build relative stop sequence + relative elapsed seconds
        rel_stops = []
        rel_secs = []
        elapsed = 0
        for i_link, (tl_id, fr_stop, to_stop, fr_wait, to_wait, run_s) in enumerate(links):
            ov = tl_overrides.get(tl_id)
            if ov:
                if ov[0] is not None:
                    fr_wait = ov[0]
                if ov[1] is not None:
                    to_wait = ov[1]
                if ov[2] is not None:
                    run_s = ov[2]

            if i_link == 0:
                s0 = resolve_stop_idx(fr_stop)
                if s0 is not None:
                    rel_stops.append(s0)
                    rel_secs.append(elapsed)
                elapsed += fr_wait
            else:
                if fr_wait > 0:
                    # Wait time on `From` of next link (avoid double-counting if prev `To` already waited)
                    prev_to_wait = links[i_link - 1][4]
                    if fr_wait > prev_to_wait:
                        elapsed += fr_wait - prev_to_wait
                        if rel_secs:
                            rel_secs[-1] = elapsed

            elapsed += run_s
            s_to = resolve_stop_idx(to_stop)
            if s_to is not None:
                if not rel_stops or rel_stops[-1] != s_to:
                    rel_stops.append(s_to)
                    rel_secs.append(elapsed + to_wait)
            elapsed += to_wait

        if len(rel_stops) < 2:
            continue

        vj_prof = parse_operating_profile(find_child(vj_el, "OperatingProfile"))
        mask = evaluate_txc_7day_mask(
            sdata["profile"],
            vj_prof,
            sdata["start"],
            sdata["end"],
            serviced_orgs,
            date_objs,
            bank_hol_tags_by_date,
        )

        vj_headsign = child_text(vj_el, "DestinationDisplay") or jp_headsign
        op_name = operators.get(sdata["op_ref"], "UK Bus")
        route_key = (svc_code, line_name)
        g_entry = grouped_routes[route_key]
        g_entry["op"] = op_name

        pat_seq = tuple(rel_stops)
        rd_map = g_entry["dirs"][d_id]
        p_entry = rd_map.get(pat_seq)
        if p_entry is None:
            p_entry = {"weight": 0, "trips": [], "headsigns": defaultdict(int)}
            rd_map[pat_seq] = p_entry

        w = mask.bit_count() if mask else 0
        for dep_s in dep_times_secs:
            dep_arr = array("H")
            valid_trip = True
            for r_s in rel_secs:
                dm = (dep_s + r_s) // 60
                if dm < 0 or dm >= DEP_NONE:
                    valid_trip = False
                    break
                dep_arr.append(dm)
            if not valid_trip:
                continue
            # If inactive this week (e.g. school holiday), keep max 1 fallback trip per pattern
            if mask == 0 and p_entry["trips"]:
                continue
            p_entry["weight"] += w
            p_entry["trips"].append((mask, dep_arr))
            if vj_headsign:
                p_entry["headsigns"][vj_headsign] += max(1, w)

    # Final per-route BODS overlap verification (using exact resolved route stops)
    results = []
    for (svc_code, line_name), g_entry in grouped_routes.items():
        dirs_map = g_entry["dirs"]
        if not dirs_map:
            continue

        route_stop_ids = set()
        for d_id, pmap in dirs_map.items():
            for seq in pmap.keys():
                for s_idx in seq:
                    route_stop_ids.add(stops_list[s_idx][0])

        norm_ln = normalize_line_key(line_name)
        existing_stops = bods_line_stops.get(norm_ln)
        if existing_stops:
            overlap = len(route_stop_ids & existing_stops)
            if overlap >= max(2, int(len(route_stop_ids) * 0.25)):
                continue

        # Auto-split opposite-direction school/council services both tagged outbound
        if len(dirs_map) == 1 and 0 in dirs_map:
            d0, d1 = auto_split_opposite_directions(dirs_map[0], stops_list)
            dirs_map = {0: d0}
            if d1:
                dirs_map[1] = d1

        results.append({
            "raw_id": f"{region_code}-{svc_code}-{line_name}",
            "number": line_name,
            "operator": g_entry["op"],
            "dirs_map": dirs_map,
        })

    return results


def merge_tnds_routes(
    today,
    today_str,
    date_objs,
    bods_line_stops,
    stops_list,
    stop_id_to_idx,
    used_clean_ids,
    route_summaries,
    prefix_index_records,
):
    """Download TNDS regional zips over FTP and merge all routes missing from BODS."""
    if not TNDS_USER or not TNDS_PASS:
        print("TNDS_USER / TNDS_PASS not configured; skipping TNDS merge.")
        return 0, 0

    naptan_stops = download_naptan_stops()

    try:
        print(f"Connecting to TNDS FTP ({TNDS_HOST}) ...")
        ftp = connect_tnds_ftp()
        zip_targets = discover_tnds_zip_files(ftp)
        print(f"Discovered {len(zip_targets)} TNDS regional archive(s): {[r for r, _ in zip_targets]}")
    except Exception as exc:
        print(f"Warning: TNDS FTP connection failed ({exc}); continuing with BODS routes only.")
        del naptan_stops
        return 0, 0

    tnds_written = 0
    tnds_variants = 0

    for region_code, remote_path in zip_targets:
        local_zip = Path(f"tnds_{region_code}.zip")
        is_scotland = region_code == "S"
        bank_hol_tags_by_date = {
            d: get_uk_bank_holiday_tags(d, is_scotland=is_scotland)
            for d, _, _ in date_objs
        }

        downloaded = False
        for attempt in range(2):
            try:
                if attempt > 0:
                    try:
                        ftp.quit()
                    except Exception:
                        pass
                    ftp = connect_tnds_ftp()
                print(f"Downloading TNDS {region_code} ({remote_path}) ...")
                with open(local_zip, "wb") as f:
                    ftp.retrbinary(f"RETR {remote_path}", f.write, blocksize=262144)
                downloaded = True
                break
            except Exception as exc:
                print(f"Warning: TNDS {region_code} download attempt {attempt + 1} failed: {exc}")

        if not downloaded:
            local_zip.unlink(missing_ok=True)
            continue

        reg_routes = 0
        try:
            with zipfile.ZipFile(local_zip, "r") as zf:
                xml_names = [n for n in zf.namelist() if n.lower().endswith(".xml")]
                for xname in xml_names:
                    try:
                        xml_bytes = zf.read(xname)
                    except Exception:
                        continue
                    extracted = parse_tnds_xml_bytes(
                        xml_bytes,
                        region_code,
                        today,
                        date_objs,
                        bank_hol_tags_by_date,
                        bods_line_stops,
                        stops_list,
                        stop_id_to_idx,
                        naptan_stops,
                    )
                    for rinfo in extracted:
                        main_dirs = []
                        var_dirs = []
                        for d_id in sorted(rinfo["dirs_map"].keys()):
                            pmap = rinfo["dirs_map"][d_id]
                            if not pmap:
                                continue
                            m_dir, v_dirs = cluster_direction_patterns(d_id, pmap, stops_list)
                            if m_dir:
                                main_dirs.append(m_dir)
                            var_dirs.extend(v_dirs)

                        var_dirs.sort(key=lambda d: (d["dirId"], -d.get("weeklyRuns", 0)))
                        ok = write_route_artifacts(
                            "tnds",
                            rinfo["raw_id"],
                            rinfo["number"],
                            rinfo["operator"],
                            main_dirs,
                            var_dirs,
                            today_str,
                            used_clean_ids,
                            route_summaries,
                            prefix_index_records,
                            bods_line_stops=bods_line_stops,
                        )
                        if ok:
                            tnds_written += 1
                            tnds_variants += len(var_dirs)
                            reg_routes += 1
        except Exception as exc:
            print(f"Warning: Failed reading TNDS {region_code} archive: {exc}")
        finally:
            local_zip.unlink(missing_ok=True)
            gc.collect()

        print(f"TNDS {region_code}: merged +{reg_routes} missing routes")

    try:
        ftp.quit()
    except Exception:
        pass
    del naptan_stops
    gc.collect()

    return tnds_written, tnds_variants


# ==============================================================================
# MAIN PIPELINE
# ==============================================================================
def main():
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)

    today, today_str, date_to_bit, date_list, date_objs, iso_dates_by_dow = get_next_7_uk_dates()
    print(f"Building 7-day UK schedule starting {today_str} ({iso_dates_by_dow})")

    zip_path = Path("bods_gtfs.zip")
    print(f"Downloading BODS GTFS ({FEED_SCOPE}) from {GTFS_URL} ...")
    req = urllib.request.Request(GTFS_URL, headers={"User-Agent": "UKBus-PWA-Builder/4.0"})
    with urllib.request.urlopen(req, timeout=360) as resp, open(zip_path, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    print(f"Downloaded {zip_path.stat().st_size / (1024 * 1024):.1f} MB")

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
        print(f"Resolved {len(active_services)} active BODS services for next 7 days")

        # 3. Stops (kept alive for TNDS stop reuse as well)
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
        print(f"Loaded {len(stops_list)} BODS stops")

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
        print(f"Loaded {len(routes_meta)} raw BODS routes")

        # 5. Trips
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
        print(f"Selected {len(trips_keep)} BODS trips for full stop-time extraction")

        # 6. Stream stop_times.txt line-by-line into compact C unsigned 64-bit arrays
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

        print(f"Extracted stop sequences for {len(trip_packed_stops)} BODS trips")

    zip_path.unlink(missing_ok=True)

    # 7. Group BODS trips into unique stop-sequence patterns per (route_id, direction_id)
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

    # 8. Cluster BODS patterns into Main Corridor + Special Detour Variants
    routes_dirs = defaultdict(lambda: {"main": [], "variants": []})

    while patterns_by_rd:
        (rid, d_id), patterns_data = patterns_by_rd.popitem()
        main_dir, var_dirs = cluster_direction_patterns(d_id, patterns_data, stops_list)
        if main_dir:
            routes_dirs[rid]["main"].append(main_dir)
        routes_dirs[rid]["variants"].extend(var_dirs)

    gc.collect()

    # 9. Write BODS JSON outputs + record stop coverage for TNDS deduplication
    route_summaries = []
    prefix_index_records = []
    used_clean_ids = set()
    bods_line_stops = defaultdict(set)

    bods_written = 0
    bods_variants = 0

    for rid, grouped in routes_dirs.items():
        meta = routes_meta[rid]
        main_dirs = sorted(grouped["main"], key=lambda d: d["dirId"])
        var_dirs = sorted(
            grouped["variants"],
            key=lambda d: (d["dirId"], -d.get("weeklyRuns", 0)),
        )
        ok = write_route_artifacts(
            "bods",
            rid,
            meta["number"],
            meta["operator"],
            main_dirs,
            var_dirs,
            today_str,
            used_clean_ids,
            route_summaries,
            prefix_index_records,
            bods_line_stops=bods_line_stops,
        )
        if ok:
            bods_written += 1
            bods_variants += len(var_dirs)

    del routes_dirs
    del routes_meta
    gc.collect()
    print(f"BODS phase complete: {bods_written} routes (+{bods_variants} special variants)")

    # 10. Merge missing routes (e.g. Vision Bus 925, school & council routes, Scotland, Wales) from TNDS FTP
    tnds_written, tnds_variants = merge_tnds_routes(
        today,
        today_str,
        date_objs,
        bods_line_stops,
        stops_list,
        stop_id_to_idx,
        used_clean_ids,
        route_summaries,
        prefix_index_records,
    )

    total_written = bods_written + tnds_written
    total_variants = bods_variants + tnds_variants
    sources = ["bods", "tnds"] if tnds_written > 0 else ["bods"]

    with open(OUT_DIR / "meta.json", "w", encoding="utf-8") as f:
        json.dump(
            {
                "version": 2,
                "feed": FEED_SCOPE,
                "sources": sources,
                "generatedDate": today_str,
                "weekDates": iso_dates_by_dow,
                "routesCount": total_written,
                "bodsRoutesCount": bods_written,
                "tndsRoutesCount": tnds_written,
                "variantsCount": total_variants,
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
        f"DONE! Total {total_written} routes (BODS: {bods_written}, TNDS backfill: +{tnds_written}; "
        f"+{total_variants} special detour variants), {len(prefix_index_records)} prefix records."
    )


if __name__ == "__main__":
    main()
