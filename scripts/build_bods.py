from array import array
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import datetime
import ftplib
import gc
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from zoneinfo import ZoneInfo

# ==============================================================================
# UKBus BODS + TNDS + NaPTAN + P2P Spatial Tiles Builder v4.7
# - Primary source: DfT BODS GTFS (all UK or regional feed)
# - Backfill source: Traveline National Dataset (TNDS) via curl FTP + DfT NaPTAN
# - AdaptiveConcurrencyController starts at max 6 parallel FTP streams and
#   automatically scales down (6 -> 5 -> 4 -> ...) if the FTP server enforces a
#   concurrent connection ceiling (e.g. FTP 421 / too many connections).
# - Queries archive sizes first and schedules largest archives first (LPT) so
#   all 11 GB regions finish together in minimal wall-clock time (~9-15 mins).
# - Zero-loss byte pre-screening skips already-covered BODS XMLs in ~0.1ms.
# - 7-day independent UK schedule (Europe/London), per-stop exact times,
#   mid-route starts, short workings, special detour variants, bank holidays,
#   and school ServicedOrganisations calendars.
# - Exports compact UK-wide P2P spatial tiles (_site/data/p2p/) and UK
#   Hopper/Fare scheme classification (Bee Network, TfL, Lothian, etc.).
# - Downloads DfT NaPTAN first and applies authoritative WGS84 coordinates,
#   indicators & bearings across ALL BODS and TNDS stops.
# - Preserves special routes & detour variants even on non-operating days /
#   school holidays (distinct inactive shapes/headsigns + wider TNDS window).
# - NEW in v4.7: Resilient curl-based HTTP downloader with stall detection,
#   keepalive, byte-range resume, HTTP/1.1 fallback & zip/CSV validation for
#   BODS GTFS and NaPTAN (prevents http.client.IncompleteRead crashes).
# ==============================================================================

FEED_SCOPE = os.environ.get("BODS_FEED", "all").strip() or "all"
GTFS_URL = f"https://data.bus-data.dft.gov.uk/timetable/download/gtfs-file/{FEED_SCOPE}/"
NAPTAN_CSV_URL = "https://naptan.api.dft.gov.uk/v1/access-nodes?dataFormat=CSV"
NAPTAN_BEARING_LABELS = {
    "N": "Northbound",
    "NE": "NE-bound",
    "E": "Eastbound",
    "SE": "SE-bound",
    "S": "Southbound",
    "SW": "SW-bound",
    "W": "Westbound",
    "NW": "NW-bound",
}
BANK_HOLIDAYS_URL = "https://www.gov.uk/bank-holidays.json"

TNDS_HOST = os.environ.get("TNDS_HOST", "ftp.tnds.basemap.co.uk").strip()
TNDS_USER = os.environ.get("TNDS_USER", "").strip()
TNDS_PASS = os.environ.get("TNDS_PASS", "").strip()

try:
    TNDS_MAX_WORKERS = max(1, min(8, int(os.environ.get("TNDS_MAX_WORKERS", "6"))))
except Exception:
    TNDS_MAX_WORKERS = 6

# Default fallback order (largest / highest-priority regions first) if FTP SIZE is unavailable
TNDS_REGION_CODES = ["NW", "S", "SE", "SW", "L", "WM", "W", "Y", "EA", "EM", "NE"]

# Soft budget (38 mins) matching workflow timeout-minutes: 45 so all 11 regions always finish & deploy
TIME_BUDGET_SECS = 38 * 60

OUT_DIR = Path("_site/data")
ROUTES_DIR = OUT_DIR / "routes"
P2P_DIR = OUT_DIR / "p2p"

# P2P Spatial Grid resolution (~27.8 km x ~26-28 km across UK latitudes)
P2P_LAT_STEP = 0.25
P2P_LNG_STEP = 0.40

DEP_NONE = 65535
UK_TZ = ZoneInfo("Europe/London")

# Thread-safe logging lock so parallel curl workers never interleave log lines
_LOG_LOCK = threading.Lock()

# Compiled regex for ISO-8601 TransXChange durations (e.g. PT3M, PT1H5M30S)
ISO_DUR_RE = re.compile(r"PT(?:(\d+)H)?(?:(\d+)M)?(?:(\d+(?:\.\d+)?)S)?")

# Compiled byte regexes for ultra-fast, zero-loss TNDS pre-screening before XML DOM parsing
TXC_VJ_OPEN_RE = re.compile(rb"<(?:[A-Za-z0-9_]+:)?VehicleJourneys(?:\s|>)")
TXC_LINE_RE = re.compile(
    rb"<(?:[A-Za-z0-9_]+:)?LineName[^>]*>([^<]+)</(?:[A-Za-z0-9_]+:)?LineName>"
)
TXC_STOPPOINTS_OPEN_RE = re.compile(rb"<(?:[A-Za-z0-9_]+:)?StopPoints(?:\s|>)")
TXC_STOPPOINTS_CLOSE_RE = re.compile(rb"</(?:[A-Za-z0-9_]+:)?StopPoints>")
TXC_STOP_REF_RE = re.compile(
    rb"<(?:[A-Za-z0-9_]+:)?(?:StopPointRef|AtcoCode)[^>]*>([^<]+)</(?:[A-Za-z0-9_]+:)?(?:StopPointRef|AtcoCode)>"
)
TXC_OP_RE = re.compile(
    rb"<(?:[A-Za-z0-9_]+:)?(?:TradingName|OperatorShortName|OperatorNameOnLicence)[^>]*>([^<]+)</(?:[A-Za-z0-9_]+:)?(?:TradingName|OperatorShortName|OperatorNameOnLicence)>"
)
TXC_NOC_RE = re.compile(
    rb"<(?:[A-Za-z0-9_]+:)?(?:NationalOperatorCode|OperatorCode)[^>]*>([^<]+)</(?:[A-Za-z0-9_]+:)?(?:NationalOperatorCode|OperatorCode)>"
)
TXC_DOW_TAG_RE = re.compile(
    rb"<(?:[A-Za-z0-9_]+:)?(MondayToSunday|MondayToSaturday|MondayToFriday|Weekend|NotMonday|NotTuesday|NotWednesday|NotThursday|NotFriday|NotSaturday|NotSunday|Monday|Tuesday|Wednesday|Thursday|Friday|Saturday|Sunday)(?:\s|/|>)")
_TXC_DOW_BIT_MAP = {
    b"Monday": 1 << 0,
    b"Tuesday": 1 << 1,
    b"Wednesday": 1 << 2,
    b"Thursday": 1 << 3,
    b"Friday": 1 << 4,
    b"Saturday": 1 << 5,
    b"Sunday": 1 << 6,
    b"MondayToFriday": 0b0011111,
    b"MondayToSaturday": 0b0111111,
    b"MondayToSunday": 0b1111111,
    b"Weekend": 0b1100000,
    b"NotMonday": 0b1111110,
    b"NotTuesday": 0b1111101,
    b"NotWednesday": 0b1111011,
    b"NotThursday": 0b1110111,
    b"NotFriday": 0b1101111,
    b"NotSaturday": 0b1011111,
    b"NotSunday": 0b0111111,
}


def extract_txc_xml_dow_mask(xml_bytes):
    """
    Fast C-level byte scan computing the upper-bound 7-bit weekday mask across
    the entire TransXChange XML. Fails open (0x7F) if no DaysOfWeek tags appear.
    """
    mask = 0
    for tag in TXC_DOW_TAG_RE.findall(xml_bytes):
        mask |= _TXC_DOW_BIT_MAP.get(tag, 0)
        if mask == 0x7F:
            return 0x7F
    return mask if mask else 0x7F


def log(msg):
    with _LOG_LOCK:
        print(msg, flush=True)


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


def classify_fare_scheme(region, operator, all_coords):
    """
    Classify route into a UK fare / Hopper transfer scheme for P2P fare calculation:
      - 'bee'     : Greater Manchester Bee Network (£2 single, 60-min free Hopper, £5 daily cap)
      - 'tfl'     : London TfL buses (£1.85 single, 60-min free Hopper, £5.55 daily cap)
      - 'lothian' : Edinburgh Lothian daytime buses (£2.40 single, £5.70 TapTapCap)
      - 'coach'   : Commercial intercity / airport coaches (excluded from local bus caps)
      - 'scot'    : Other Scotland bus services
      - 'wales'   : Wales bus services
      - 'eng_cap' : England national bus fare cap (£3 -> £2 from 2027-01-01)
    """
    n = (operator or "").lower()

    if any(
        k in n
        for k in [
            "national express",
            "megabus",
            "flixbus",
            "scottish citylink",
            "oxford tube",
            "green line",
            "airlink",
            "airport express",
        ]
    ):
        return "coach"

    # 1. Greater Manchester Bee Network (check Metroline Manchester before London Metroline)
    if any(
        k in n
        for k in [
            "bee network",
            "tfgm",
            "go north west",
            "diamond bus north west",
            "first manchester",
            "stagecoach manchester",
            "metroline manchester",
        ]
    ):
        return "bee"

    # 2. London TfL
    if any(
        k in n
        for k in [
            "transport for london",
            "tfl",
            "london general",
            "london central",
            "london united",
            "london sovereign",
            "metroline travel",
            "metroline west",
            "arriva london",
            "stagecoach london",
            "east london",
            "selkent",
            "abellio london",
            "transport uk london",
            "blue triangle",
            "docklands buses",
            "go-ahead london",
            "ratp dev transit london",
            "sullivan buses",
        ]
    ):
        return "tfl"
    if region == "london" and ("london" in n or "metroline" in n):
        return "tfl"

    # 3. Remaining Greater Manchester local services (exclude cross-border non-franchised operators)
    non_bee_gm = [
        "stagecoach merseyside",
        "blackburn",
        "burnley",
        "transdev",
        "rosso",
        "preston bus",
        "high peak",
        "trentbarton",
        "arriva merseyside",
        "arriva north west",
        "warrington's own",
        "warringtons own",
        "d&g bus",
    ]
    if region == "manchester" and not any(k in n for k in non_bee_gm):
        if all_coords:
            in_gm = sum(
                1
                for lat, lng in all_coords
                if 53.32 <= lat <= 53.69 and -2.75 <= lng <= -1.95
            )
            if (in_gm / len(all_coords)) >= 0.75:
                return "bee"

    # 4. Edinburgh Lothian Buses
    if "lothian" in n:
        return "lothian"

    # 5. Wales
    if any(
        k in n
        for k in [
            "cardiff bus",
            "newport bus",
            "stagecoach south wales",
            "first cymru",
            "arriva buses wales",
            "trawscymru",
            "cymru",
            "nat group",
        ]
    ):
        return "wales"

    # 6. Scotland
    if region == "edinburgh" or any(
        k in n
        for k in [
            "mcgills",
            "mcgill's",
            "first glasgow",
            "first aberdeen",
            "first scotland",
            "stagecoach east scotland",
            "stagecoach west scotland",
            "stagecoach highlands",
            "west coast motors",
            "borders buses",
            "ember",
            "xplore dundee",
        ]
    ):
        return "scot"
    if all_coords:
        avg_lat = sum(lat for lat, _ in all_coords) / len(all_coords)
        if avg_lat >= 55.85:
            return "scot"

    # 7. Default: England national bus fare cap
    return "eng_cap"


def operator_color(op_name):
    primary = str(op_name or "").split(" / ")[0]
    n = primary.lower()
    if any(k in n for k in ["bee network", "go north west", "diamond bus north west", "tfgm"]):
        return "#FFCC00", "#111827"
    if "vision bus" in n:
        return "#0EA5E9", "#FFFFFF"
    if "stagecoach" in n:
        return "#0284C7", "#FFFFFF"
    if "transdev" in n or "blackburn" in n or "rosso" in n or "burnley" in n:
        return "#DC2626", "#FFFFFF"
    if "arriva" in n:
        return "#0D9488", "#FFFFFF"
    if "first" in n:
        return "#7C3AED", "#FFFFFF"
    if "national express" in n:
        return "#E11D48", "#FFFFFF"
    if "lothian" in n:
        return "#8C1D40", "#FFFFFF"
    if "london" in n or "tfl" in n or "abellio" in n or "metroline" in n:
        return "#DC241F", "#FFFFFF"
    if "go-ahead" in n or "go ahead" in n or "brighton" in n or "oxford" in n:
        return "#2563EB", "#FFFFFF"
    return "#4F46E5", "#FFFFFF"


def safe_filename(text):
    cleaned = re.sub(r"[^A-Za-z0-9_-]", "_", str(text or "")).strip("_")
    return (cleaned or "route")[:72]


def normalize_line_key(line_num):
    return re.sub(r"\s+", "", str(line_num or "").strip().upper())


NATURAL_SPLIT_RE = re.compile(r"(\d+)")


def natural_route_sort_key(rec):
    """Natural sort key matching frontend route ordering (1, 2, ..., 537, 537A, ..., X35)."""
    num_s = str(rec.get("number", "")).strip()
    m = re.match(r"^(\d+)", num_s)
    has_leading_int = 0 if m else 1
    leading_int = int(m.group(1)) if m else 0
    parts = [
        (0, int(tok)) if tok.isdigit() else (1, tok.lower())
        for tok in NATURAL_SPLIT_RE.split(num_s)
        if tok
    ]
    return (has_leading_int, leading_int, parts, str(rec.get("id", "")))


def parse_time_to_mins(t_str):
    if not t_str:
        return None
    parts = t_str.strip().split(":")
    if len(parts) < 2:
        return None
    try:
        h = int(parts[0])
        m = int(parts[1])
        s = int(parts[2]) if len(parts) > 2 else 0
        total = h * 60 + m + (1 if s >= 30 else 0)
        if 0 <= total < DEP_NONE:
            return total
        return None
    except Exception:
        return None


def parse_iso_duration_secs(dur_str):
    if not dur_str:
        return 0
    s = dur_str.strip().upper()
    if s.startswith("-"):
        return 0
    m = ISO_DUR_RE.search(s)
    if not m:
        return 0
    hrs = int(m.group(1) or 0)
    mins = int(m.group(2) or 0)
    secs = float(m.group(3) or 0.0)
    return max(0, int(round(hrs * 3600 + mins * 60 + secs)))


def parse_iso_date(d_str):
    if not d_str:
        return None
    s = d_str.strip()[:10]
    try:
        return datetime.date.fromisoformat(s)
    except Exception:
        return None


def get_next_7_uk_dates():
    now_uk = datetime.datetime.now(UK_TZ)
    today = now_uk.date()
    today_str = today.strftime("%Y%m%d")
    date_to_bit = {}
    date_list = []
    date_objs = []
    iso_dates_by_dow = {}
    for offset in range(7):
        d = today + datetime.timedelta(days=offset)
        d_str = d.strftime("%Y%m%d")
        py_wd = d.weekday()  # 0=Mon .. 6=Sun
        bit = 1 << py_wd
        date_to_bit[d_str] = bit
        date_list.append((d_str, py_wd, bit))
        date_objs.append((d, py_wd, bit))
        iso_dates_by_dow[str(py_wd)] = d.isoformat()
    return today, today_str, date_to_bit, date_list, date_objs, iso_dates_by_dow


def fetch_uk_bank_holidays(date_objs):
    """
    Download official GOV.UK bank holidays JSON so TNDS <BankHolidayOperation>
    accurately reflects England & Wales and Scotland bank holidays.
    """
    tags_by_region_date = {"ew": defaultdict(set), "sc": defaultdict(set)}
    target_isos = {d.isoformat() for d, _, _ in date_objs}
    try:
        req = urllib.request.Request(BANK_HOLIDAYS_URL, headers={"User-Agent": "UKBus-PWA-Builder/4.7"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        for div_key, bucket in [("england-and-wales", "ew"), ("scotland", "sc")]:
            events = data.get(div_key, {}).get("events", [])
            for ev in events:
                iso = ev.get("date", "")
                if iso not in target_isos:
                    continue
                title = (ev.get("title") or "").lower()
                tags = tags_by_region_date[bucket][iso]
                tags.add("AllBankHolidays")
                if "christmas" in title:
                    tags.add("ChristmasDay")
                    tags.add("Christmas")
                elif "boxing" in title:
                    tags.add("BoxingDay")
                    tags.add("Christmas")
                elif "new year" in title:
                    tags.add("NewYearsDay")
                    tags.add("NewYear")
                elif "good friday" in title:
                    tags.add("GoodFriday")
                elif "easter" in title:
                    tags.add("EasterMonday")
                elif "early may" in title or "may day" in title:
                    tags.add("MayDay")
                elif "spring" in title:
                    tags.add("SpringBank")
                elif "summer" in title or "august" in title:
                    tags.add("LateSummerBankHolidayNotScotland")
                    tags.add("AugustBankHolidayScotland")
                elif "st andrew" in title:
                    tags.add("StAndrewsDay")
                tags.add("HolidayMondays")
    except Exception as exc:
        log(f"Warning: Could not fetch GOV.UK bank holidays ({exc}); continuing without bank holiday overrides.")
    return tags_by_region_date


def compute_distance_meters(lat1, lng1, lat2, lng2):
    d_lat = math.radians(lat2 - lat1)
    d_lng = math.radians(lng2 - lng1)
    avg_lat = math.radians((lat1 + lat2) * 0.5)
    x = d_lng * math.cos(avg_lat)
    return 6371000.0 * math.hypot(d_lat, x)


def parse_naptan_csv_file(csv_path):
    naptan_stops = {}
    status_priority_by_atco = {}
    with open(csv_path, "r", encoding="utf-8-sig", errors="replace", newline="") as f:
        reader = csv.reader(f)
        header = next(reader, [])
        col_map = {h.strip(): i for i, h in enumerate(header)}
        atco_col = col_map.get("ATCOCode", col_map.get("AtcoCode", -1))
        lat_col = col_map.get("Latitude", -1)
        lng_col = col_map.get("Longitude", -1)
        common_col = col_map.get("CommonName", -1)
        locality_col = col_map.get("LocalityName", -1)
        indicator_col = col_map.get("Indicator", -1)
        bearing_col = col_map.get("Bearing", -1)
        status_col = col_map.get("Status", -1)

        if atco_col < 0 or lat_col < 0 or lng_col < 0:
            return naptan_stops

        required_len = max(atco_col, lat_col, lng_col)
        for row in reader:
            row_len = len(row)
            if row_len <= required_len:
                continue
            atco_raw = row[atco_col].strip()
            lat_text = row[lat_col].strip()
            lng_text = row[lng_col].strip()
            if not atco_raw or not lat_text or not lng_text:
                continue
            try:
                lat = round(float(lat_text), 6)
                lng = round(float(lng_text), 6)
            except Exception:
                continue
            if not (49.0 <= lat <= 61.5 and -8.5 <= lng <= 2.5):
                continue

            atco_key = atco_raw.upper()
            status_val = row[status_col].strip().lower() if (status_col >= 0 and row_len > status_col) else "active"
            priority = 2 if status_val in ("active", "new", "rev", "") else (1 if status_val == "pending" else 0)
            prev_priority = status_priority_by_atco.get(atco_key, -1)
            if priority < prev_priority:
                continue

            common_name = row[common_col].strip() if (common_col >= 0 and row_len > common_col) else ""
            locality_name = row[locality_col].strip() if (locality_col >= 0 and row_len > locality_col) else ""
            indicator = row[indicator_col].strip() if (indicator_col >= 0 and row_len > indicator_col) else ""
            if not indicator and bearing_col >= 0 and row_len > bearing_col:
                bearing_code = row[bearing_col].strip().upper()
                indicator = NAPTAN_BEARING_LABELS.get(bearing_code, "")

            if locality_name and common_name and locality_name.lower() not in common_name.lower():
                display_name = f"{locality_name}, {common_name}"
            else:
                display_name = common_name or locality_name or atco_raw

            naptan_stops[atco_key] = (display_name, indicator[:24], lat, lng)
            status_priority_by_atco[atco_key] = priority
    return naptan_stops


def is_valid_gtfs_zip(file_path):
    if not file_path.exists() or file_path.stat().st_size < 100000:
        return False
    if not zipfile.is_zipfile(file_path):
        return False
    try:
        with zipfile.ZipFile(file_path, "r") as archive:
            names = set(archive.namelist())
            return "stops.txt" in names and "routes.txt" in names
    except Exception:
        return False


def is_valid_naptan_csv(file_path):
    if not file_path.exists() or file_path.stat().st_size < 100000:
        return False
    try:
        with open(file_path, "r", encoding="utf-8-sig", errors="replace") as handle:
            header_line = handle.readline()
            return "atcocode" in header_line.lower()
    except Exception:
        return False


def download_http_file_resilient(
    url,
    dest_path,
    label,
    validator_fn,
    max_attempts=6,
    max_time_secs=600,
    speed_limit_bps=4096,
    speed_time_secs=45,
):
    curl_bin = shutil.which("curl")
    started_at = time.monotonic()
    use_resume = False
    force_http11 = False

    for attempt in range(1, max_attempts + 1):
        if not use_resume:
            dest_path.unlink(missing_ok=True)

        before_bytes = dest_path.stat().st_size if dest_path.exists() else 0
        can_resume = use_resume and before_bytes > 0

        if curl_bin:
            cmd = [
                curl_bin,
                "--location",
                "--silent",
                "--show-error",
                "--fail",
                "--user-agent", "UKBus-PWA-Builder/4.7",
                "--keepalive-time", "20",
                "--connect-timeout", "30",
                "--speed-limit", str(speed_limit_bps),
                "--speed-time", str(speed_time_secs),
                "--max-time", str(max_time_secs),
                "-o", str(dest_path),
            ]
            if force_http11:
                cmd.append("--http1.1")
            if can_resume:
                cmd.extend(["-C", "-"])
            cmd.append(url)

            action_desc = (
                f"resuming from {before_bytes / (1024 * 1024):.1f} MB"
                if can_resume
                else "downloading"
            )
            proto_note = ", HTTP/1.1" if force_http11 else ""
            log(
                f"{label}: {action_desc} from {url} "
                f"(attempt {attempt}/{max_attempts}{proto_note}) ..."
            )

            try:
                proc = subprocess.run(
                    cmd,
                    text=True,
                    capture_output=True,
                    timeout=max_time_secs + 30,
                )
                after_bytes = dest_path.stat().st_size if dest_path.exists() else 0
                if proc.returncode == 0 and validator_fn(dest_path):
                    elapsed = max(0.1, time.monotonic() - started_at)
                    size_mb = after_bytes / (1024 * 1024)
                    log(
                        f"{label}: downloaded {size_mb:.1f} MB in {elapsed:.1f}s "
                        f"({size_mb / elapsed:.2f} MB/s)"
                    )
                    return True

                err_lines = [ln.strip() for ln in (proc.stderr or "").splitlines() if ln.strip()]
                short_err = err_lines[-1] if err_lines else f"curl exit code {proc.returncode}"
                if proc.returncode == 0:
                    short_err = "downloaded file failed integrity check"
                    use_resume = False
                elif proc.returncode in (33, 36):
                    use_resume = False
                else:
                    if proc.returncode in (16, 92) or "http/2" in short_err.lower() or "stream" in short_err.lower():
                        force_http11 = True
                    use_resume = after_bytes > 0

                log(
                    f"Warning: {label} attempt {attempt}/{max_attempts} failed "
                    f"({after_bytes / (1024 * 1024):.1f} MB received): {short_err}"
                )
            except subprocess.TimeoutExpired:
                after_bytes = dest_path.stat().st_size if dest_path.exists() else 0
                use_resume = after_bytes > 0
                log(
                    f"Warning: {label} attempt {attempt}/{max_attempts} timed out "
                    f"({after_bytes / (1024 * 1024):.1f} MB received)"
                )
            except Exception as exc:
                use_resume = False
                log(f"Warning: {label} attempt {attempt}/{max_attempts} error: {exc}")
        else:
            log(f"{label}: downloading from {url} via urllib (attempt {attempt}/{max_attempts}) ...")
            try:
                req = urllib.request.Request(url, headers={"User-Agent": "UKBus-PWA-Builder/4.7"})
                with urllib.request.urlopen(req, timeout=180) as resp, open(dest_path, "wb") as out_f:
                    while True:
                        chunk = resp.read(1024 * 1024)
                        if not chunk:
                            break
                        out_f.write(chunk)
                if validator_fn(dest_path):
                    elapsed = max(0.1, time.monotonic() - started_at)
                    size_mb = dest_path.stat().st_size / (1024 * 1024)
                    log(
                        f"{label}: downloaded {size_mb:.1f} MB in {elapsed:.1f}s "
                        f"({size_mb / elapsed:.2f} MB/s)"
                    )
                    return True
                log(f"Warning: {label} attempt {attempt}/{max_attempts} failed integrity check")
            except Exception as exc:
                log(f"Warning: {label} attempt {attempt}/{max_attempts} failed: {exc}")

        if attempt < max_attempts:
            time.sleep(min(20, 4 * attempt))

    dest_path.unlink(missing_ok=True)
    return False


def download_bods_gtfs(zip_path):
    ok = download_http_file_resilient(
        GTFS_URL,
        zip_path,
        f"BODS GTFS ({FEED_SCOPE})",
        is_valid_gtfs_zip,
        max_attempts=6,
        max_time_secs=600,
        speed_limit_bps=4096,
        speed_time_secs=45,
    )
    if not ok:
        raise RuntimeError(f"Failed to download valid BODS GTFS archive after retries: {GTFS_URL}")


def download_naptan_stops():
    naptan_stops = {}
    csv_path = Path("naptan_stops.csv")

    try:
        downloaded = download_http_file_resilient(
            NAPTAN_CSV_URL,
            csv_path,
            "DfT NaPTAN CSV",
            is_valid_naptan_csv,
            max_attempts=4,
            max_time_secs=300,
            speed_limit_bps=4096,
            speed_time_secs=45,
        )
        if not downloaded:
            log("Warning: NaPTAN unavailable; falling back to BODS/TNDS inline coordinates.")
            return naptan_stops

        t_parse = time.monotonic()
        naptan_stops = parse_naptan_csv_file(csv_path)
        log(
            f"Indexed {len(naptan_stops):,} authoritative NaPTAN stops with WGS84 coordinates "
            f"({time.monotonic() - t_parse:.1f}s)"
        )
    except Exception as exc:
        log(f"Warning: NaPTAN parsing failed ({exc}); falling back to BODS/TNDS inline coordinates.")
    finally:
        csv_path.unlink(missing_ok=True)
    return naptan_stops


def fill_missing_times(seq_times):
    """
    Linearly interpolate missing stop times (DEP_NONE) inside a single trip so
    every stop has an accurate minute value.
    """
    n = len(seq_times)
    if n == 0:
        return seq_times
    known = [(i, t) for i, t in enumerate(seq_times) if t != DEP_NONE]
    if not known:
        return [DEP_NONE] * n
    if len(known) == n:
        return seq_times

    out = list(seq_times)
    first_i, first_t = known[0]
    for i in range(first_i):
        out[i] = max(0, first_t - (first_i - i))

    for k in range(len(known) - 1):
        i1, t1 = known[k]
        i2, t2 = known[k + 1]
        gap = i2 - i1
        if gap > 1:
            dt = max(0, t2 - t1)
            for j in range(1, gap):
                out[i1 + j] = t1 + int(round(dt * j / gap))

    last_i, last_t = known[-1]
    for i in range(last_i + 1, n):
        out[i] = min(DEP_NONE - 1, last_t + (i - last_i))
    return out


def align_subpattern_to_main(sub_seq, main_seq):
    """
    Check whether sub_seq is an ordered subsequence of main_seq (i.e. a short
    working or mid-route start on the exact same corridor). Prefers an exact
    contiguous slice match first (critical for lollipop/circular routes where a
    return leg shares stops with the outbound leg), then falls back to greedy
    ordered subsequence matching. Returns mapping of sub_idx -> main_idx or None.
    """
    s_len = len(sub_seq)
    m_len = len(main_seq)
    if s_len == 0 or s_len > m_len:
        return None

    # 1. Exact contiguous slice match first (prevents e.g. (B, A) on (A, B, C, D, B, A) matching [1, 5] instead of [4, 5])
    first_sid = sub_seq[0]
    for start in range(m_len - s_len + 1):
        if main_seq[start] == first_sid and main_seq[start : start + s_len] == sub_seq:
            return list(range(start, start + s_len))

    # 2. Ordered subsequence match (handles express / limited-stop trips)
    mapping = []
    pos = 0
    for sid in sub_seq:
        found = -1
        for j in range(pos, m_len):
            if main_seq[j] == sid:
                found = j
                break
        if found < 0:
            return None
        mapping.append(found)
        pos = found + 1
    return mapping


def count_mask_days(mask):
    c = 0
    m = mask & 0x7F
    while m:
        c += m & 1
        m >>= 1
    return c


def build_direction_dict(dir_id, main_seq, main_headsign, trips_records, stops_list, is_variant=False, variant_stop=""):
    """
    Assemble a compact direction object with exact per-stop 7-day departure
    lists `t: [[depMins, dowMask], [depMins, dowMask, shortDestIdx], ...]`.
    """
    if len(main_seq) < 2:
        return None

    short_dests = []
    short_dest_to_idx = {}
    stop_departures = [defaultdict(int) for _ in range(len(main_seq))]
    offset_samples = [[] for _ in range(len(main_seq))]
    weekly_runs = 0

    main_end_stop_idx = main_seq[-1]
    main_end_name = stops_list[main_end_stop_idx][1]

    for mapped_indices, times_list, mask, trip_end_sidx in trips_records:
        if mask:
            weekly_runs += count_mask_days(mask)

        short_idx = None
        if trip_end_sidx != main_end_stop_idx:
            dest_name = stops_list[trip_end_sidx][1]
            if dest_name and dest_name.lower() != main_end_name.lower():
                if dest_name not in short_dest_to_idx:
                    short_dest_to_idx[dest_name] = len(short_dests)
                    short_dests.append(dest_name)
                short_idx = short_dest_to_idx[dest_name]

        t0 = None
        if mapped_indices and mapped_indices[0] == 0 and times_list[0] != DEP_NONE:
            t0 = times_list[0]

        for pos_in_trip, m_idx in enumerate(mapped_indices):
            dep_m = times_list[pos_in_trip]
            if dep_m == DEP_NONE:
                continue
            if t0 is not None and len(offset_samples[m_idx]) < 24:
                off = dep_m - t0
                if 0 <= off <= 240:
                    offset_samples[m_idx].append(off)
            # Only record boarding departures (skip final alighting stop of trip)
            if pos_in_trip < len(mapped_indices) - 1 and mask:
                key = (dep_m, short_idx)
                stop_departures[m_idx][key] |= mask

    # Compute median offsetMins for each stop
    prev_off = 0
    stops_out = []
    for i, s_idx in enumerate(main_seq):
        sid, sname, sind, slat, slng = stops_list[s_idx]
        if offset_samples[i]:
            s_arr = sorted(offset_samples[i])
            off = s_arr[len(s_arr) // 2]
            if off < prev_off:
                off = prev_off
        else:
            off = 0 if i == 0 else prev_off + 2
        prev_off = off

        # Pack sorted departures for this stop
        t_entries = []
        for (dep_m, s_dest_i), d_mask in sorted(
            stop_departures[i].items(),
            key=lambda x: (x[0][0], -1 if x[0][1] is None else x[0][1]),
        ):
            if s_dest_i is None:
                t_entries.append([dep_m, d_mask])
            else:
                t_entries.append([dep_m, d_mask, s_dest_i])

        stops_out.append({
            "id": sid,
            "name": sname,
            "indicator": sind,
            "lat": slat,
            "lng": slng,
            "offsetMins": min(off, 240),
            "t": t_entries,
        })

    headsign = (main_headsign or "").strip() or stops_out[-1]["name"]
    via_mid = stops_out[len(stops_out) // 2]["name"] if len(stops_out) > 2 else ""

    d_obj = {
        "dirId": dir_id,
        "isVariant": bool(is_variant),
        "headsign": headsign,
        "via": via_mid,
        "stops": stops_out,
        "weeklyRuns": weekly_runs,
    }
    if variant_stop:
        d_obj["variantStop"] = variant_stop
    if short_dests:
        d_obj["shortDests"] = short_dests
    return d_obj


def cluster_direction_patterns(dir_id, pattern_map, stops_list):
    """
    Given pattern_map: {stop_idx_tuple: {"headsign": str, "trips": [(times_list, mask), ...], "runs": int}},
    select the primary corridor pattern, absorb exact subsequences (mid-route starts &
    short workings) into it, and preserve up to 5 genuine detour variants.
    """
    if not pattern_map:
        return None, []

    def main_score(item):
        seq, info = item
        runs = info["runs"]
        length = len(seq)
        return (runs * math.sqrt(max(1, length)), length, runs)

    sorted_pats = sorted(pattern_map.items(), key=main_score, reverse=True)
    main_seq, main_info = sorted_pats[0]
    main_set = set(main_seq)

    # Check if a slightly longer superset pattern covers main_seq with decent runs
    for seq, info in sorted_pats[1:12]:
        if len(seq) > len(main_seq) and info["runs"] >= max(3, int(main_info["runs"] * 0.15)):
            if align_subpattern_to_main(main_seq, seq) is not None:
                main_seq, main_info = seq, info
                main_set = set(main_seq)
                break

    # Precompute ordered stop positions in main_seq (circular-safe: keeps all occurrences)
    main_positions = defaultdict(list)
    for idx, s in enumerate(main_seq):
        main_positions[s].append(idx)

    main_trips = []
    remaining = []

    for seq, info in sorted_pats:
        if seq == main_seq:
            full_map = list(range(len(seq)))
            for times_list, mask in info["trips"]:
                main_trips.append((full_map, times_list, mask, seq[-1]))
            continue

        # Exact ordered subsequence -> absorb as short-working / mid-route start
        sub_map = align_subpattern_to_main(seq, main_seq)
        if sub_map is not None:
            for times_list, mask in info["trips"]:
                main_trips.append((sub_map, times_list, mask, seq[-1]))
            continue

        # Near-identical corridor (at most 1 minor off-main stop, e.g. bay/stand diff, and >=90% overlap):
        # fold shared stops into main; any detour serving >=2 distinct off-main stops stays a variant.
        overlap = sum(1 for s in seq if s in main_set)
        distinct_off_main = sum(1 for s in seq if s not in main_set)
        if len(seq) >= 2 and distinct_off_main <= 1 and (overlap / len(seq)) >= 0.90:
            matched_pos = []
            matched_sub_indices = []
            last_p = -1
            for s_i, s in enumerate(seq):
                pos_list = main_positions.get(s)
                if not pos_list:
                    continue
                chosen_p = None
                for p in pos_list:
                    if p > last_p:
                        chosen_p = p
                        break
                if chosen_p is not None:
                    matched_pos.append(chosen_p)
                    matched_sub_indices.append(s_i)
                    last_p = chosen_p
            if len(matched_pos) >= 2:
                for times_list, mask in info["trips"]:
                    sub_times = [times_list[k] for k in matched_sub_indices]
                    main_trips.append((matched_pos, sub_times, mask, seq[-1]))
                continue

        remaining.append((seq, info))

    main_dir = build_direction_dict(
        dir_id, main_seq, main_info["headsign"], main_trips, stops_list, is_variant=False
    )
    if not main_dir:
        return None, []

    # Group remaining genuine detour patterns into up to 5 special variants
    variants_out = []
    remaining.sort(key=lambda x: (x[1]["runs"], len(x[0])), reverse=True)
    used_var_seqs = []

    for seq, info in remaining:
        if len(variants_out) >= 5:
            break
        if any(align_subpattern_to_main(seq, prev_seq) is not None for prev_seq in used_var_seqs):
            continue

        distinct_stops = [stops_list[s][1] for s in seq if s not in main_set]
        variant_stop = distinct_stops[len(distinct_stops) // 2] if distinct_stops else ""

        var_trips = []
        full_map = list(range(len(seq)))
        for times_list, mask in info["trips"]:
            var_trips.append((full_map, times_list, mask, seq[-1]))

        for o_seq, o_info in remaining:
            if o_seq == seq:
                continue
            sm = align_subpattern_to_main(o_seq, seq)
            if sm is not None:
                for times_list, mask in o_info["trips"]:
                    var_trips.append((sm, times_list, mask, o_seq[-1]))

        v_dir = build_direction_dict(
            dir_id,
            seq,
            info["headsign"],
            var_trips,
            stops_list,
            is_variant=True,
            variant_stop=variant_stop,
        )
        if v_dir:
            variants_out.append(v_dir)
            used_var_seqs.append(seq)

    return main_dir, variants_out


def extract_p2p_schedule_stats(d_obj):
    """
    Summarise a main direction's 7-day timetable into lightweight metadata for P2P
    pre-filtering: (dow_mask, first_origin_min, last_origin_min, typical_headway_min).
    """
    dm = 0
    best_t = []
    best_off = 0
    for st in d_obj.get("stops", []):
        t_arr = st.get("t") or []
        if len(t_arr) > len(best_t):
            best_t = t_arr
            best_off = st.get("offsetMins", 0)
        for ent in t_arr:
            dm |= ent[1]

    if not best_t or dm == 0:
        return dm, -1, -1, 30

    # Pick the single active weekday bit with the most departures to compute true headway
    best_bit = 0
    best_cnt = -1
    for wd in range(7):
        bit = 1 << wd
        if (dm & bit) == 0:
            continue
        cnt = sum(1 for ent in best_t if (ent[1] & bit) != 0)
        if cnt > best_cnt:
            best_cnt = cnt
            best_bit = bit

    all_norm = sorted({max(0, ent[0] - best_off) for ent in best_t if ent[1]})
    first_m = all_norm[0] if all_norm else -1
    last_m = all_norm[-1] if all_norm else -1

    day_deps = sorted({max(0, ent[0] - best_off) for ent in best_t if (ent[1] & best_bit) != 0})
    gaps = [
        day_deps[i + 1] - day_deps[i]
        for i in range(len(day_deps) - 1)
        if 2 <= (day_deps[i + 1] - day_deps[i]) <= 120
    ]
    if gaps:
        gaps.sort()
        hw = gaps[len(gaps) // 2]
    elif len(day_deps) >= 2:
        hw = max(5, min(90, int(round((day_deps[-1] - day_deps[0]) / max(1, len(day_deps) - 1)))))
    else:
        hw = 60

    return dm, first_m, last_m, max(4, min(90, int(hw)))


def write_p2p_tiles(p2p_collector, stops_list, today_str):
    """
    Partition collected main & active-variant route directions into UK-wide geographic spatial tiles
    (_site/data/p2p/{tx}_{ty}.json) + grid_meta.json for fast client-side P2P routing.
    """
    t0 = time.monotonic()
    shutil.rmtree(P2P_DIR, ignore_errors=True)
    P2P_DIR.mkdir(parents=True, exist_ok=True)

    if isinstance(p2p_collector, dict):
        p2p_collector = [rec for recs in p2p_collector.values() for rec in recs]

    tile_routes = defaultdict(list)
    for rec in p2p_collector:
        pts = rec[12]
        touched = set()
        for i in range(0, len(pts), 2):
            _, _, _, lat, lng = stops_list[pts[i]]
            tx = int(math.floor(lat / P2P_LAT_STEP))
            ty = int(math.floor(lng / P2P_LNG_STEP))
            touched.add((tx, ty))
        for tk in touched:
            tile_routes[tk].append(rec)

    tile_keys = []
    total_bytes = 0
    for tx, ty in sorted(tile_routes.keys()):
        tkey = f"{tx}_{ty}"
        tile_keys.append(tkey)

        local_stops = []
        g2l_stop = {}
        local_ops = []
        op2i = {}
        routes_out = []

        for (
            clean_id,
            dir_idx,
            number,
            headsign,
            operator,
            bg,
            fg,
            fare_scheme,
            dm,
            first_m,
            last_m,
            hw,
            pts,
        ) in tile_routes[(tx, ty)]:
            op_idx = op2i.get(operator)
            if op_idx is None:
                op_idx = len(local_ops)
                local_ops.append(operator)
                op2i[operator] = op_idx

            local_pts = []
            for i in range(0, len(pts), 2):
                g_sidx = pts[i]
                off = pts[i + 1]
                l_sidx = g2l_stop.get(g_sidx)
                if l_sidx is None:
                    sid, sname, sind, slat, slng = stops_list[g_sidx]
                    l_sidx = len(local_stops)
                    local_stops.append([sid, sname, sind, slat, slng])
                    g2l_stop[g_sidx] = l_sidx
                local_pts.append(l_sidx)
                local_pts.append(off)

            routes_out.append([
                clean_id,
                dir_idx,
                number,
                headsign,
                op_idx,
                bg,
                fg,
                fare_scheme,
                dm,
                first_m,
                last_m,
                hw,
                local_pts,
            ])

        tile_obj = {
            "v": 1,
            "t": tkey,
            "ops": local_ops,
            "s": local_stops,
            "r": routes_out,
        }
        tile_path = P2P_DIR / f"{tkey}.json"
        with open(tile_path, "w", encoding="utf-8") as f:
            json.dump(tile_obj, f, ensure_ascii=False, separators=(",", ":"))
        total_bytes += tile_path.stat().st_size

    grid_meta = {
        "v": 1,
        "generatedDate": today_str,
        "latStep": P2P_LAT_STEP,
        "lngStep": P2P_LNG_STEP,
        "tileCount": len(tile_keys),
        "routeDirsCount": len(p2p_collector),
        "tiles": tile_keys,
    }
    with open(P2P_DIR / "grid_meta.json", "w", encoding="utf-8") as f:
        json.dump(grid_meta, f, ensure_ascii=False, separators=(",", ":"))

    log(
        f"Wrote {len(tile_keys):,} P2P spatial tiles ({len(p2p_collector):,} main route directions, "
        f"{total_bytes / (1024 * 1024):.1f} MB raw) in {time.monotonic() - t0:.1f}s"
    )
    return len(tile_keys), len(p2p_collector)


def write_route_artifacts(
    source_prefix,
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
    stop_id_to_idx=None,
    p2p_collector=None,
    written_routes_by_line=None,
    regular_dow_mask=0,
    operator_nocs=None,
):
    """
    Write individual route JSON and register in route_summaries, prefix_index_records,
    bods_line_stops for deduplication, p2p_collector for spatial tile export,
    and written_routes_by_line for joint-operator TNDS merging.
    """
    all_dirs = main_dirs + var_dirs
    if not all_dirs:
        return False

    all_coords = []
    route_stop_ids = set()
    route_dow_mask = 0
    min_lat, max_lat = 90.0, -90.0
    min_lng, max_lng = 180.0, -180.0
    norm_ln = normalize_line_key(number)

    for d_obj in all_dirs:
        d_obj.pop("weeklyRuns", None)
        for st in d_obj["stops"]:
            lat = st["lat"]
            lng = st["lng"]
            all_coords.append((lat, lng))
            route_stop_ids.add(st["id"])
            for ent in st.get("t") or ():
                route_dow_mask |= ent[1]
            if lat < min_lat:
                min_lat = lat
            if lat > max_lat:
                max_lat = lat
            if lng < min_lng:
                min_lng = lng
            if lng > max_lng:
                max_lng = lng
            if bods_line_stops is not None and norm_ln:
                bods_line_stops[norm_ln].add(st["id"])

    if not all_coords:
        return False

    # Classify region by checking EVERY stop on the route (prefer Bolton if touched)
    region, subregion = "other_uk", ""
    for lat, lng in all_coords:
        r_c, sub_c = classify_region(lat, lng)
        if sub_c == "bolton":
            region, subregion = r_c, sub_c
            break
        if region == "other_uk" and r_c != "other_uk":
            region, subregion = r_c, sub_c

    fare_scheme = classify_fare_scheme(region, operator, all_coords)
    bg, fg = operator_color(operator)
    base_id = f"{source_prefix}-{safe_filename(raw_id)}"
    clean_id = base_id
    suffix = 2
    while clean_id in used_clean_ids:
        clean_id = f"{base_id}_{suffix}"
        suffix += 1
    used_clean_ids.add(clean_id)

    _disambiguate_circular_headsigns(main_dirs)

    route_obj = {
        "id": clean_id,
        "number": number,
        "region": region,
        "subregion": subregion,
        "operator": operator,
        "fareScheme": fare_scheme,
        "color": bg,
        "textColor": fg,
        "source": source_prefix,
        "generatedDate": today_str,
        "directions": all_dirs,
    }

    with open(ROUTES_DIR / f"{clean_id}.json", "w", encoding="utf-8") as f:
        json.dump(route_obj, f, ensure_ascii=False, separators=(",", ":"))

    # Collect compact main directions + active special variants for UK-wide P2P spatial tiles
    if p2p_collector is not None and stop_id_to_idx is not None:
        route_p2p = []
        for dir_idx, d_obj in enumerate(all_dirs):
            dm, first_m, last_m, hw = extract_p2p_schedule_stats(d_obj)
            if d_obj.get("isVariant") and dm == 0:
                continue
            pts = []
            for st in d_obj.get("stops", []):
                s_idx = stop_id_to_idx.get(st["id"])
                if s_idx is not None:
                    pts.append(s_idx)
                    pts.append(int(st.get("offsetMins", 0)))
            if len(pts) >= 4:
                route_p2p.append((
                    clean_id,
                    dir_idx,
                    number,
                    d_obj.get("headsign", ""),
                    operator,
                    bg,
                    fg,
                    fare_scheme,
                    dm,
                    first_m,
                    last_m,
                    hw,
                    tuple(pts),
                ))
        if isinstance(p2p_collector, dict):
            p2p_collector[clean_id] = route_p2p
        else:
            p2p_collector.extend(route_p2p)

    out_head = main_dirs[0]["headsign"] if len(main_dirs) > 0 else all_dirs[0]["headsign"]
    in_head = main_dirs[1]["headsign"] if len(main_dirs) > 1 else ""

    out_dir_id = main_dirs[0].get("dirId") if len(main_dirs) > 0 else None
    in_dir_id = main_dirs[1].get("dirId") if len(main_dirs) > 1 else None
    out_v = sum(1 for v in var_dirs if v.get("dirId") == out_dir_id) if out_dir_id is not None else 0
    in_v = sum(1 for v in var_dirs if v.get("dirId") == in_dir_id) if in_dir_id is not None else 0

    summary_idx = len(route_summaries)
    route_summaries.append({
        "id": clean_id,
        "number": number,
        "region": region,
        "subregion": subregion,
        "operator": operator,
        "color": bg,
        "textColor": fg,
        "out": out_head,
        "in": in_head,
        "bbox": [round(min_lat, 4), round(min_lng, 4), round(max_lat, 4), round(max_lng, 4)],
        "variants": len(var_dirs),
        "outV": out_v,
        "inV": in_v,
    })

    prefix_index_records.append({
        "number": number,
        "region": region,
        "subregion": subregion,
    })

    if written_routes_by_line is not None and norm_ln:
        op_keys = {normalize_operator_key(p) for p in str(operator or "").split(" / ") if p.strip()}
        op_keys.discard("")
        noc_set = {str(c).strip().upper() for c in (operator_nocs or ()) if str(c).strip()}
        reg_dm = (int(regular_dow_mask or 0) | route_dow_mask) & 0x7F
        written_routes_by_line[norm_ln].append({
            "clean_id": clean_id,
            "source": source_prefix,
            "summary_idx": summary_idx,
            "number": number,
            "operator": operator,
            "op_keys": op_keys,
            "nocs": noc_set,
            "stops": route_stop_ids,
            "dow_mask": route_dow_mask & 0x7F,
            "regular_dow_mask": reg_dm,
            "bg": bg,
            "fg": fg,
            "fare_scheme": fare_scheme,
        })

    return True


def _disambiguate_circular_headsigns(main_dirs):
    """
    When a two-way circular route (e.g. clockwise + anticlockwise) has identical
    terminus headsigns for dir0 and dir1, append '(via <stop>)' using the first
    distinguishing interior stop so both directions remain distinct in search & header UI.
    """
    if len(main_dirs) < 2:
        return
    h0 = (main_dirs[0].get("headsign") or "").strip()
    h1 = (main_dirs[1].get("headsign") or "").strip()
    if not h0 or not h1 or h0.lower() != h1.lower():
        return
    h_low = h0.lower()

    v0 = (main_dirs[0].get("via") or "").strip()
    v1 = (main_dirs[1].get("via") or "").strip()
    if not (v0 and v1 and v0.lower() != v1.lower() and v0.lower() != h_low and v1.lower() != h_low):
        v0 = v1 = ""
        s0 = main_dirs[0].get("stops") or []
        s1 = main_dirs[1].get("stops") or []
        min_len = min(len(s0), len(s1))
        if min_len >= 3:
            # Prefer early/quarter/third/mid interior positions first, then any interior stop
            cand_indices = []
            for idx in (min_len // 4, min_len // 3, min_len // 2):
                if 1 <= idx <= min_len - 2 and idx not in cand_indices:
                    cand_indices.append(idx)
            for idx in range(1, min_len - 1):
                if idx not in cand_indices:
                    cand_indices.append(idx)
            for idx in cand_indices:
                n0 = (s0[idx].get("name") or "").strip()
                n1 = (s1[idx].get("name") or "").strip()
                if n0 and n1 and n0.lower() != n1.lower() and n0.lower() != h_low and n1.lower() != h_low:
                    v0, v1 = n0, n1
                    break

    if v0 and v1 and v0.lower() != v1.lower():
        if f"via {v0}".lower() not in h0.lower():
            main_dirs[0]["headsign"] = f"{h0} (via {v0})"
        if f"via {v1}".lower() not in h1.lower():
            main_dirs[1]["headsign"] = f"{h1} (via {v1})"


_OP_GENERIC_WORDS = frozenset({
    "the", "and", "of", "co", "company", "uk", "group", "services", "service",
    "bus", "buses", "coach", "coaches", "transport", "travel", "lines", "line",
    "limited", "ltd", "plc", "trading", "as",
})
_OP_REGION_ONLY_WORDS = frozenset({
    "north", "south", "east", "west", "central", "greater", "london",
    "manchester", "midlands", "yorkshire", "scotland", "wales", "england",
    "kent", "surrey", "sussex", "devon", "cornwall", "essex", "norfolk",
    "suffolk", "lancashire", "cheshire", "merseyside", "cumbria", "dorset",
    "hampshire", "somerset", "wiltshire", "berkshire", "oxfordshire", "city",
    "county", "valley", "coast", "bay", "link", "network", "local", "metro",
})


def normalize_operator_key(op_name):
    """Canonical lowercase key for comparing UK bus operator names across BODS & TNDS."""
    s = re.sub(r"[^a-z0-9]+", " ", (op_name or "").lower()).strip()
    for suffix in (" limited", " ltd", " plc", " bus", " buses", " transport", " travel"):
        if s.endswith(suffix) and len(s) > len(suffix) + 2:
            s = s[: -len(suffix)].strip()
    return s


_OP_PARENT_BRANDS = frozenset({
    "stagecoach", "arriva", "first", "transdev", "trentbarton", "diamond",
    "metroline", "metrobus", "lothian", "mcgills", "centrebus", "delaine",
    "vectare", "chaserider", "redrose", "redeagle", "carousel", "konectbus",
    "bluestar", "morebus", "lynx", "uno", "ensignbus", "pulhams", "kinchbus",
    "eastyorkshire", "coastliner", "harrogate", "keighley", "rosso", "burnley",
    "blackburn", "warrington", "preston", "reading", "oxford", "brighton",
    "cardiff", "newport", "nationalexpress", "goahead",
})


def _extract_parent_brand(key, toks):
    compact = key.replace(" ", "")
    for b in _OP_PARENT_BRANDS:
        if b in toks or compact.startswith(b):
            return b
    return ""


def operators_same_company(key_a, key_b):
    """
    Return True when two normalized operator keys clearly refer to the same UK
    bus operator across BODS vs TNDS (e.g. 'stagecoach' vs 'stagecoach south east',
    'first west yorkshire' vs 'first leeds', 'trentbarton' vs 'trent barton'),
    while keeping genuinely distinct joint operators separate (e.g. 'go north west'
    vs 'diamond north west' vs 'vision').
    """
    if not key_a or not key_b:
        return False
    if key_a == key_b:
        return True
    compact_a = key_a.replace(" ", "")
    compact_b = key_b.replace(" ", "")
    if compact_a == compact_b:
        return True
    toks_a = {w for w in key_a.split() if len(w) >= 2 and w not in _OP_GENERIC_WORDS}
    toks_b = {w for w in key_b.split() if len(w) >= 2 and w not in _OP_GENERIC_WORDS}
    if not toks_a or not toks_b:
        return False
    if toks_a == toks_b:
        return True
    # Space-stripped containment on distinctive single-brand names (e.g. 'trentbarton' vs 'trent barton')
    shorter_c, longer_c = (compact_a, compact_b) if len(compact_a) <= len(compact_b) else (compact_b, compact_a)
    if len(shorter_c) >= 6 and shorter_c in longer_c and shorter_c not in _OP_REGION_ONLY_WORDS:
        return True
    # Same major UK bus parent group operating the same line & corridor (e.g. First West Yorkshire == First Leeds)
    brand_a = _extract_parent_brand(key_a, toks_a)
    brand_b = _extract_parent_brand(key_b, toks_b)
    if brand_a and brand_a == brand_b:
        return True
    shorter, longer = (toks_a, toks_b) if len(toks_a) <= len(toks_b) else (toks_b, toks_a)
    if shorter.issubset(longer):
        # Require at least one distinctive brand token (len >= 4, not a pure geographic word)
        if any(len(w) >= 4 and w not in _OP_REGION_ONLY_WORDS for w in shorter):
            return True
    return False


def operator_keys_overlap(keys_a, keys_b):
    """Return True if any operator key in keys_a refers to the same company as any key in keys_b."""
    if not keys_a or not keys_b:
        return False
    if not keys_a.isdisjoint(keys_b):
        return True
    for ka in keys_a:
        for kb in keys_b:
            if operators_same_company(ka, kb):
                return True
    return False


def combine_operator_names(operators_with_weight):
    """
    Join distinct joint-operator names ordered by descending trip weight,
    e.g. 'Go North West / Vision Bus', deduplicating same-company aliases
    while preserving existing primary-operator precedence.
    """
    entries = []  # [[norm_key, display_name, weight], ...]
    for raw_name, weight in operators_with_weight:
        parts = [p.strip() for p in str(raw_name or "").split(" / ") if p.strip()]
        for p_idx, part in enumerate(parts):
            if part.lower() == "uk bus":
                continue
            part_weight = weight if p_idx == 0 else max(1, weight // (2 ** p_idx))
            k = normalize_operator_key(part) or part.lower()
            matched = None
            for ent in entries:
                if operators_same_company(k, ent[0]):
                    matched = ent
                    break
            if matched is None:
                entries.append([k, part, part_weight])
            else:
                matched[2] += part_weight
                if len(part) > len(matched[1]):
                    matched[1] = part
                    matched[0] = k
    if not entries:
        return "UK Bus"
    entries.sort(key=lambda x: (-x[2], x[1]))
    return " / ".join(x[1] for x in entries[:4])


def _pattern_direction_alignment(seq_b, seq_a, stops_list):
    """
    Return +1 if seq_b runs in the same direction as seq_a, -1 if opposite, 0 if ambiguous.
    Circular-safe: trims closing duplicate stop before computing stop-order correlation.
    """
    if not seq_a or not seq_b:
        return 0
    core_a = seq_a[:-1] if (len(seq_a) > 2 and seq_a[0] == seq_a[-1]) else seq_a
    core_b = seq_b[:-1] if (len(seq_b) > 2 and seq_b[0] == seq_b[-1]) else seq_b
    pos_a = {}
    for i, s in enumerate(core_a):
        if s not in pos_a:
            pos_a[s] = i

    shared = [pos_a[s] for s in core_b if s in pos_a]
    if len(shared) >= 2:
        inc = sum(1 for i in range(len(shared) - 1) if shared[i + 1] > shared[i])
        dec = sum(1 for i in range(len(shared) - 1) if shared[i + 1] < shared[i])
        if inc > dec:
            return 1
        if dec > inc:
            return -1

    a_s, a_e = stops_list[seq_a[0]], stops_list[seq_a[-1]]
    if seq_a[0] == seq_a[-1] or math.hypot(a_s[3] - a_e[3], a_s[4] - a_e[4]) < 0.0025:
        return 0
    b_s, b_e = stops_list[seq_b[0]], stops_list[seq_b[-1]]
    same_d = math.hypot(b_s[3] - a_s[3], b_s[4] - a_s[4]) + math.hypot(b_e[3] - a_e[3], b_e[4] - a_e[4])
    rev_d = math.hypot(b_s[3] - a_e[3], b_s[4] - a_e[4]) + math.hypot(b_e[3] - a_s[3], b_e[4] - a_s[4])
    if same_d + 0.002 < rev_d:
        return 1
    if rev_d + 0.002 < same_d:
        return -1
    return 0


def _merge_pattern_maps(dst_pmap, src_pmap):
    for seq_tuple, pdata in src_pmap.items():
        if seq_tuple not in dst_pmap:
            dst_pmap[seq_tuple] = {
                "headsign": pdata.get("headsign", ""),
                "trips": list(pdata.get("trips", ())),
                "runs": pdata.get("runs", 0),
            }
        else:
            if not dst_pmap[seq_tuple]["headsign"] and pdata.get("headsign"):
                dst_pmap[seq_tuple]["headsign"] = pdata["headsign"]
            dst_pmap[seq_tuple]["trips"].extend(pdata.get("trips", ()))
            dst_pmap[seq_tuple]["runs"] += pdata.get("runs", 0)


def _top_seq_in_pmap(pmap):
    if not pmap:
        return None
    return max(pmap.items(), key=lambda x: (x[1]["runs"], len(x[0])))[0]


def align_and_merge_dirs_maps(base_dirs, add_dirs, stops_list):
    """
    Merge add_dirs into base_dirs, aligning direction IDs by stop-order correlation
    so joint operators with inverted GTFS direction_id merge into the correct direction.
    """
    if len(base_dirs) == 1:
        only_k = next(iter(base_dirs))
        d0, d1 = split_undirected_patterns(base_dirs[only_k], stops_list)
        if d0 and d1:
            base_dirs = {0: d0, 1: d1}
    if len(add_dirs) == 1:
        only_k = next(iter(add_dirs))
        d0, d1 = split_undirected_patterns(add_dirs[only_k], stops_list)
        if d0 and d1:
            add_dirs = {0: d0, 1: d1}

    rep_a0 = _top_seq_in_pmap(base_dirs.get(0))
    rep_a1 = _top_seq_in_pmap(base_dirs.get(1))

    for d_id_b, pmap_b in sorted(add_dirs.items()):
        if not pmap_b:
            continue
        rep_b = _top_seq_in_pmap(pmap_b)
        target_d = d_id_b if d_id_b in (0, 1) else 0
        if rep_a0 is not None and rep_a1 is not None:
            s0 = _pattern_direction_alignment(rep_b, rep_a0, stops_list)
            s1 = _pattern_direction_alignment(rep_b, rep_a1, stops_list)
            if s0 > s1:
                target_d = 0
            elif s1 > s0:
                target_d = 1
        elif rep_a0 is not None:
            s0 = _pattern_direction_alignment(rep_b, rep_a0, stops_list)
            target_d = 1 if s0 < 0 else 0
        elif rep_a1 is not None:
            s1 = _pattern_direction_alignment(rep_b, rep_a1, stops_list)
            target_d = 0 if s1 < 0 else 1

        if target_d not in base_dirs:
            base_dirs[target_d] = {}
        _merge_pattern_maps(base_dirs[target_d], pmap_b)

    return base_dirs


def merge_joint_operator_bods_routes(routes_patterns, routes_meta, stops_list):
    """
    Merge multiple BODS GTFS route_ids that represent the SAME corridor & line number
    operated jointly by 2+ operators (e.g. daytime Op A + evening/Sunday Op B) or
    split across separate GTFS route_ids by the same operator.
    Requires >=60% stop overlap of the smaller route (and >=3 shared stops) so
    unrelated UK towns sharing a line number are never merged.
    """
    by_line = defaultdict(list)
    for rid in routes_patterns.keys():
        meta = routes_meta.get(rid)
        if not meta:
            continue
        norm_ln = normalize_line_key(meta["number"])
        if norm_ln:
            by_line[norm_ln].append(rid)

    merged_patterns = {}
    merged_meta = {}
    merged_count = 0

    for norm_ln, rids in by_line.items():
        if len(rids) == 1:
            rid = rids[0]
            merged_patterns[rid] = routes_patterns[rid]
            merged_meta[rid] = routes_meta[rid]
            continue

        items = []
        for rid in rids:
            dmap = routes_patterns[rid]
            s_set = set()
            runs = 0
            for pmap in dmap.values():
                for seq_t, pd in pmap.items():
                    s_set.update(seq_t)
                    runs += pd.get("runs", 0)
            items.append((runs, len(s_set), rid, s_set))

        items.sort(key=lambda x: (-x[0], -x[1], x[2]))

        clusters = []
        for runs, _slen, rid, s_set in items:
            best_cl = None
            best_ratio = 0.0
            for cl in clusters:
                smaller = min(len(s_set), len(cl["stops"]))
                if smaller < 3:
                    continue
                shared = len(s_set & cl["stops"])
                if shared < 3:
                    continue
                ratio = shared / smaller
                if ratio >= 0.60 and ratio > best_ratio:
                    best_ratio = ratio
                    best_cl = cl

            if best_cl is None:
                d_copy = {}
                for dk, pmap in routes_patterns[rid].items():
                    d_copy[dk] = {}
                    _merge_pattern_maps(d_copy[dk], pmap)
                clusters.append({
                    "primary_rid": rid,
                    "number": routes_meta[rid]["number"],
                    "ops": [(routes_meta[rid]["operator"], max(1, runs))],
                    "nocs": set(routes_meta[rid].get("nocs") or ()),
                    "regular_dow_mask": int(routes_meta[rid].get("regular_dow_mask") or 0),
                    "stops": set(s_set),
                    "dirs_map": d_copy,
                })
            else:
                best_cl["dirs_map"] = align_and_merge_dirs_maps(
                    best_cl["dirs_map"], routes_patterns[rid], stops_list
                )
                best_cl["stops"].update(s_set)
                best_cl["ops"].append((routes_meta[rid]["operator"], max(1, runs)))
                best_cl["nocs"].update(routes_meta[rid].get("nocs") or ())
                best_cl["regular_dow_mask"] |= int(routes_meta[rid].get("regular_dow_mask") or 0)
                merged_count += 1

        for cl in clusters:
            prid = cl["primary_rid"]
            merged_patterns[prid] = cl["dirs_map"]
            merged_meta[prid] = {
                "route_id": prid,
                "number": cl["number"],
                "operator": combine_operator_names(cl["ops"]),
                "nocs": cl["nocs"],
                "regular_dow_mask": cl["regular_dow_mask"],
            }

    return merged_patterns, merged_meta, merged_count


def _dir_stops_alignment(src_stops, dst_stops):
    """Compare stop-ID order between two built direction stop lists (+1 same, -1 opposite, 0 ambiguous)."""
    if not src_stops or not dst_stops:
        return 0
    dst_ids = [st["id"] for st in dst_stops]
    src_ids = [st["id"] for st in src_stops]
    core_d = dst_ids[:-1] if (len(dst_ids) > 2 and dst_ids[0] == dst_ids[-1]) else dst_ids
    core_s = src_ids[:-1] if (len(src_ids) > 2 and src_ids[0] == src_ids[-1]) else src_ids
    pos_d = {}
    for i, sid in enumerate(core_d):
        if sid not in pos_d:
            pos_d[sid] = i
    shared = [pos_d[sid] for sid in core_s if sid in pos_d]
    if len(shared) >= 2:
        inc = sum(1 for i in range(len(shared) - 1) if shared[i + 1] > shared[i])
        dec = sum(1 for i in range(len(shared) - 1) if shared[i + 1] < shared[i])
        if inc > dec:
            return 1
        if dec > inc:
            return -1
    return 0


def _merge_direction_departures_inplace(dst_dir, src_dir):
    """
    Merge per-stop departure timetables from src_dir into dst_dir in-place
    using circular-safe monotonic stop matching.
    """
    dst_stops = dst_dir.get("stops") or []
    src_stops = src_dir.get("stops") or []
    if not dst_stops or not src_stops:
        return 0

    dst_positions = defaultdict(list)
    for idx, st in enumerate(dst_stops):
        dst_positions[st["id"]].append(idx)

    dst_short_dests = list(dst_dir.get("shortDests") or [])
    dst_sd_to_idx = {name: i for i, name in enumerate(dst_short_dests)}
    src_short_dests = src_dir.get("shortDests") or []
    dst_end_name = (dst_stops[-1].get("name") or "").strip().lower()
    src_end_name = (src_stops[-1].get("name") or "").strip()

    last_p = -1
    matched = 0
    for s_st in src_stops:
        pos_list = dst_positions.get(s_st["id"])
        if not pos_list:
            continue
        chosen_p = None
        for p in pos_list:
            if p > last_p:
                chosen_p = p
                break
        if chosen_p is None:
            continue
        last_p = chosen_p
        matched += 1

        src_t = s_st.get("t") or []
        if not src_t:
            continue

        d_st = dst_stops[chosen_p]
        merged_map = defaultdict(int)
        for ent in d_st.get("t") or ():
            dep_m = ent[0]
            mask = ent[1]
            sd_i = ent[2] if len(ent) >= 3 else None
            merged_map[(dep_m, sd_i)] |= mask

        for ent in src_t:
            dep_m = ent[0]
            mask = ent[1]
            sd_name = None
            if len(ent) >= 3 and ent[2] < len(src_short_dests):
                sd_name = src_short_dests[ent[2]]
            elif src_end_name and src_end_name.lower() != dst_end_name and chosen_p < len(dst_stops) - 1:
                sd_name = src_end_name

            sd_i = None
            if sd_name and sd_name.lower() != dst_end_name:
                if sd_name not in dst_sd_to_idx:
                    dst_sd_to_idx[sd_name] = len(dst_short_dests)
                    dst_short_dests.append(sd_name)
                sd_i = dst_sd_to_idx[sd_name]
            merged_map[(dep_m, sd_i)] |= mask

        new_t = []
        for (dep_m, sd_i), d_mask in sorted(
            merged_map.items(),
            key=lambda x: (x[0][0], -1 if x[0][1] is None else x[0][1]),
        ):
            if sd_i is None:
                new_t.append([dep_m, d_mask])
            else:
                new_t.append([dep_m, d_mask, sd_i])
        d_st["t"] = new_t

    if dst_short_dests:
        dst_dir["shortDests"] = dst_short_dests
    return matched


def merge_into_existing_route_artifact(
    entry,
    tnds_operator,
    tnds_main_dirs,
    tnds_var_dirs,
    route_summaries,
    p2p_collector,
    stop_id_to_idx,
    bods_line_stops,
):
    """
    Merge complementary TNDS operator/timetables in-place into an existing BODS
    route JSON on disk (O(1) RAM), updating route_summaries and p2p_collector.
    """
    clean_id = entry["clean_id"]
    json_path = ROUTES_DIR / f"{clean_id}.json"
    if not json_path.exists():
        return False

    try:
        with open(json_path, "r", encoding="utf-8") as f:
            route_obj = json.load(f)
    except Exception:
        return False

    existing_dirs = route_obj.get("directions") or []
    tnds_dirs = tnds_main_dirs + tnds_var_dirs
    if not tnds_dirs:
        return False

    tnds_runs = sum(d.get("weeklyRuns", 0) for d in tnds_dirs)
    for d in tnds_dirs:
        d.pop("weeklyRuns", None)

    new_operator = combine_operator_names([
        (route_obj.get("operator", ""), 100),
        (tnds_operator, max(1, tnds_runs)),
    ])
    route_obj["operator"] = new_operator

    norm_ln = normalize_line_key(entry["number"])
    for t_dir in tnds_dirs:
        t_stops = t_dir.get("stops") or []
        t_stop_ids = {st["id"] for st in t_stops}
        if len(t_stop_ids) < 2:
            continue

        best_d = None
        best_ratio = 0.0
        for e_dir in existing_dirs:
            e_stops = e_dir.get("stops") or []
            e_stop_ids = {st["id"] for st in e_stops}
            smaller = min(len(t_stop_ids), len(e_stop_ids))
            if smaller < 2:
                continue
            # Do not silently swallow a genuine detour serving >=2 stops absent from e_dir
            if len(t_stop_ids - e_stop_ids) > 1:
                continue
            shared = len(t_stop_ids & e_stop_ids)
            ratio = shared / smaller
            if ratio < 0.60:
                continue
            align = _dir_stops_alignment(t_stops, e_stops)
            if align < 0:
                continue
            if ratio > best_ratio or (ratio == best_ratio and best_d is not None and best_d.get("isVariant") and not e_dir.get("isVariant")):
                best_ratio = ratio
                best_d = e_dir

        if best_d is not None:
            _merge_direction_departures_inplace(best_d, t_dir)
        else:
            existing_mains = [d for d in existing_dirs if not d.get("isVariant")]
            main_dir_ids = {d.get("dirId") for d in existing_mains}
            # Determine which direction (0 or 1) this pattern aligns with
            aligned_main = None
            best_align = -2
            for m_d in existing_mains:
                al = _dir_stops_alignment(t_stops, m_d.get("stops") or [])
                if al > best_align:
                    best_align = al
                    aligned_main = m_d

            if not t_dir.get("isVariant") and len(main_dir_ids) < 2 and best_align <= 0:
                t_dir["dirId"] = 1 if 0 in main_dir_ids else 0
                existing_dirs.insert(len(existing_mains), t_dir)
            else:
                t_dir["isVariant"] = True
                if aligned_main is not None and aligned_main.get("dirId") is not None:
                    t_dir["dirId"] = aligned_main["dirId"]
                    if not t_dir.get("variantStop"):
                        m_stop_ids = {st["id"] for st in (aligned_main.get("stops") or ())}
                        distinct_names = [st["name"] for st in t_stops if st["id"] not in m_stop_ids and st.get("name")]
                        if distinct_names:
                            t_dir["variantStop"] = distinct_names[len(distinct_names) // 2]
                dir_variants = sum(1 for d in existing_dirs if d.get("isVariant") and d.get("dirId") == t_dir.get("dirId"))
                if dir_variants < 5:
                    existing_dirs.append(t_dir)

        entry["stops"].update(t_stop_ids)
        if bods_line_stops is not None and norm_ln:
            bods_line_stops[norm_ln].update(t_stop_ids)

    main_dirs_now = [d for d in existing_dirs if not d.get("isVariant")]
    var_dirs_now = [d for d in existing_dirs if d.get("isVariant")]
    _disambiguate_circular_headsigns(main_dirs_now)

    combined_mask = 0
    for d in existing_dirs:
        for st in d.get("stops") or ():
            for ent in st.get("t") or ():
                combined_mask |= ent[1]
    entry["dow_mask"] = combined_mask & 0x7F
    entry["regular_dow_mask"] = (entry.get("regular_dow_mask", 0) | combined_mask) & 0x7F
    entry["operator"] = new_operator
    for p in new_operator.split(" / "):
        k = normalize_operator_key(p)
        if k:
            entry["op_keys"].add(k)

    route_obj["directions"] = existing_dirs
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(route_obj, f, ensure_ascii=False, separators=(",", ":"))

    out_dir_id = main_dirs_now[0].get("dirId") if len(main_dirs_now) > 0 else None
    in_dir_id = main_dirs_now[1].get("dirId") if len(main_dirs_now) > 1 else None
    summary = route_summaries[entry["summary_idx"]]
    summary["operator"] = new_operator
    if len(main_dirs_now) > 0:
        summary["out"] = main_dirs_now[0].get("headsign", summary["out"])
    if len(main_dirs_now) > 1:
        summary["in"] = main_dirs_now[1].get("headsign", summary["in"])
    summary["variants"] = len(var_dirs_now)
    summary["outV"] = sum(1 for v in var_dirs_now if v.get("dirId") == out_dir_id) if out_dir_id is not None else 0
    summary["inV"] = sum(1 for v in var_dirs_now if v.get("dirId") == in_dir_id) if in_dir_id is not None else 0

    if p2p_collector is not None and stop_id_to_idx is not None:
        bg = entry["bg"]
        fg = entry["fg"]
        fare_scheme = entry["fare_scheme"]
        route_p2p = []
        for dir_idx, d_obj in enumerate(existing_dirs):
            dm, first_m, last_m, hw = extract_p2p_schedule_stats(d_obj)
            if d_obj.get("isVariant") and dm == 0:
                continue
            pts = []
            for st in d_obj.get("stops", []):
                s_idx = stop_id_to_idx.get(st["id"])
                if s_idx is not None:
                    pts.append(s_idx)
                    pts.append(int(st.get("offsetMins", 0)))
            if len(pts) >= 4:
                route_p2p.append((
                    clean_id,
                    dir_idx,
                    entry["number"],
                    d_obj.get("headsign", ""),
                    new_operator,
                    bg,
                    fg,
                    fare_scheme,
                    dm,
                    first_m,
                    last_m,
                    hw,
                    tuple(pts),
                ))
        if isinstance(p2p_collector, dict):
            p2p_collector[clean_id] = route_p2p
        else:
            p2p_collector[:] = [rec for rec in p2p_collector if rec[0] != clean_id]
            p2p_collector.extend(route_p2p)

    return True


# ==============================================================================
# TNDS (TransXChange XML) PARSING & ZERO-LOSS PRE-SCREENING
# ==============================================================================

def _local(tag):
    if "}" in tag:
        return tag.rsplit("}", 1)[1]
    return tag


def _child_text(elem, child_name):
    if elem is None:
        return ""
    for ch in elem:
        if _local(ch.tag) == child_name:
            return (ch.text or "").strip()
    return ""


def _find_child(elem, child_name):
    if elem is None:
        return None
    for ch in elem:
        if _local(ch.tag) == child_name:
            return ch
    return None


def _iter_children(elem, child_name):
    if elem is None:
        return
    for ch in elem:
        if _local(ch.tag) == child_name:
            yield ch


def parse_date_ranges(container_elem):
    ranges = []
    if container_elem is None:
        return ranges
    for dr in _iter_children(container_elem, "DateRange"):
        s = parse_iso_date(_child_text(dr, "StartDate"))
        e = parse_iso_date(_child_text(dr, "EndDate")) or s
        if s and e:
            ranges.append((s, e))
    return ranges


def date_in_ranges(d, ranges):
    for s, e in ranges:
        if s <= d <= e:
            return True
    return False


def parse_txc_operating_profile(op_elem):
    """
    Parse a TransXChange <OperatingProfile> element into a compact dict.
    """
    if op_elem is None:
        return None

    prof = {
        "dow_mask": None,
        "special_op": [],
        "special_non_op": [],
        "bh_op": set(),
        "bh_non_op": set(),
        "so_op_work": [],
        "so_op_hol": [],
        "so_non_work": [],
        "so_non_hol": [],
    }

    reg = _find_child(op_elem, "RegularDayType")
    if reg is not None:
        dow_el = _find_child(reg, "DaysOfWeek")
        if dow_el is not None:
            mask = 0
            for ch in dow_el:
                t = _local(ch.tag)
                if t == "Monday":
                    mask |= 1 << 0
                elif t == "Tuesday":
                    mask |= 1 << 1
                elif t == "Wednesday":
                    mask |= 1 << 2
                elif t == "Thursday":
                    mask |= 1 << 3
                elif t == "Friday":
                    mask |= 1 << 4
                elif t == "Saturday":
                    mask |= 1 << 5
                elif t == "Sunday":
                    mask |= 1 << 6
                elif t == "MondayToFriday":
                    mask |= 0b0011111
                elif t == "MondayToSaturday":
                    mask |= 0b0111111
                elif t == "MondayToSunday":
                    mask |= 0b1111111
                elif t == "Weekend":
                    mask |= 0b1100000
                elif t == "NotSaturday":
                    mask |= 0b1011111
                elif t == "NotMonday":
                    mask |= 0b1111110
                elif t == "NotTuesday":
                    mask |= 0b1111101
                elif t == "NotWednesday":
                    mask |= 0b1111011
                elif t == "NotThursday":
                    mask |= 0b1110111
                elif t == "NotFriday":
                    mask |= 0b1101111
                elif t == "NotSunday":
                    mask |= 0b0111111
            prof["dow_mask"] = mask
        elif _find_child(reg, "HolidaysOnly") is not None:
            prof["dow_mask"] = 0

    spec = _find_child(op_elem, "SpecialDaysOperation")
    if spec is not None:
        prof["special_op"] = parse_date_ranges(_find_child(spec, "DaysOfOperation"))
        prof["special_non_op"] = parse_date_ranges(_find_child(spec, "DaysOfNonOperation"))

    bh = _find_child(op_elem, "BankHolidayOperation")
    if bh is not None:
        bh_op_el = _find_child(bh, "DaysOfOperation")
        if bh_op_el is not None:
            for ch in bh_op_el:
                prof["bh_op"].add(_local(ch.tag))
        bh_non_el = _find_child(bh, "DaysOfNonOperation")
        if bh_non_el is not None:
            for ch in bh_non_el:
                prof["bh_non_op"].add(_local(ch.tag))

    so = _find_child(op_elem, "ServicedOrganisationDayType")
    if so is not None:
        so_op = _find_child(so, "DaysOfOperation")
        if so_op is not None:
            for wd in _iter_children(so_op, "WorkingDays"):
                for ref in _iter_children(wd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_op_work"].append(ref.text.strip())
            for hl in _iter_children(so_op, "Holidays"):
                for ref in _iter_children(hl, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_op_hol"].append(ref.text.strip())
        so_non = _find_child(so, "DaysOfNonOperation")
        if so_non is not None:
            for wd in _iter_children(so_non, "WorkingDays"):
                for ref in _iter_children(wd, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_non_work"].append(ref.text.strip())
            for hl in _iter_children(so_non, "Holidays"):
                for ref in _iter_children(hl, "ServicedOrganisationRef"):
                    if ref.text and ref.text.strip():
                        prof["so_non_hol"].append(ref.text.strip())

    return prof


def evaluate_txc_7day_mask(
    svc_prof,
    vj_prof,
    op_start,
    op_end,
    serviced_orgs,
    date_objs,
    bh_tags_map,
):
    """
    Compute the exact 7-bit active day mask (Mon=bit0 .. Sun=bit6) for a
    TransXChange VehicleJourney across the next 7 UK dates.
    """
    dow_mask = 0b0011111
    if svc_prof and svc_prof["dow_mask"] is not None:
        dow_mask = svc_prof["dow_mask"]
    if vj_prof and vj_prof["dow_mask"] is not None:
        dow_mask = vj_prof["dow_mask"]

    active_prof = vj_prof if vj_prof is not None else svc_prof
    special_op = (svc_prof["special_op"] if svc_prof else []) + (vj_prof["special_op"] if vj_prof else [])
    special_non_op = (svc_prof["special_non_op"] if svc_prof else []) + (vj_prof["special_non_op"] if vj_prof else [])
    bh_op = (svc_prof["bh_op"] if svc_prof else set()) | (vj_prof["bh_op"] if vj_prof else set())
    bh_non_op = (svc_prof["bh_non_op"] if svc_prof else set()) | (vj_prof["bh_non_op"] if vj_prof else set())

    so_op_work = (active_prof["so_op_work"] if active_prof else []) or (svc_prof["so_op_work"] if svc_prof else [])
    so_op_hol = (active_prof["so_op_hol"] if active_prof else []) or (svc_prof["so_op_hol"] if svc_prof else [])
    so_non_work = (active_prof["so_non_work"] if active_prof else []) or (svc_prof["so_non_work"] if svc_prof else [])
    so_non_hol = (active_prof["so_non_hol"] if active_prof else []) or (svc_prof["so_non_hol"] if svc_prof else [])

    out_mask = 0
    for d, py_wd, bit in date_objs:
        if op_start and d < op_start:
            continue
        if op_end and d > op_end:
            continue

        runs = (dow_mask & bit) != 0

        if runs and so_op_work:
            defined_ranges = []
            for org_id in so_op_work:
                defined_ranges.extend(serviced_orgs.get(org_id, {}).get("working", []))
            if defined_ranges and not date_in_ranges(d, defined_ranges):
                runs = False

        if runs and so_op_hol:
            defined_ranges = []
            for org_id in so_op_hol:
                defined_ranges.extend(serviced_orgs.get(org_id, {}).get("holidays", []))
            if defined_ranges and not date_in_ranges(d, defined_ranges):
                runs = False

        if runs and so_non_work:
            for org_id in so_non_work:
                if date_in_ranges(d, serviced_orgs.get(org_id, {}).get("working", [])):
                    runs = False
                    break

        if runs and so_non_hol:
            for org_id in so_non_hol:
                if date_in_ranges(d, serviced_orgs.get(org_id, {}).get("holidays", [])):
                    runs = False
                    break

        iso = d.isoformat()
        day_bh_tags = bh_tags_map.get(iso)
        if day_bh_tags:
            if bh_non_op and (bh_non_op & day_bh_tags):
                runs = False
            if bh_op and (bh_op & day_bh_tags):
                runs = True

        if special_non_op and date_in_ranges(d, special_non_op):
            runs = False
        if special_op and date_in_ranges(d, special_op):
            runs = True

        if runs:
            out_mask |= bit

    return out_mask


def split_undirected_patterns(pattern_map, stops_list):
    """
    When BODS or TNDS puts both outbound and inbound journeys under the same
    direction (e.g. omitted GTFS direction_id or school services like Vision Bus 925),
    split reverse-order stop sequences cleanly into dir0 and dir1 while keeping
    one-way circular loops intact in dir0.
    """
    if len(pattern_map) <= 1:
        return pattern_map, {}

    items = sorted(pattern_map.items(), key=lambda x: (x[1]["runs"], len(x[0])), reverse=True)
    ref_seq = items[0][0]
    ref_start = stops_list[ref_seq[0]]
    ref_end = stops_list[ref_seq[-1]]
    is_ref_circular = (
        ref_seq[0] == ref_seq[-1]
        or math.hypot(ref_start[3] - ref_end[3], ref_start[4] - ref_end[4]) < 0.0025
    )

    # For circular ref_seq, drop the closing duplicate stop before indexing positions
    # so the first stop isn't overwritten by the final index.
    ref_core = ref_seq[:-1] if (len(ref_seq) > 2 and ref_seq[0] == ref_seq[-1]) else ref_seq
    ref_pos = {}
    for i, s in enumerate(ref_core):
        if s not in ref_pos:
            ref_pos[s] = i

    dir0 = {}
    dir1 = {}
    for seq, pdata in items:
        if seq == ref_seq:
            dir0[seq] = pdata
            continue

        seq_core = seq[:-1] if (len(seq) > 2 and seq[0] == seq[-1]) else seq
        shared_positions = [ref_pos[s] for s in seq_core if s in ref_pos]
        if len(shared_positions) >= 2:
            inc = sum(1 for i in range(len(shared_positions) - 1) if shared_positions[i + 1] > shared_positions[i])
            dec = sum(1 for i in range(len(shared_positions) - 1) if shared_positions[i + 1] < shared_positions[i])
            if is_ref_circular:
                # Only split a circular route into dir1 when shared interior stops clearly run in reverse
                if dec > inc and dec >= 2:
                    dir1[seq] = pdata
                else:
                    dir0[seq] = pdata
                continue
            if dec > inc:
                dir1[seq] = pdata
                continue
            if inc > dec:
                dir0[seq] = pdata
                continue

        if is_ref_circular:
            dir0[seq] = pdata
            continue

        st_s = stops_list[seq[0]]
        st_e = stops_list[seq[-1]]
        same_score = (
            math.hypot(st_s[3] - ref_start[3], st_s[4] - ref_start[4])
            + math.hypot(st_e[3] - ref_end[3], st_e[4] - ref_end[4])
        )
        rev_score = (
            math.hypot(st_s[3] - ref_end[3], st_s[4] - ref_end[4])
            + math.hypot(st_e[3] - ref_start[3], st_e[4] - ref_start[4])
        )
        if rev_score + 0.002 < same_score:
            dir1[seq] = pdata
        else:
            dir0[seq] = pdata

    return dir0, dir1


def fast_prescreen_tnds_xml(xml_bytes, bods_line_stops, written_routes_by_line=None):
    """
    Zero-loss pre-screening before full XML DOM parsing:
    Inspects ONLY the small header before <VehicleJourneys> (<StopPoints> + <LineName> + <Operators>).
    Returns False ONLY when every line in the XML is already covered by BODS with the
    same operator across all 7 days and >=25% stop overlap; otherwise returns True (fail-open).
    """
    m_vj = TXC_VJ_OPEN_RE.search(xml_bytes)
    head = xml_bytes[: m_vj.start()] if m_vj else xml_bytes

    raw_lines = TXC_LINE_RE.findall(head)
    if not raw_lines:
        return True

    norm_lines = set()
    for raw_ln in raw_lines:
        k = normalize_line_key(raw_ln.decode("utf-8", "ignore"))
        if k:
            norm_lines.add(k)
    if not norm_lines:
        return True

    for norm_ln in norm_lines:
        if norm_ln not in bods_line_stops:
            return True

    m_sp_open = TXC_STOPPOINTS_OPEN_RE.search(head)
    if not m_sp_open:
        return True
    m_sp_close = TXC_STOPPOINTS_CLOSE_RE.search(head, m_sp_open.end())
    if not m_sp_close:
        return True

    sp_block = head[m_sp_open.end() : m_sp_close.start()]
    stop_ids = {
        s.decode("utf-8", "ignore").strip()
        for s in TXC_STOP_REF_RE.findall(sp_block)
    }
    stop_ids.discard("")
    if len(stop_ids) < 2:
        return True

    xml_op_keys = set()
    xml_nocs = set()
    if written_routes_by_line is not None:
        for raw_op in TXC_OP_RE.findall(head):
            ok_key = normalize_operator_key(raw_op.decode("utf-8", "ignore"))
            if ok_key:
                xml_op_keys.add(ok_key)
        for raw_noc in TXC_NOC_RE.findall(head):
            nc = raw_noc.decode("utf-8", "ignore").strip().upper()
            if nc:
                xml_nocs.add(nc)

    xml_dow_mask = None
    threshold = max(2, int(len(stop_ids) * 0.25))
    for norm_ln in norm_lines:
        existing_stops = bods_line_stops.get(norm_ln)
        if not existing_stops or len(stop_ids & existing_stops) < threshold:
            return True
        if written_routes_by_line is not None:
            entries = written_routes_by_line.get(norm_ln) or ()
            matched_entry = None
            for ent in entries:
                if len(stop_ids & ent["stops"]) >= threshold:
                    matched_entry = ent
                    break
            if matched_entry is None:
                return True
            # Never fast-skip against an earlier TNDS route (London/Scotland/Wales often split day/evening XMLs)
            if matched_entry.get("source") != "bods":
                return True
            # Check NOC code match first, then same-company operator name/brand match
            ent_nocs = matched_entry.get("nocs") or ()
            noc_matched = bool(xml_nocs and ent_nocs and not xml_nocs.isdisjoint(ent_nocs))
            if not noc_matched and xml_op_keys and matched_entry["op_keys"] and not operator_keys_overlap(xml_op_keys, matched_entry["op_keys"]):
                return True
            # Fail-open ONLY if TNDS XML contains weekday tags missing from BODS's regular (pre-Bank-Holiday) schedule
            bods_reg_dm = (matched_entry.get("regular_dow_mask") or matched_entry["dow_mask"]) & 0x7F
            if bods_reg_dm != 0x7F:
                if xml_dow_mask is None:
                    xml_dow_mask = extract_txc_xml_dow_mask(xml_bytes)
                if (xml_dow_mask & ~bods_reg_dm) != 0:
                    return True

    return False


def ensure_stop_indexed(atco, local_name, local_ind, local_lat, local_lng, stops_list, stop_id_to_idx, naptan_stops):
    existing = stop_id_to_idx.get(atco)
    if existing is not None:
        return existing

    name = local_name
    indicator = local_ind
    lat = local_lat
    lng = local_lng

    naptan_record = naptan_stops.get(atco.upper())
    if naptan_record is not None:
        naptan_name, naptan_indicator, naptan_lat, naptan_lng = naptan_record
        lat, lng = naptan_lat, naptan_lng
        if not name:
            name = naptan_name
        if not indicator:
            indicator = naptan_indicator

    if lat is None or lng is None:
        return None

    idx = len(stops_list)
    stops_list.append((atco, name or atco, (indicator or "")[:24], round(lat, 6), round(lng, 6)))
    stop_id_to_idx[atco] = idx
    return idx


def parse_tnds_xml_bytes(
    xml_bytes,
    region_code,
    today,
    date_objs,
    bank_hol_tags_by_region,
    bods_line_stops,
    stops_list,
    stop_id_to_idx,
    naptan_stops,
    written_routes_by_line=None,
):
    """
    Parse a single TNDS TransXChange XML document and return route pattern bundles
    for any lines not already covered by BODS.
    """
    try:
        root = ET.fromstring(xml_bytes)
    except Exception:
        return []

    # 1. Local StopPoints (names + inline coords if present)
    local_stop_info = {}
    sp_root = _find_child(root, "StopPoints")
    if sp_root is not None:
        for ch in sp_root:
            tag = _local(ch.tag)
            if tag == "AnnotatedStopPointRef":
                atco = _child_text(ch, "StopPointRef")
                if not atco:
                    continue
                common = _child_text(ch, "CommonName")
                loc = _child_text(ch, "LocalityName")
                ind = _child_text(ch, "Indicator")
                name = (
                    f"{loc}, {common}"
                    if (loc and common and loc.lower() not in common.lower())
                    else (common or loc)
                )
                lat = lng = None
                loc_el = _find_child(ch, "Location")
                if loc_el is not None:
                    try:
                        lat = float(_child_text(loc_el, "Latitude"))
                        lng = float(_child_text(loc_el, "Longitude"))
                    except Exception:
                        lat = lng = None
                local_stop_info[atco] = (name, ind, lat, lng)
            elif tag == "StopPoint":
                atco = _child_text(ch, "AtcoCode")
                if not atco:
                    continue
                desc = _find_child(ch, "Descriptor")
                common = _child_text(desc, "CommonName") if desc is not None else ""
                ind = _child_text(desc, "Indicator") if desc is not None else ""
                lat = lng = None
                place = _find_child(ch, "Place")
                loc_el = _find_child(place, "Location") if place is not None else None
                if loc_el is not None:
                    try:
                        lat = float(_child_text(loc_el, "Latitude"))
                        lng = float(_child_text(loc_el, "Longitude"))
                    except Exception:
                        lat = lng = None
                local_stop_info[atco] = (common, ind, lat, lng)

    # 2. Operators (keep primary display name + normalized aliases + NOC codes for accurate BODS matching)
    operators = {}
    operator_keys_map = {}
    operator_nocs_map = {}
    ops_root = _find_child(root, "Operators")
    if ops_root is not None:
        for op in ops_root:
            oid = op.attrib.get("id", "")
            tn = _child_text(op, "TradingName")
            sn = _child_text(op, "OperatorShortName")
            ln = _child_text(op, "OperatorNameOnLicence")
            noc = _child_text(op, "NationalOperatorCode")
            ocode = _child_text(op, "OperatorCode")
            name = tn or sn or ln or "UK Bus"
            keys = {normalize_operator_key(x) for x in (tn, sn, ln) if x}
            keys.discard("")
            nocs = {x.strip().upper() for x in (noc, ocode) if x and x.strip()}
            if oid:
                operators[oid] = name
                operator_keys_map[oid] = keys
                operator_nocs_map[oid] = nocs
            elif "default" not in operators:
                operators["default"] = name
                operator_keys_map["default"] = keys
                operator_nocs_map["default"] = nocs

    # 3. ServicedOrganisations (school working days & holidays)
    serviced_orgs = {}
    so_root = _find_child(root, "ServicedOrganisations")
    if so_root is not None:
        for org in _iter_children(so_root, "ServicedOrganisation"):
            org_code = _child_text(org, "OrganisationCode")
            if not org_code:
                continue
            working = parse_date_ranges(_find_child(org, "WorkingDays"))
            holidays = parse_date_ranges(_find_child(org, "Holidays"))
            serviced_orgs[org_code] = {"working": working, "holidays": holidays}

    # 4. JourneyPatternSections -> timing links
    jps_map = {}
    jps_root = _find_child(root, "JourneyPatternSections")
    if jps_root is not None:
        for sec in _iter_children(jps_root, "JourneyPatternSection"):
            sec_id = sec.attrib.get("id", "")
            if not sec_id:
                continue
            links = []
            for tl in _iter_children(sec, "JourneyPatternTimingLink"):
                tl_id = tl.attrib.get("id", "")
                fr = _find_child(tl, "From")
                to = _find_child(tl, "To")
                from_ref = _child_text(fr, "StopPointRef")
                to_ref = _child_text(to, "StopPointRef")
                if not from_ref or not to_ref:
                    continue
                wait_from = parse_iso_duration_secs(_child_text(fr, "WaitTime"))
                wait_to = parse_iso_duration_secs(_child_text(to, "WaitTime"))
                run_s = parse_iso_duration_secs(_child_text(tl, "RunTime"))
                links.append((tl_id, from_ref, to_ref, wait_from, run_s, wait_to))
            if links:
                jps_map[sec_id] = links

    if not jps_map:
        return []

    # 5. Services -> Lines + JourneyPatterns + OperatingPeriod + OperatingProfile
    services = {}
    jp_to_info = {}
    svcs_root = _find_child(root, "Services")
    if svcs_root is None:
        return []

    bh_bucket = "sc" if region_code == "S" else "ew"
    bh_tags_map = bank_hol_tags_by_region.get(bh_bucket, {})

    for svc in _iter_children(svcs_root, "Service"):
        svc_code = _child_text(svc, "ServiceCode") or "svc"
        mode = (_child_text(svc, "Mode") or "bus").lower()
        if mode and mode not in ("bus", "coach", ""):
            continue

        op_period = _find_child(svc, "OperatingPeriod")
        op_start = parse_iso_date(_child_text(op_period, "StartDate")) if op_period is not None else None
        op_end = parse_iso_date(_child_text(op_period, "EndDate")) if op_period is not None else None
        if op_end and op_end < (today - datetime.timedelta(days=30)):
            continue
        if op_start and op_start > (today + datetime.timedelta(days=90)):
            continue

        op_ref = _child_text(svc, "RegisteredOperatorRef")
        op_name = operators.get(op_ref) or operators.get("default") or "UK Bus"
        op_keys = operator_keys_map.get(op_ref) or operator_keys_map.get("default") or set()
        op_nocs = operator_nocs_map.get(op_ref) or operator_nocs_map.get("default") or set()
        svc_prof = parse_txc_operating_profile(_find_child(svc, "OperatingProfile"))

        lines_map = {}
        lines_el = _find_child(svc, "Lines")
        if lines_el is not None:
            for ln in _iter_children(lines_el, "Line"):
                lid = ln.attrib.get("id", "")
                lname = _child_text(ln, "LineName")
                if lname:
                    lines_map[lid or lname] = lname

        if not lines_map:
            continue

        std = _find_child(svc, "StandardService")
        if std is None:
            continue
        svc_dest = _child_text(std, "Destination")

        services[svc_code] = {
            "service_code": svc_code,
            "operator": op_name,
            "op_keys": op_keys,
            "nocs": op_nocs,
            "op_start": op_start,
            "op_end": op_end,
            "svc_prof": svc_prof,
            "lines": lines_map,
            "dest": svc_dest,
        }

        for jp in _iter_children(std, "JourneyPattern"):
            jp_id = jp.attrib.get("id", "")
            if not jp_id:
                continue
            dir_raw = (_child_text(jp, "Direction") or "").lower()
            if dir_raw in ("inbound", "anticlockwise"):
                d_id = 1
            elif dir_raw in ("outbound", "clockwise"):
                d_id = 0
            else:
                d_id = None
            dest_disp = _child_text(jp, "DestinationDisplay") or svc_dest
            sec_refs = [
                (el.text or "").strip()
                for el in _iter_children(jp, "JourneyPatternSectionRefs")
                if (el.text or "").strip()
            ]
            if sec_refs:
                jp_to_info[jp_id] = {
                    "service_code": svc_code,
                    "dir_id": d_id,
                    "headsign": dest_disp,
                    "sec_refs": sec_refs,
                }

    if not services or not jp_to_info:
        return []

    # 6. VehicleJourneys
    vj_root = _find_child(root, "VehicleJourneys")
    if vj_root is None:
        return []

    vj_jp_lookup = {}
    vj_list = list(_iter_children(vj_root, "VehicleJourney"))
    for vj in vj_list:
        vj_code = _child_text(vj, "VehicleJourneyCode")
        jpr = _child_text(vj, "JourneyPatternRef")
        if vj_code and jpr:
            vj_jp_lookup[vj_code] = jpr

    grouped = {}
    grouped_stop_atcos = defaultdict(set)

    for vj in vj_list:
        svc_code = _child_text(vj, "ServiceRef")
        svc = services.get(svc_code)
        if not svc:
            continue

        line_ref = _child_text(vj, "LineRef")
        line_name = svc["lines"].get(line_ref)
        if not line_name:
            if len(svc["lines"]) == 1:
                line_name = next(iter(svc["lines"].values()))
            else:
                continue

        jp_ref = _child_text(vj, "JourneyPatternRef")
        if not jp_ref:
            vj_ref = _child_text(vj, "VehicleJourneyRef")
            jp_ref = vj_jp_lookup.get(vj_ref, "")
        jp = jp_to_info.get(jp_ref)
        if not jp:
            continue

        dep_m = parse_time_to_mins(_child_text(vj, "DepartureTime"))
        if dep_m is None:
            continue
        day_shift_raw = _child_text(vj, "DepartureDayShift")
        if day_shift_raw:
            try:
                if int(day_shift_raw) == 1 and dep_m < 1440:
                    dep_m += 1440
            except Exception:
                pass

        vj_run_override = {}
        for vjtl in _iter_children(vj, "VehicleJourneyTimingLink"):
            jptl_ref = _child_text(vjtl, "JourneyPatternTimingLinkRef")
            if jptl_ref:
                rt = _child_text(vjtl, "RunTime")
                if rt:
                    vj_run_override[jptl_ref] = parse_iso_duration_secs(rt)

        raw_stops = []
        cum_secs = []
        cur_sec = 0
        for s_ref in jp["sec_refs"]:
            links = jps_map.get(s_ref)
            if not links:
                continue
            for tl_id, fr_ref, to_ref, wait_from, run_s, wait_to in links:
                if not raw_stops:
                    raw_stops.append(fr_ref)
                    cum_secs.append(cur_sec)
                elif raw_stops[-1] != fr_ref:
                    raw_stops.append(fr_ref)
                    cum_secs.append(cur_sec)
                cur_sec += wait_from
                cur_sec += vj_run_override.get(tl_id, run_s)
                raw_stops.append(to_ref)
                cum_secs.append(cur_sec)
                cur_sec += wait_to

        if len(raw_stops) < 2:
            continue

        seq_indices = []
        valid_offsets_min = []
        for idx_s, atco in enumerate(raw_stops):
            l_name, l_ind, l_lat, l_lng = local_stop_info.get(atco, ("", "", None, None))
            s_idx = ensure_stop_indexed(
                atco, l_name, l_ind, l_lat, l_lng, stops_list, stop_id_to_idx, naptan_stops
            )
            if s_idx is not None:
                if not seq_indices or seq_indices[-1] != s_idx:
                    seq_indices.append(s_idx)
                    valid_offsets_min.append(int(round(cum_secs[idx_s] / 60.0)))

        if len(seq_indices) < 2:
            continue

        vj_prof = parse_txc_operating_profile(_find_child(vj, "OperatingProfile"))
        mask = evaluate_txc_7day_mask(
            svc["svc_prof"],
            vj_prof,
            svc["op_start"],
            svc["op_end"],
            serviced_orgs,
            date_objs,
            bh_tags_map,
        )

        dep_starts = [dep_m]
        freq_el = _find_child(vj, "Frequency")
        if freq_el is not None:
            end_m = parse_time_to_mins(_child_text(freq_el, "EndTime"))
            int_el = _find_child(freq_el, "Interval")
            sched_f = _child_text(int_el, "ScheduledFrequency") if int_el is not None else ""
            step_min = int(round(parse_iso_duration_secs(sched_f) / 60.0)) if sched_f else 0
            if end_m is not None and step_min >= 2:
                if end_m < dep_m:
                    if (dep_m >= 1440 and end_m < 1440) or (dep_m < 1440 and (dep_m - end_m) > 720):
                        end_m += 1440
                cur_dep = dep_m + step_min
                while cur_dep <= end_m and cur_dep < DEP_NONE - 1 and len(dep_starts) < 120:
                    dep_starts.append(cur_dep)
                    cur_dep += step_min

        seq_tuple = tuple(seq_indices)
        g_key = (svc_code, line_name)
        if g_key not in grouped:
            grouped[g_key] = {
                "svc_code": svc_code,
                "number": line_name,
                "operator": svc["operator"],
                "op_keys": set(svc.get("op_keys") or ()),
                "nocs": set(svc.get("nocs") or ()),
                "by_dir": defaultdict(dict),
            }

        d_bucket = jp["dir_id"] if jp["dir_id"] is not None else -1
        headsign = _child_text(vj, "DestinationDisplay") or jp["headsign"]
        pmap = grouped[g_key]["by_dir"][d_bucket]
        if seq_tuple not in pmap:
            pmap[seq_tuple] = {"headsign": headsign, "trips": [], "runs": 0}
        elif not pmap[seq_tuple]["headsign"] and headsign:
            pmap[seq_tuple]["headsign"] = headsign

        days_cnt = count_mask_days(mask)
        for ds in dep_starts:
            times_list = [min(DEP_NONE - 1, ds + off) for off in valid_offsets_min]
            pmap[seq_tuple]["trips"].append((times_list, mask))
            pmap[seq_tuple]["runs"] += days_cnt

        for s_idx in seq_indices:
            grouped_stop_atcos[g_key].add(stops_list[s_idx][0])

    # 7. Deduplicate against BODS (preserving joint-operator, complementary-day & split TNDS services)
    extracted = []
    for g_key, info in grouped.items():
        norm_ln = normalize_line_key(info["number"])
        stop_atcos = grouped_stop_atcos[g_key]
        if len(stop_atcos) < 2:
            continue

        merge_target = None
        if written_routes_by_line is not None and norm_ln:
            entries = written_routes_by_line.get(norm_ln) or ()
            tnds_op_keys = set(info.get("op_keys") or ())
            tnds_nocs = set(info.get("nocs") or ())
            k_disp = normalize_operator_key(info["operator"])
            if k_disp:
                tnds_op_keys.add(k_disp)
            tnds_dow_mask = 0
            for pmap in info["by_dir"].values():
                for pd in pmap.values():
                    for _tl, msk in pd["trips"]:
                        tnds_dow_mask |= msk
            tnds_dow_mask &= 0x7F

            best_ent = None
            best_ratio = 0.0
            best_shared = 0
            for ent in entries:
                smaller = min(len(stop_atcos), len(ent["stops"]))
                if smaller < 2:
                    continue
                shared = len(stop_atcos & ent["stops"])
                ratio = shared / smaller
                if shared >= 2 and ratio >= 0.25 and ratio > best_ratio:
                    best_ratio = ratio
                    best_shared = shared
                    best_ent = ent

            if best_ent is not None:
                ent_nocs = best_ent.get("nocs") or ()
                noc_matched = bool(tnds_nocs and ent_nocs and not tnds_nocs.isdisjoint(ent_nocs))
                is_diff_op = bool(not noc_matched and tnds_op_keys and best_ent["op_keys"] and not operator_keys_overlap(tnds_op_keys, best_ent["op_keys"]))
                has_new_days = bool(tnds_dow_mask & ~best_ent["dow_mask"])
                is_split_tnds = best_ent.get("source") == "tnds"
                if not is_split_tnds and not is_diff_op and not has_new_days:
                    continue
                # High corridor overlap -> merge into the existing route JSON instead of creating a duplicate card
                if best_shared >= 3 and best_ratio >= 0.60:
                    merge_target = best_ent
        else:
            existing_stops = bods_line_stops.get(norm_ln)
            if existing_stops:
                threshold = max(2, int(len(stop_atcos) * 0.25))
                if len(stop_atcos & existing_stops) >= threshold:
                    continue

        by_dir = info["by_dir"]
        dirs_map = {}

        if 0 in by_dir and 1 in by_dir:
            dirs_map[0] = by_dir[0]
            dirs_map[1] = by_dir[1]
            if -1 in by_dir:
                for seq_t, pd in by_dir[-1].items():
                    dirs_map[0].setdefault(seq_t, pd)
        else:
            combined = {}
            for d_k in sorted(by_dir.keys()):
                for seq_t, pd in by_dir[d_k].items():
                    if seq_t not in combined:
                        combined[seq_t] = pd
                    else:
                        combined[seq_t]["trips"].extend(pd["trips"])
                        combined[seq_t]["runs"] += pd["runs"]
            d0, d1 = split_undirected_patterns(combined, stops_list)
            if d0:
                dirs_map[0] = d0
            if d1:
                dirs_map[1] = d1

        if dirs_map:
            extracted.append({
                "raw_id": f"{region_code}_{info['svc_code']}_{info['number']}",
                "number": info["number"],
                "operator": info["operator"],
                "dirs_map": dirs_map,
                "merge_target": merge_target,
            })

    return extracted


# ==============================================================================
# ADAPTIVE FULL-POWER TNDS FTP DISCOVERY & CURL DOWNLOADER
# ==============================================================================

class AdaptiveConcurrencyController:
    """
    Dynamically controls concurrent FTP download streams:
    - Starts at `max_slots` (default 6) for maximum aggregate bandwidth.
    - If the FTP server rejects a stream due to connection limits (e.g. 421 /
      too many concurrent users), steps down the ceiling by 1 (debounced so a
      simultaneous burst only steps down once) down to `min_slots` (1), and
      applies a brief cooldown before queued streams acquire a slot.
    """

    def __init__(self, max_slots=6, min_slots=1):
        self._lock = threading.Lock()
        self._cond = threading.Condition(self._lock)
        self._limit = max(min_slots, max_slots)
        self._min_slots = min_slots
        self._active = 0
        self._cooldown_until = 0.0
        self._last_scale_at = 0.0

    @property
    def current_limit(self):
        with self._lock:
            return self._limit

    def acquire(self):
        with self._cond:
            while True:
                now = time.monotonic()
                if now < self._cooldown_until:
                    self._cond.wait(timeout=max(0.1, self._cooldown_until - now))
                    continue
                if self._active < self._limit:
                    self._active += 1
                    return self._active, self._limit
                self._cond.wait(timeout=0.5)

    def release(self):
        with self._cond:
            if self._active > 0:
                self._active -= 1
            self._cond.notify_all()

    def scale_down(self):
        with self._cond:
            now = time.monotonic()
            old = self._limit
            # Debounce simultaneous 421 hits from the same wave so we drop 1 slot at a time
            if (now - self._last_scale_at) >= 3.0 and self._limit > self._min_slots:
                self._limit -= 1
                self._last_scale_at = now
            self._cooldown_until = max(self._cooldown_until, now + 4.0)
            self._cond.notify_all()
            return old, self._limit


def discover_tnds_region_files():
    """
    List available regional zip files on TNDS FTP and query their byte sizes
    so we can schedule largest archives first (LPT) for minimal total wall time.
    Returns list of tuples: [(region_code, remote_path, size_bytes), ...].
    """
    found = {}
    sizes = {}
    search_dirs = ["", "TNDSV2.5", "TXC2.5", "TNDS", "TXC2.1"]
    target_set = {f"{c}.ZIP": c for c in TNDS_REGION_CODES}

    ftp = None
    try:
        log(f"Listing TNDS FTP archives & sizes on {TNDS_HOST} ...")
        ftp = ftplib.FTP()
        ftp.connect(TNDS_HOST, 21, timeout=30)
        ftp.login(TNDS_USER, TNDS_PASS)
        ftp.set_pasv(True)
        try:
            ftp.voidcmd("TYPE I")
        except Exception:
            pass

        for sdir in search_dirs:
            try:
                entries = ftp.nlst(sdir) if sdir else ftp.nlst()
            except Exception:
                continue
            for entry in entries:
                base = entry.rstrip("/").rsplit("/", 1)[-1].upper()
                if base in target_set:
                    code = target_set[base]
                    if code not in found:
                        found[code] = entry
                        try:
                            sz = ftp.size(entry)
                            if sz and sz > 0:
                                sizes[code] = int(sz)
                        except Exception:
                            pass
            if len(found) >= 5:
                break
    except Exception as exc:
        log(f"Warning: TNDS FTP directory listing failed ({exc}); falling back to default root filenames.")
    finally:
        if ftp is not None:
            try:
                ftp.quit()
            except Exception:
                try:
                    ftp.close()
                except Exception:
                    pass

    if not found:
        found = {c: f"{c}.zip" for c in TNDS_REGION_CODES}

    # LPT Scheduling: sort largest archives first so big regions overlap fully from t=0
    rank_fallback = {c: i for i, c in enumerate(TNDS_REGION_CODES)}
    ordered = sorted(
        [(code, path, sizes.get(code, 0)) for code, path in found.items()],
        key=lambda item: (-item[2], rank_fallback.get(item[0], 99)),
    )
    total_mb = sum(sz for _, _, sz in ordered) / (1024 * 1024)
    if total_mb > 0:
        summary_str = ", ".join(f"{c}({sz / (1024 * 1024):.0f}MB)" for c, _, sz in ordered)
        log(f"Resolved {len(ordered)} TNDS archives (~{total_mb:.0f} MB total, largest-first): {summary_str}")
    else:
        log(f"Resolved {len(ordered)} TNDS regional archives: {[c for c, _, _ in ordered]}")
    return ordered


def _curl_config_escape(value):
    return str(value).replace("\\", "\\\\").replace('"', '\\"')


def _is_ftp_concurrency_error(returncode, err_text, bytes_gained):
    """
    Detect whether a curl FTP failure indicates a concurrent-connection limit
    or login throttling on the FTP server (as opposed to a normal mid-file drop).
    """
    if bytes_gained > 256 * 1024:
        return False
    low = (err_text or "").lower()
    limit_keywords = (
        "421",
        "too many",
        "maximum",
        "max connections",
        "max users",
        "limit",
        "already connected",
        "try again later",
        "530",
        "weird server reply",
        "couldn't connect",
        "failed to connect",
    )
    if any(k in low for k in limit_keywords):
        return True
    if returncode in (7, 8, 9, 10, 11, 13, 14, 15, 67):
        return True
    return False


def download_tnds_archive_curl(
    region_code,
    remote_path,
    expected_size,
    limiter,
    pipeline_start,
    launch_stagger_sec=0.0,
):
    """
    Download a single TNDS regional archive via system `curl` with:
    - Adaptive concurrency slot acquisition (auto-scales down on FTP 421)
    - TCP keepalive every 20s (prevents Azure/GitHub NAT 4-min idle drops)
    - No artificial 5-min cutoff (--max-time 1200) + 45s stall detection
    - Automatic resume (-C -) on transient disconnects (up to 8 attempts)
    - Credentials passed securely via stdin (-K -)
    """
    if launch_stagger_sec > 0:
        time.sleep(launch_stagger_sec)

    local_zip = Path(f"tnds_{region_code}.zip")
    clean_remote = remote_path.lstrip("/")
    quoted_remote = urllib.parse.quote(clean_remote, safe="/")
    ftp_url = f"ftp://{TNDS_HOST}/{quoted_remote}"
    cfg_input = f'user = "{_curl_config_escape(TNDS_USER)}:{_curl_config_escape(TNDS_PASS)}"\n'

    t_start = time.monotonic()
    use_resume = False
    max_attempts = 8

    for attempt in range(1, max_attempts + 1):
        elapsed = time.monotonic() - pipeline_start
        if attempt == 1 and elapsed >= TIME_BUDGET_SECS:
            log(f"TNDS {region_code}: skipped starting download (time budget {elapsed:.0f}s reached)")
            return None

        active_now, limit_now = limiter.acquire()
        need_backoff = 0
        try:
            if not use_resume:
                local_zip.unlink(missing_ok=True)

            before_bytes = local_zip.stat().st_size if local_zip.exists() else 0
            can_resume = use_resume and before_bytes > 0
            cmd = [
                "curl",
                "--silent",
                "--show-error",
                "--fail",
                "--ftp-pasv",
                "--disable-epsv",
                "--keepalive-time", "20",
                "--connect-timeout", "30",
                "--speed-limit", "2048",
                "--speed-time", "45",
                "--max-time", "1200",
                "-K", "-",
                "-o", str(local_zip),
            ]
            if can_resume:
                cmd.extend(["-C", "-"])
            cmd.append(ftp_url)

            action = f"resuming from {before_bytes / (1024 * 1024):.1f} MB" if can_resume else "downloading"
            log(
                f"TNDS {region_code}: {action} {clean_remote} "
                f"(attempt {attempt}/{max_attempts}, active {active_now}/{limit_now}) ..."
            )

            res = subprocess.run(
                cmd,
                input=cfg_input,
                text=True,
                capture_output=True,
                timeout=1230,
            )
            after_bytes = local_zip.stat().st_size if local_zip.exists() else 0
            gained = max(0, after_bytes - before_bytes)

            if res.returncode == 0 and after_bytes > 100:
                if zipfile.is_zipfile(local_zip):
                    mb = after_bytes / (1024 * 1024)
                    dt = time.monotonic() - t_start
                    speed = mb / max(0.1, dt)
                    log(f"TNDS {region_code}: downloaded {mb:.1f} MB in {dt:.1f}s ({speed:.2f} MB/s)")
                    return local_zip
                log(
                    f"Warning: TNDS {region_code} failed zip integrity check on attempt {attempt}; retrying fresh."
                )
                use_resume = False
                need_backoff = 3
            else:
                err_lines = [ln.strip() for ln in (res.stderr or "").splitlines() if ln.strip()]
                short_err = err_lines[-1] if err_lines else f"curl exit code {res.returncode}"
                if TNDS_PASS:
                    short_err = short_err.replace(TNDS_PASS, "***")
                log(f"Warning: TNDS {region_code} attempt {attempt} failed: {short_err}")

                if _is_ftp_concurrency_error(res.returncode, short_err, gained):
                    old_l, new_l = limiter.scale_down()
                    if new_l < old_l:
                        log(
                            f"Adaptive FTP throttle: server rejected stream -> "
                            f"reduced max parallel downloads {old_l} -> {new_l}"
                        )
                    need_backoff = min(15, 3 * attempt)
                else:
                    need_backoff = min(10, 2 * attempt)

                # curl 33/36 = server rejected byte-range resume -> retry clean
                if res.returncode in (33, 36):
                    use_resume = False
                elif after_bytes > 0:
                    use_resume = True
        except subprocess.TimeoutExpired:
            log(f"Warning: TNDS {region_code} attempt {attempt} timed out after 1230s")
            use_resume = local_zip.exists() and local_zip.stat().st_size > 0
            need_backoff = 3
        except Exception as exc:
            log(f"Warning: TNDS {region_code} attempt {attempt} error: {exc}")
            use_resume = False
            need_backoff = 3
        finally:
            limiter.release()

        if attempt < max_attempts and need_backoff > 0:
            time.sleep(need_backoff)

    local_zip.unlink(missing_ok=True)
    return None


def merge_tnds_backfill(
    pipeline_start,
    today,
    today_str,
    date_objs,
    bods_line_stops,
    stops_list,
    stop_id_to_idx,
    used_clean_ids,
    route_summaries,
    prefix_index_records,
    p2p_collector,
    naptan_stops,
    written_routes_by_line=None,
):
    if not TNDS_USER or not TNDS_PASS:
        log("TNDS_USER / TNDS_PASS not configured; skipping TNDS backfill.")
        return 0, 0, 0, [], []

    bank_hol_tags_by_region = fetch_uk_bank_holidays(date_objs)
    target_regions = discover_tnds_region_files()

    if not target_regions:
        return 0, 0, 0, [], []

    tnds_written = 0
    tnds_variants = 0
    tnds_joint_merged = 0
    completed_regions = []
    failed_regions = []

    limiter = AdaptiveConcurrencyController(max_slots=TNDS_MAX_WORKERS, min_slots=1)
    log(
        f"Starting adaptive multi-stream TNDS backfill for {len(target_regions)} regions "
        f"(initial max {TNDS_MAX_WORKERS} parallel streams; auto-scales down on FTP limits) ..."
    )

    with ThreadPoolExecutor(max_workers=TNDS_MAX_WORKERS) as pool:
        future_to_region = {}
        for idx_r, (rc, rp, sz) in enumerate(target_regions):
            # Mild 0.8s stagger for initial wave so 6 FTP handshakes don't collide at t=0
            stagger = (idx_r * 0.8) if idx_r < TNDS_MAX_WORKERS else 0.0
            fut = pool.submit(
                download_tnds_archive_curl,
                rc,
                rp,
                sz,
                limiter,
                pipeline_start,
                stagger,
            )
            future_to_region[fut] = rc

        # Process each archive IMMEDIATELY as it finishes downloading (zero head-of-line blocking)
        for fut in as_completed(future_to_region):
            region_code = future_to_region[fut]
            local_zip = None
            try:
                local_zip = fut.result()
            except Exception as exc:
                log(f"Warning: TNDS {region_code} download worker raised error: {exc}")

            if not local_zip or not local_zip.exists():
                failed_regions.append(region_code)
                continue

            reg_routes = 0
            reg_joint = 0
            skipped_fast = 0
            parsed_xml = 0
            t_reg = time.monotonic()
            region_ok = False
            try:
                with zipfile.ZipFile(local_zip, "r") as zf:
                    xml_names = [n for n in zf.namelist() if n.lower().endswith(".xml")]
                    total_xml = len(xml_names)
                    for idx_x, xname in enumerate(xml_names, 1):
                        try:
                            xml_bytes = zf.read(xname)
                        except Exception:
                            continue
                        if not fast_prescreen_tnds_xml(xml_bytes, bods_line_stops, written_routes_by_line):
                            skipped_fast += 1
                            continue
                        parsed_xml += 1
                        extracted = parse_tnds_xml_bytes(
                            xml_bytes,
                            region_code,
                            today,
                            date_objs,
                            bank_hol_tags_by_region,
                            bods_line_stops,
                            stops_list,
                            stop_id_to_idx,
                            naptan_stops,
                            written_routes_by_line=written_routes_by_line,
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
                            merge_target = rinfo.get("merge_target")
                            if merge_target is not None:
                                merged_ok = merge_into_existing_route_artifact(
                                    merge_target,
                                    rinfo["operator"],
                                    main_dirs,
                                    var_dirs,
                                    route_summaries,
                                    p2p_collector,
                                    stop_id_to_idx,
                                    bods_line_stops,
                                )
                                if merged_ok:
                                    tnds_joint_merged += 1
                                    reg_joint += 1
                                continue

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
                                stop_id_to_idx=stop_id_to_idx,
                                p2p_collector=p2p_collector,
                                written_routes_by_line=written_routes_by_line,
                            )
                            if ok:
                                tnds_written += 1
                                tnds_variants += len(var_dirs)
                                reg_routes += 1
                        if idx_x % 1500 == 0:
                            log(
                                f"  TNDS {region_code}: {idx_x}/{total_xml} XMLs "
                                f"(fast-skipped {skipped_fast}, parsed {parsed_xml}, +{reg_routes} routes, +{reg_joint} joint-merged)"
                            )
                region_ok = True
            except Exception as exc:
                log(f"Warning: Failed reading TNDS {region_code} archive: {exc}")
            finally:
                local_zip.unlink(missing_ok=True)
                gc.collect()

            if region_ok:
                completed_regions.append(region_code)
            else:
                failed_regions.append(region_code)

            log(
                f"TNDS {region_code}: {skipped_fast + parsed_xml} XMLs "
                f"(fast-skipped {skipped_fast}, parsed {parsed_xml}) -> "
                f"added +{reg_routes} routes, joint-merged +{reg_joint} ({time.monotonic() - t_reg:.1f}s) "
                f"[{len(completed_regions)}/{len(target_regions)} regions done, "
                f"stream limit={limiter.current_limit}]"
            )

    completed_regions.sort()
    failed_regions.sort()
    log(
        f"TNDS summary: completed {len(completed_regions)}/{len(target_regions)} regions "
        f"({completed_regions}), failed/skipped: {failed_regions}, "
        f"added +{tnds_written:,}, joint-merged +{tnds_joint_merged:,}, "
        f"final parallel stream limit: {limiter.current_limit}"
    )

    gc.collect()
    return tnds_written, tnds_variants, tnds_joint_merged, completed_regions, failed_regions


# ==============================================================================
# MAIN PIPELINE: BODS GTFS -> TNDS BACKFILL -> P2P TILES -> STATIC JSON OUTPUTS
# ==============================================================================

def main():
    try:
        sys.stdout.reconfigure(line_buffering=True)
    except Exception:
        pass

    t_all = time.monotonic()
    ROUTES_DIR.mkdir(parents=True, exist_ok=True)

    today, today_str, date_to_bit, date_list, date_objs, iso_dates_by_dow = get_next_7_uk_dates()
    log(f"Building 7-day UK schedule starting {today_str} ({iso_dates_by_dow})")

    naptan_stops = download_naptan_stops()
    naptan_indexed_count = len(naptan_stops)

    zip_path = Path("bods_gtfs.zip")
    download_bods_gtfs(zip_path)

    stops_list = []       # idx -> (stop_id, name, ind, lat, lng)
    stop_id_to_idx = {}   # stop_id -> idx
    routes_meta = {}
    trips_keep = {}
    trip_packed_stops = defaultdict(lambda: array("Q"))

    with zipfile.ZipFile(zip_path, "r") as zf:
        znames = set(zf.namelist())

        # 1. Agencies (names + NOC codes)
        agencies = {}
        agency_nocs = {}
        if "agency.txt" in znames:
            with zf.open("agency.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    aid = (row.get("agency_id") or "").strip()
                    if not aid:
                        continue
                    agencies[aid] = (row.get("agency_name") or "UK Bus").strip()
                    noc_set = set()
                    for col in ("agency_noc", "agency_id"):
                        v = (row.get(col) or "").strip().upper()
                        # UK NOC codes are typically 2-6 uppercase alphanumeric chars (e.g. SCEM, GNW, VBUS)
                        if v and not v.isdigit() and 2 <= len(v) <= 8:
                            noc_set.add(v)
                    agency_nocs[aid] = noc_set

        # 2. Stops (enriched with authoritative DfT NaPTAN WGS84 coordinates & indicators)
        bods_naptan_matched = 0
        bods_coords_corrected = 0
        with zf.open("stops.txt") as f:
            reader = csv.reader(io.TextIOWrapper(f, encoding="utf-8-sig"))
            header = next(reader, [])
            col_map = {h.strip(): i for i, h in enumerate(header)}
            i_sid = col_map.get("stop_id", -1)
            i_name = col_map.get("stop_name", -1)
            i_lat = col_map.get("stop_lat", -1)
            i_lng = col_map.get("stop_lon", -1)
            i_plat = col_map.get("platform_code", -1)
            i_code = col_map.get("stop_code", -1)

            if i_sid >= 0:
                for row in reader:
                    rlen = len(row)
                    if rlen <= i_sid:
                        continue
                    sid = row[i_sid].strip()
                    if not sid:
                        continue

                    gtfs_lat = gtfs_lng = None
                    if i_lat >= 0 and i_lng >= 0 and rlen > max(i_lat, i_lng):
                        try:
                            gtfs_lat = round(float(row[i_lat]), 6)
                            gtfs_lng = round(float(row[i_lng]), 6)
                        except Exception:
                            gtfs_lat = gtfs_lng = None

                    name = row[i_name].strip() if (i_name >= 0 and rlen > i_name) else ""
                    platform_code = row[i_plat].strip() if (i_plat >= 0 and rlen > i_plat) else ""
                    stop_code = row[i_code].strip() if (i_code >= 0 and rlen > i_code) else ""

                    lat, lng = gtfs_lat, gtfs_lng
                    indicator = platform_code

                    naptan_record = naptan_stops.get(sid.upper())
                    if naptan_record is not None:
                        naptan_name, naptan_indicator, naptan_lat, naptan_lng = naptan_record
                        bods_naptan_matched += 1
                        if (
                            gtfs_lat is not None
                            and gtfs_lng is not None
                            and compute_distance_meters(gtfs_lat, gtfs_lng, naptan_lat, naptan_lng) > 5.0
                        ):
                            bods_coords_corrected += 1
                        lat, lng = naptan_lat, naptan_lng
                        if not name:
                            name = naptan_name
                        if not indicator and naptan_indicator:
                            indicator = naptan_indicator

                    if not indicator:
                        indicator = stop_code

                    if lat is None or lng is None:
                        continue

                    idx = len(stops_list)
                    stops_list.append((sid, name or sid, indicator[:24], lat, lng))
                    stop_id_to_idx[sid] = idx
        match_pct = (bods_naptan_matched / len(stops_list) * 100.0) if stops_list else 0.0
        log(
            f"Loaded {len(stops_list):,} BODS stops "
            f"(NaPTAN matched {bods_naptan_matched:,} / {match_pct:.1f}%, "
            f"corrected >5m shift on {bods_coords_corrected:,} stops)"
        )

        # 3. 7-day active service bitmasks from calendar.txt + calendar_dates.txt
        # Also track regular (pre-Bank-Holiday) weekday bitmasks so Bank Holiday / school-holiday
        # weeks (e.g. New Year's Day) don't disable fast TNDS pre-screening across all of England.
        active_services = defaultdict(int)
        regular_services = defaultdict(int)
        reg_win_start = (today - datetime.timedelta(days=30)).strftime("%Y%m%d")
        reg_win_end = (today + datetime.timedelta(days=30)).strftime("%Y%m%d")
        dow_cols = ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]
        if "calendar.txt" in znames:
            with zf.open("calendar.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    svc_id = row.get("service_id", "")
                    s_date = (row.get("start_date") or "").strip()
                    e_date = (row.get("end_date") or "").strip()
                    if not svc_id or not s_date or not e_date:
                        continue
                    mask = 0
                    for d_str, py_wd, bit in date_list:
                        if s_date <= d_str <= e_date and row.get(dow_cols[py_wd]) == "1":
                            mask |= bit
                    if mask:
                        active_services[svc_id] |= mask
                    if e_date >= reg_win_start and s_date <= reg_win_end:
                        reg_mask = 0
                        for py_wd in range(7):
                            if row.get(dow_cols[py_wd]) == "1":
                                reg_mask |= (1 << py_wd)
                        if reg_mask:
                            regular_services[svc_id] |= reg_mask

        if "calendar_dates.txt" in znames:
            with zf.open("calendar_dates.txt") as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    d_str = (row.get("date") or "").strip()
                    bit = date_to_bit.get(d_str)
                    if not bit:
                        continue
                    svc_id = row.get("service_id", "")
                    exc_type = (row.get("exception_type") or "").strip()
                    if exc_type == "1":
                        active_services[svc_id] |= bit
                        regular_services[svc_id] |= bit
                    elif exc_type == "2":
                        if svc_id in active_services:
                            active_services[svc_id] &= ~bit

        active_services = {k: v for k, v in active_services.items() if v}
        log(f"Computed 7-day masks for {len(active_services):,} active BODS service calendars")

        # 4. Routes
        with zf.open("routes.txt") as f:
            for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                num = (row.get("route_short_name") or "").strip()
                if not num:
                    continue
                aid = (row.get("agency_id") or "").strip()
                routes_meta[row["route_id"]] = {
                    "route_id": row["route_id"],
                    "number": num,
                    "operator": agencies.get(aid, "UK Bus"),
                    "nocs": set(agency_nocs.get(aid, ())),
                    "regular_dow_mask": 0,
                }
        log(f"Loaded {len(routes_meta):,} raw BODS routes")

        # 5. Trips (fast csv.reader column-index mode; keeps inactive special routes & variants)
        raw_trips = []
        active_pattern_keys = set()

        with zf.open("trips.txt") as f:
            reader = csv.reader(io.TextIOWrapper(f, encoding="utf-8-sig"))
            header = next(reader, [])
            col_map = {h.strip(): i for i, h in enumerate(header)}
            i_rid = col_map.get("route_id", -1)
            i_tid = col_map.get("trip_id", -1)
            i_svc = col_map.get("service_id", -1)
            i_dir = col_map.get("direction_id", -1)
            i_hs = col_map.get("trip_headsign", -1)
            i_shape = col_map.get("shape_id", -1)

            if i_rid >= 0 and i_tid >= 0:
                max_req = max(i_rid, i_tid)
                for row in reader:
                    rlen = len(row)
                    if rlen <= max_req:
                        continue
                    rid = row[i_rid]
                    meta_r = routes_meta.get(rid)
                    if meta_r is None:
                        continue
                    tid = row[i_tid]
                    if not tid:
                        continue
                    d_id = 1 if (i_dir >= 0 and rlen > i_dir and row[i_dir].strip() == "1") else 0
                    svc_id = row[i_svc] if (i_svc >= 0 and rlen > i_svc) else ""
                    mask = active_services.get(svc_id, 0)
                    reg_m = regular_services.get(svc_id, 0) | mask
                    if reg_m:
                        meta_r["regular_dow_mask"] |= reg_m
                    headsign = row[i_hs].strip() if (i_hs >= 0 and rlen > i_hs) else ""
                    shape_id = row[i_shape].strip() if (i_shape >= 0 and rlen > i_shape) else ""
                    pat_sig = shape_id or headsign.lower()
                    if mask:
                        active_pattern_keys.add((rid, d_id, pat_sig))
                        raw_trips.append((tid, rid, d_id, mask, headsign, pat_sig))
                    else:
                        raw_trips.append((tid, rid, d_id, 0, headsign, pat_sig))

        del active_services
        del regular_services
        inactive_patterns_kept = set()
        inactive_count_by_rd = defaultdict(int)
        for tid, rid, d_id, mask, headsign, pat_sig in raw_trips:
            if mask:
                trips_keep[tid] = (rid, d_id, mask, headsign)
            else:
                pat_key = (rid, d_id, pat_sig)
                if (
                    pat_key not in active_pattern_keys
                    and pat_key not in inactive_patterns_kept
                    and inactive_count_by_rd[(rid, d_id)] < 5
                ):
                    inactive_patterns_kept.add(pat_key)
                    inactive_count_by_rd[(rid, d_id)] += 1
                    trips_keep[tid] = (rid, d_id, 0, headsign)

        del raw_trips
        del active_pattern_keys
        del inactive_patterns_kept
        del inactive_count_by_rd
        log(f"Selected {len(trips_keep):,} BODS trips for full stop-time extraction")

        # 6. Stream stop_times.txt line-by-line via fast csv.reader into C uint64 arrays
        t_st = time.monotonic()
        with zf.open("stop_times.txt") as f:
            reader = csv.reader(io.TextIOWrapper(f, encoding="utf-8-sig"))
            header = next(reader, [])
            col_map = {h.strip(): i for i, h in enumerate(header)}
            i_tid = col_map.get("trip_id", -1)
            i_sid = col_map.get("stop_id", -1)
            i_seq = col_map.get("stop_sequence", -1)
            i_dep = col_map.get("departure_time", -1)
            i_arr = col_map.get("arrival_time", -1)

            if i_tid >= 0 and i_sid >= 0:
                max_req = max(i_tid, i_sid)
                row_count = 0
                for row in reader:
                    row_count += 1
                    rlen = len(row)
                    if rlen <= max_req:
                        continue
                    tid = row[i_tid]
                    if tid not in trips_keep:
                        continue
                    s_idx = stop_id_to_idx.get(row[i_sid])
                    if s_idx is None:
                        continue
                    if i_seq >= 0 and rlen > i_seq:
                        try:
                            seq = int(row[i_seq])
                            if seq < 0:
                                seq = 0
                            elif seq > 16777215:
                                seq = 16777215
                        except Exception:
                            seq = 0
                    else:
                        seq = 0

                    t_str = ""
                    if i_dep >= 0 and rlen > i_dep and row[i_dep]:
                        t_str = row[i_dep]
                    elif i_arr >= 0 and rlen > i_arr and row[i_arr]:
                        t_str = row[i_arr]

                    dep_val = DEP_NONE
                    if len(t_str) >= 5 and t_str[2] == ":":
                        try:
                            dm = int(t_str[0:2]) * 60 + int(t_str[3:5])
                            if 0 <= dm < DEP_NONE:
                                dep_val = dm
                        except Exception:
                            dm = parse_time_to_mins(t_str)
                            if dm is not None:
                                dep_val = dm
                    elif t_str:
                        dm = parse_time_to_mins(t_str)
                        if dm is not None:
                            dep_val = dm

                    trip_packed_stops[tid].append((seq << 40) | (s_idx << 16) | dep_val)
                log(
                    f"Scanned {row_count:,} stop_times rows -> {len(trip_packed_stops):,} BODS trips "
                    f"({time.monotonic() - t_st:.1f}s)"
                )

    zip_path.unlink(missing_ok=True)

    # 7. Group BODS trips into (route_id -> dir_id -> stop_seq_tuple)
    t_grp = time.monotonic()
    routes_patterns = defaultdict(lambda: defaultdict(dict))
    for tid, packed_arr in trip_packed_stops.items():
        if len(packed_arr) < 2:
            continue
        items = sorted(packed_arr)
        seq_indices = []
        times_list = []
        for val in items:
            s_idx = (val >> 16) & 0xFFFFFF
            dep_val = val & 0xFFFF
            if not seq_indices or seq_indices[-1] != s_idx:
                seq_indices.append(s_idx)
                times_list.append(dep_val)
        if len(seq_indices) < 2:
            continue
        times_list = fill_missing_times(times_list)

        rid, d_id, mask, headsign = trips_keep[tid]
        seq_tuple = tuple(seq_indices)
        pmap = routes_patterns[rid][d_id]
        if seq_tuple not in pmap:
            pmap[seq_tuple] = {"headsign": headsign, "trips": [], "runs": 0}
        elif not pmap[seq_tuple]["headsign"] and headsign:
            pmap[seq_tuple]["headsign"] = headsign
        pmap[seq_tuple]["trips"].append((times_list, mask))
        pmap[seq_tuple]["runs"] += count_mask_days(mask)

    del trip_packed_stops
    del trips_keep
    gc.collect()
    log(f"Grouped {len(routes_patterns):,} BODS routes into corridor patterns ({time.monotonic() - t_grp:.1f}s)")

    # 7b. Merge joint-operator & duplicate BODS GTFS route_ids sharing the same line & corridor
    t_jm = time.monotonic()
    routes_patterns, routes_meta, bods_joint_merged = merge_joint_operator_bods_routes(
        routes_patterns, routes_meta, stops_list
    )
    log(
        f"Merged {bods_joint_merged:,} joint-operator / duplicate BODS route entries -> "
        f"{len(routes_patterns):,} unified BODS routes ({time.monotonic() - t_jm:.1f}s)"
    )

    # 8. Write BODS route JSONs + build BODS deduplication index & O(1) P2P collector
    used_clean_ids = set()
    route_summaries = []
    prefix_index_records = []
    bods_line_stops = defaultdict(set)
    written_routes_by_line = defaultdict(list)
    p2p_collector = {}

    bods_written = 0
    bods_variants = 0
    t_wr = time.monotonic()

    for rid, dirs_map in routes_patterns.items():
        meta = routes_meta[rid]
        if len(dirs_map) == 1:
            only_key = next(iter(dirs_map))
            d0, d1 = split_undirected_patterns(dirs_map[only_key], stops_list)
            if d0 and d1:
                dirs_map = {0: d0, 1: d1}

        main_dirs = []
        var_dirs = []

        for d_id in sorted(dirs_map.keys()):
            pmap = dirs_map[d_id]
            if not pmap:
                continue
            m_dir, v_dirs = cluster_direction_patterns(d_id, pmap, stops_list)
            if m_dir:
                main_dirs.append(m_dir)
            var_dirs.extend(v_dirs)

        var_dirs.sort(key=lambda d: (d["dirId"], -d.get("weeklyRuns", 0)))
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
            stop_id_to_idx=stop_id_to_idx,
            p2p_collector=p2p_collector,
            written_routes_by_line=written_routes_by_line,
            regular_dow_mask=meta.get("regular_dow_mask", 0),
            operator_nocs=meta.get("nocs"),
        )
        if ok:
            bods_written += 1
            bods_variants += len(var_dirs)

    del routes_patterns
    del routes_meta
    gc.collect()
    log(
        f"Wrote {bods_written:,} BODS routes (+{bods_variants:,} detour variants) "
        f"in {time.monotonic() - t_wr:.1f}s"
    )

    # 9. Merge missing GB routes (incl. Vision Bus 925, Scotland, Wales, London) from TNDS FTP
    tnds_written, tnds_variants, tnds_joint_merged, tnds_done, tnds_failed = merge_tnds_backfill(
        t_all,
        today,
        today_str,
        date_objs,
        bods_line_stops,
        stops_list,
        stop_id_to_idx,
        used_clean_ids,
        route_summaries,
        prefix_index_records,
        p2p_collector,
        naptan_stops,
        written_routes_by_line=written_routes_by_line,
    )
    del written_routes_by_line
    del naptan_stops
    gc.collect()

    total_written = bods_written + tnds_written
    total_variants = bods_variants + tnds_variants

    # 10. Export UK-wide P2P Spatial Tiles (_site/data/p2p/) for Journey Planner
    p2p_tiles_count, p2p_dirs_count = write_p2p_tiles(p2p_collector, stops_list, today_str)
    del p2p_collector
    gc.collect()

    # 11. Pre-sort Routes Summary on server, then write Prefix Index, Routes Summary & Metadata JSONs
    route_summaries.sort(key=natural_route_sort_key)

    with open(OUT_DIR / "prefix_index.json", "w", encoding="utf-8") as f:
        json.dump(prefix_index_records, f, ensure_ascii=False, separators=(",", ":"))

    with open(OUT_DIR / "routes_summary.json", "w", encoding="utf-8") as f:
        json.dump(route_summaries, f, ensure_ascii=False, separators=(",", ":"))

    meta_out = {
        "generatedDate": today_str,
        "isoDatesByDow": iso_dates_by_dow,
        "feedScope": FEED_SCOPE,
        "bodsRoutes": bods_written,
        "bodsJointMerged": bods_joint_merged,
        "tndsRoutes": tnds_written,
        "tndsJointMerged": tnds_joint_merged,
        "tndsRegionsCompleted": tnds_done,
        "tndsRegionsFailed": tnds_failed,
        "totalRoutes": total_written,
        "variantsCount": total_variants,
        "p2pTiles": p2p_tiles_count,
        "p2pRouteDirs": p2p_dirs_count,
        "naptanStopsIndexed": naptan_indexed_count,
        "bodsNaptanMatched": bods_naptan_matched,
        "bodsCoordsCorrected": bods_coords_corrected,
    }
    with open(OUT_DIR / "meta.json", "w", encoding="utf-8") as f:
        json.dump(meta_out, f, ensure_ascii=False, separators=(",", ":"))

    log(
        f"DONE in {time.monotonic() - t_all:.1f}s! Total {total_written:,} routes "
        f"(BODS: {bods_written:,} [joint-merged {bods_joint_merged:,}], "
        f"TNDS backfill: +{tnds_written:,} [joint-merged +{tnds_joint_merged:,}] across {len(tnds_done)}/11 regions; "
        f"+{total_variants:,} special detour variants), {p2p_tiles_count:,} P2P spatial tiles, "
        f"{len(prefix_index_records):,} prefix records."
    )


if __name__ == "__main__":
    main()
