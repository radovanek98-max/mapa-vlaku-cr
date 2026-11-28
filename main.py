import math
import csv
import os
import re
import time
import urllib.parse
import zipfile
from datetime import datetime, timedelta
from typing import Dict, List, Optional
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup
from fastapi import FastAPI, HTTPException, Response
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse
from google.transit import gtfs_realtime_pb2

app = FastAPI(title="Mapa zpoždění vlaků ČR – MÁV Vonatinfó styl")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"],
)

GTFS_ZIP_URL = "https://motis.obehy.cz/get-feeds/cz-czptt-gtfs.zip"
GTFS_RT_URL = "https://motis.obehy.cz/get-feeds/cz-czptt-gtfs-rt.pb"
CD_ALERTS_URL = "https://cd.cz"
DATA_DIR = "gtfs_data"
PRAGUE_TZ = ZoneInfo("Europe/Prague")

stops: Dict[str, dict] = {}
all_stops: Dict[str, dict] = {}
child_to_parent: Dict[str, str] = {}
stop_platform_code: Dict[str, str] = {}
routes: Dict[str, dict] = {}
agencies: Dict[str, str] = {}
trips: Dict[str, dict] = {}
shapes_by_id: Dict[str, List[List[float]]] = {}
active_services_today: set = set()
stop_times_by_trip: Dict[str, List[dict]] = {}
stop_times_by_stop: Dict[str, List[dict]] = {}

live_cache = {
    "timestamp": 0,
    "trains": [],
    "delays_by_trip": {},
    "alerts": [],
    "stats": {"vehicles": 0, "trip_updates": 0, "matched": 0, "delayed": 0, "alerts": 0},
}
cd_web_alerts_cache = {"timestamp": 0, "items": []}
razeni_cache: Dict[str, dict] = {}
learned_train_names: Dict[str, str] = {}

KNOWN_TRAIN_NAMES = [
    (r"^SC\s*5\d\d$", "Pendolino"),
    (r"^rj\s*(7\d|25\d|37\d)$", "Vindobona / Railjet"),
    (r"^EC\s*17[0-9]$", "Hungaria / Berliner"),
    (r"^EC\s*27[0-9]$", "Metropolitan"),
    (r"^EC\s*28[0-9]$", "Metropolitan Slovenská strela"),
    (r"^EC\s*11[0-9]$", "Silesia / Cracovia"),
    (r"^EC\s*10[0-9]$", "Sobieski / Polonia / Porta Moravica"),
    (r"^Ex\s*12[0-9]$", "Valašský expres"),
    (r"^Ex\s*14[0-9]$", "Ostravan"),
    (r"^Ex\s*35[0-9]$", "Západní expres / Bavorský expres"),
    (r"^Ex\s*53[0-9]$", "Jižní expres"),
    (r"^R\s*88[0-9]$", "Slovácký expres"),
    (r"^R\s*86[0-9]$", "Svitava"),
    (r"^R\s*84[0-9]$", "Bouzov"),
    (r"^R\s*92[0-9]$", "Krakonoš"),
    (r"^R\s*94[0-9]$", "Hradečan"),
    (r"^R\s*97[0-9]$", "Vysočina"),
    (r"^R\s*6[0-9]{2}$", "Krušnohor"),
    (r"^R\s*7[0-9]{2}$", "Berounka / Lužnice"),
]
def norm_id(val: str) -> str:
    if not val:
        return ""
    return urllib.parse.unquote(val)


def extract_platform_from_stop(stop_id: str) -> str:
    if not stop_id:
        return ""
    s_id = norm_id(stop_id)
    low = s_id.lower()
    if "unspecified" in low or "ecified" in low or low.endswith("/odlned"):
        return ""
    if s_id in stop_platform_code and stop_platform_code[s_id]:
        val = stop_platform_code[s_id]
        if "unspecified" not in val.lower() and not val.lower().startswith("odl"):
            return val
    st = all_stops.get(s_id)
    if st:
        pc = (st.get("platform_code") or "")
        if pc and "unspecified" not in pc.lower() and not pc.lower().startswith("odl"):
            return pc
        m_name = re.search(r"\(([^)]+)\)$", st.get("name", ""))
        if m_name and len(m_name.group(1)) <= 8 and any(c.isdigit() for c in m_name.group(1)):
            return m_name.group(1)
    tail = s_id.split("/")[-1]
    if any(c.isdigit() for c in tail) and len(tail) <= 8:
        return tail
    return ""


def get_commercial_train_name(short_name: str, route_long_name: str = "") -> str:
    sn_clean = " ".join((short_name or "").split())
    return learned_train_names.get(sn_clean, "")


def parse_gtfs_time_to_seconds(t_str: str) -> Optional[int]:
    if not t_str:
        return None
    parts = t_str.split(":")
    if len(parts) < 2:
        return None
    try:
        h = int(parts[0])
        m = int(parts[1])
        s = int(parts[2]) if len(parts) > 2 else 0
        return h * 3600 + m * 60 + s
    except ValueError:
        return None

def get_active_services_for_date(dt: datetime) -> set:
    ymd = dt.strftime("%Y%m%d")
    weekday_cols = ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]
    today_col = weekday_cols[dt.weekday()]
    active = set()

    cal_path = os.path.join(DATA_DIR, "calendar.txt")
    if os.path.exists(cal_path):
        with open(cal_path, encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                if row.get(today_col) == "1" and row.get("start_date", "") <= ymd <= row.get("end_date", ""):
                    active.add(row["service_id"])

    cal_dates_path = os.path.join(DATA_DIR, "calendar_dates.txt")
    if os.path.exists(cal_dates_path):
        with open(cal_dates_path, encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                if row.get("date") == ymd:
                    exc = row.get("exception_type")
                    sid = row["service_id"]
                    if exc == "1":
                        active.add(sid)
                    elif exc == "2":
                        active.discard(sid)
    return active


def download_and_load_gtfs():
    global active_services_today
    os.makedirs(DATA_DIR, exist_ok=True)
    zip_path = os.path.join(DATA_DIR, "cz-czptt-gtfs.zip")

    if not os.path.exists(zip_path):
        print("Stahuji statický GTFS balík (cca 82 MB)...")
        r = requests.get(GTFS_ZIP_URL, stream=True)
        r.raise_for_status()
        with open(zip_path, "wb") as f:
            for chunk in r.iter_content(chunk_size=8192):
                f.write(chunk)
        print("Staženo. Rozbaluji...")
        with zipfile.ZipFile(zip_path, "r") as z:
            z.extractall(DATA_DIR)

    print("Načítám GTFS data do paměti...")
    now_prg = datetime.now(PRAGUE_TZ)
    active_services_today = get_active_services_for_date(now_prg)

    with open(os.path.join(DATA_DIR, "agency.txt"), encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            agencies[row["agency_id"]] = row["agency_name"]

    with open(os.path.join(DATA_DIR, "routes.txt"), encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            routes[row["route_id"]] = {
                "short_name": row.get("route_short_name", ""),
                "long_name": row.get("route_long_name", ""),
                "agency": agencies.get(row.get("agency_id", ""), "Neznámý dopravce"),
            }

    with open(os.path.join(DATA_DIR, "stops.txt"), encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            s_id = norm_id(row["stop_id"])
            parent = norm_id(row.get("parent_station", ""))
            plat = (row.get("platform_code") or "")

            stop_obj = {
                "id": s_id,
                "name": row["stop_name"],
                "lat": float(row["stop_lat"]),
                "lon": float(row["stop_lon"]),
                "parent_station": parent,
                "platform_code": plat,
            }
            all_stops[s_id] = stop_obj
            if plat:
                stop_platform_code[s_id] = plat

            if parent:
                child_to_parent[s_id] = parent
            else:
                stops[s_id] = {
                    "id": s_id,
                    "name": row["stop_name"],
                    "lat": float(row["stop_lat"]),
                    "lon": float(row["stop_lon"]),
                }

    with open(os.path.join(DATA_DIR, "trips.txt"), encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            t_id = norm_id(row["trip_id"])
            r_info = routes.get(row["route_id"], {})
            short_n = (row.get("trip_short_name") or r_info.get("short_name", ""))
            t_name = get_commercial_train_name(short_n, r_info.get("long_name", ""))
            trips[t_id] = {
                "trip_id": t_id,
                "route_id": row["route_id"],
                "service_id": row.get("service_id", ""),
                "shape_id": norm_id(row.get("shape_id", "")),
                "block_id": norm_id(row.get("block_id", "")),
                "headsign": row.get("trip_headsign", ""),
                "short_name": short_n,
                "train_name": t_name,
                "agency": r_info.get("agency", ""),
            }

    shapes_path = os.path.join(DATA_DIR, "shapes.txt")
    if os.path.exists(shapes_path):
        raw_shapes = {}
        with open(shapes_path, encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                sh_id = norm_id(row["shape_id"])
                raw_shapes.setdefault(sh_id, []).append((
                    int(row["shape_pt_sequence"]),
                    float(row["shape_pt_lat"]),
                    float(row["shape_pt_lon"]),
                ))
        for sh_id, pts in raw_shapes.items():
            pts.sort(key=lambda x: x[0])
            shapes_by_id[sh_id] = [[p[1], p[2]] for p in pts]

    with open(os.path.join(DATA_DIR, "stop_times.txt"), encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            t_id = norm_id(row["trip_id"])
            raw_s_id = norm_id(row["stop_id"])
            main_s_id = child_to_parent.get(raw_s_id, raw_s_id)

            plat = (row.get("platform_code") or "") or extract_platform_from_stop(raw_s_id)
            st_meta = stops.get(main_s_id, all_stops.get(raw_s_id, {}))
            st_name = st_meta.get("name", main_s_id)
            st_lat = st_meta.get("lat")
            st_lon = st_meta.get("lon")

            arr_sec = parse_gtfs_time_to_seconds(row["arrival_time"])
            dep_sec = parse_gtfs_time_to_seconds(row["departure_time"])
            seq = int(row["stop_sequence"])

            item = {
                "stop_id": main_s_id,
                "raw_stop_id": raw_s_id,
                "stop_name": st_name,
                "lat": st_lat,
                "lon": st_lon,
                "arrival": row["arrival_time"],
                "departure": row["departure_time"],
                "arr_sec": arr_sec,
                "dep_sec": dep_sec,
                "seq": seq,
                "platform": plat,
            }
            stop_times_by_trip.setdefault(t_id, []).append(item)
            stop_times_by_stop.setdefault(main_s_id, []).append({
                "trip_id": t_id,
                "raw_stop_id": raw_s_id,
                "seq": seq,
                "departure": row["departure_time"],
                "arrival": row["arrival_time"],
                "dep_sec": dep_sec,
                "platform": plat,
            })

    for t_id in stop_times_by_trip:
        stop_times_by_trip[t_id].sort(key=lambda x: x["seq"])

    print(f"Hotovo! Načteno {len(stops)} stanic, {len(trips)} spojů a {len(shapes_by_id)} tras.")


@app.on_event("startup")
def startup_event():
    threading.Thread(target=download_and_load_gtfs, daemon=True).start()
def compute_delay_from_timestamp(unix_ts: int, sched_sec: Optional[int], now_prg: datetime) -> Optional[int]:
    if not unix_ts or sched_sec is None:
        return None
    midnight_today = now_prg.replace(hour=0, minute=0, second=0, microsecond=0)
    best_diff = None
    for day_offset in (-1, 0, 1):
        base = midnight_today + timedelta(days=day_offset)
        expected_dt = base + timedelta(seconds=sched_sec)
        diff = int(unix_ts - expected_dt.timestamp())
        if best_diff is None or abs(diff) < abs(best_diff):
            best_diff = diff
    if best_diff is not None and -3600 <= best_diff <= 43200:
        return best_diff
    return None


def get_translated_text(ts_field) -> str:
    if not ts_field or not ts_field.translation:
        return ""
    for tr in ts_field.translation:
        if tr.language and tr.language.lower().startswith("cs"):
            return tr.text
    first_tr = next(iter(ts_field.translation), None)
    return first_tr.text if first_tr else ""



def match_stations_in_text(text: str) -> List[dict]:
    if not text:
        return []
    t_low = text.lower()
    found = []
    for s in stops.values():
        s_name = s["name"]
        if len(s_name) >= 5 and s_name.lower() in t_low:
            found.append(s)
            if len(found) >= 4:
                break
    return found


def sjtsk_to_wgs84(x: float, y: float):
    X = abs(float(y))
    Y = abs(float(x))
    a = 6377397.15508
    e = 0.081696831215303
    n = 0.97992470462083
    rho0 = 12310230.12797036
    sinUQ = 0.863499969506341
    cosUQ = 0.504348889819882
    sinVQ = 0.420215144586493
    cosVQ = 0.907424504992097
    alpha = 1.000597498371542
    k = 1.003419163966575
    ro = math.hypot(X, Y)
    ad = (math.pi / 2.0) - 2.0 * math.atan(math.pow(ro / rho0, 1.0 / n))
    sinS = math.sin(ad)
    cosS = math.cos(ad)
    d = math.atan2(Y, X) / n
    sinD = math.sin(d)
    cosD = math.cos(d)
    sinU = sinUQ * sinS - cosUQ * cosS * cosD
    cosU = math.sqrt(max(0.0, 1.0 - sinU * sinU))
    sinDV = (cosS * sinD) / cosU
    cosDV = math.sqrt(max(0.0, 1.0 - sinDV * sinDV))
    sinV = sinVQ * cosDV - cosVQ * sinDV
    cosV = cosVQ * cosDV + sinVQ * sinDV
    ljtsk = 2.0 * math.atan(sinV / (1.0 + cosV)) / alpha
    t = math.exp(2.0 / alpha * math.log((1.0 + sinU) / cosU / k))
    pom = (t - 1.0) / (t + 1.0)
    sinB = pom
    for _ in range(5):
        pom = t * math.exp(e * math.log((1.0 + e * sinB) / (1.0 - e * sinB)))
        sinB = (pom - 1.0) / (pom + 1.0)
    bjtsk = math.atan(sinB / math.sqrt(max(1e-12, 1.0 - sinB * sinB)))
    f_1 = 299.152812853
    e2 = 1.0 - (1.0 - 1.0 / f_1) ** 2
    ro_b = a / math.sqrt(1.0 - e2 * math.sin(bjtsk) ** 2)
    xb = (ro_b + 250.0) * math.cos(bjtsk) * math.cos(ljtsk)
    yb = (ro_b + 250.0) * math.cos(bjtsk) * math.sin(ljtsk)
    zb = ((1.0 - e2) * ro_b + 250.0) * math.sin(bjtsk)
    dx, dy, dz = 570.69, 85.69, 462.84
    wz = -5.2611 / 3600.0 * math.pi / 180.0
    wy = -1.58676 / 3600.0 * math.pi / 180.0
    wx = -4.99821 / 3600.0 * math.pi / 180.0
    mm = 1.0 - 3.543e-6
    xn = dx + mm * (xb + wz * yb - wy * zb)
    yn = dy + mm * (-wz * xb + yb + wx * zb)
    zn = dz + mm * (wy * xb - wx * yb + zb)
    a_w = 6378137.0
    f_w = 298.257223563
    a_b = a_w * (1.0 - 1.0 / f_w)
    p = math.hypot(xn, yn)
    e2_w = 1.0 - (1.0 - 1.0 / f_w) ** 2
    ep2 = (a_w ** 2 - a_b ** 2) / (a_b ** 2)
    theta = math.atan2(zn * a_w, p * a_b)
    lat = math.atan2(zn + ep2 * a_b * math.sin(theta) ** 3, p - e2_w * a_w * math.cos(theta) ** 3)
    lon = math.atan2(yn, xn)
    return round(math.degrees(lat), 6), round(math.degrees(lon), 6)


def find_track_segment_between_stations(st1_name: str, st2_name: str) -> List[List[float]]:
    """Najde v načtených GTFS tvarech tratí (shapes_by_id) přesný úsek kolejí mezi dvěma stanicemi."""
    if not st1_name or not st2_name:
        return []
    n1 = st1_name.split(" vhb")[0].split(" odb")[0].lower()
    n2 = st2_name.split(" vhb")[0].split(" odb")[0].lower()
    s1 = next((s for s in stops.values() if n1 in s["name"].lower()), None)
    s2 = next((s for s in stops.values() if n2 in s["name"].lower()), None)
    if not s1 or not s2:
        return []

    best_seg = []
    best_dist = 999.0
    for pts in shapes_by_id.values():
        if len(pts) < 2:
            continue
        i1, d1 = None, 999.0
        i2, d2 = None, 999.0
        for idx, pt in enumerate(pts):
            it_p = iter(pt)
            plat, plon = next(it_p), next(it_p)
            dist1 = abs(plat - s1["lat"]) + abs(plon - s1["lon"])
            dist2 = abs(plat - s2["lat"]) + abs(plon - s2["lon"])
            if dist1 < d1:
                d1, i1 = dist1, idx
            if dist2 < d2:
                d2, i2 = dist2, idx
        if i1 is not None and i2 is not None and d1 < 0.03 and d2 < 0.03 and (d1 + d2) < best_dist:
            a_idx, b_idx = (i1, i2) if i1 <= i2 else (i2, i1)
            if b_idx > a_idx:
                best_dist = d1 + d2
                best_seg = pts[a_idx:b_idx + 1]

    if best_seg:
        return best_seg
    return [[s1["lat"], s1["lon"]], [s2["lat"], s2["lon"]]]


def find_track_segment_between_stations(st1_name: str, st2_name: str) -> List[List[float]]:
    """Najde v načtených GTFS tvarech tratí (shapes_by_id) přesný úsek kolejí mezi dvěma stanicemi."""
    if not st1_name or not st2_name:
        return []
    n1 = st1_name.split(" vhb")[0].split(" odb")[0].strip().lower()
    n2 = st2_name.split(" vhb")[0].split(" odb")[0].strip().lower()
    s1 = next((s for s in stops.values() if n1 in s["name"].lower()), None)
    s2 = next((s for s in stops.values() if n2 in s["name"].lower()), None)
    if not s1 or not s2:
        return []

    best_seg = []
    best_dist = 999.0
    for pts in shapes_by_id.values():
        if len(pts) < 2:
            continue
        i1, d1 = None, 999.0
        i2, d2 = None, 999.0
        for idx, pt in enumerate(pts):
            it_p = iter(pt)
            plat, plon = next(it_p), next(it_p)
            dist1 = abs(plat - s1["lat"]) + abs(plon - s1["lon"])
            dist2 = abs(plat - s2["lat"]) + abs(plon - s2["lon"])
            if dist1 < d1:
                d1, i1 = dist1, idx
            if dist2 < d2:
                d2, i2 = dist2, idx
        if i1 is not None and i2 is not None and d1 < 0.03 and d2 < 0.03 and (d1 + d2) < best_dist:
            a_idx, b_idx = (i1, i2) if i1 <= i2 else (i2, i1)
            if b_idx > a_idx:
                best_dist = d1 + d2
                best_seg = pts[a_idx:b_idx + 1]

    if best_seg:
        return best_seg
    return [[s1["lat"], s1["lon"]], [s2["lat"], s2["lon"]]]


def fetch_cd_web_alerts() -> List[dict]:
    now = time.time()
    if now - cd_web_alerts_cache["timestamp"] < 60:
        return cd_web_alerts_cache["items"]
    items = []
    u = "https://mapy." + "spravazeleznic.cz/serverside/request2.php?module=Layers\\MimoradneUdalosti&&action=loadCrawl"
    headers = {"User-Agent": "Mozilla/5.0", "Referer": "https://mapy." + "spravazeleznic.cz/"}
    try:
        r = requests.get(u, headers=headers, timeout=8)
        data = r.json() if r.status_code == 200 else {}
        mu_obj = data.get("mu") if isinstance(data, dict) else {}
        features = mu_obj.get("features", []) if isinstance(mu_obj, dict) else []

        def convert_ring(pts_list):
            out = []
            for p in pts_list:
                if isinstance(p, list) and len(p) >= 2 and isinstance(next(iter(p)), (int, float)):
                    it_p = iter(p)
                    out.append(list(sjtsk_to_wgs84(next(it_p), next(it_p))))
            return out

        for idx, feat in enumerate(features):
            props = feat.get("properties", {})
            geom = feat.get("geometry") if isinstance(feat.get("geometry"), dict) else {}
            gtype = geom.get("type", "")
            coords = geom.get("coordinates")

            start_n = str(props.get("SR70_START_NAZEV") or "").strip()
            cil_n = str(props.get("SR70_CIL_NAZEV") or "").strip()
            druh = str(props.get("DRUH_TXT") or "Mimořádnost SŽ").strip()
            popis = str(props.get("MUC_POPIS") or "").strip()
            dopad = str(props.get("MU_DOPAD_CESTUJICI_TXT") or "").strip()
            info_ver = str(props.get("MU_INFO_VEREJNOST") or "").strip()
            konec = str(props.get("MU_PREDPOKLAD_KONEC") or "").strip()
            vlaky = str(props.get("VLAKY") or "").strip()

            usek = f"{start_n} – {cil_n}" if (start_n and cil_n and start_n != cil_n) else (start_n or cil_n)
            title = f"{druh}: {usek}" if usek else druh

            parts_desc = []
            if dopad:
                parts_desc.append(f"Dopad: {dopad}.")
            if popis:
                parts_desc.append(popis)
            if info_ver and info_ver != "None":
                parts_desc.append(info_ver)
            if konec:
                parts_desc.append(f"Předpokládaný konec: {konec}.")
            if vlaky:
                clean_tr_list = []
                for raw_item in re.split(r"[,;]+", vlaky):
                    item_txt = raw_item.strip()
                    if not item_txt:
                        continue
                    item_txt = next(iter(item_txt.split("|"))).strip()
                    if "*" in item_txt:
                        item_txt = item_txt.split("*")[-1].strip()
                    if item_txt and item_txt not in clean_tr_list:
                        clean_tr_list.append(item_txt)
                if clean_tr_list:
                    parts_desc.append(f"Dotčené vlaky: {', '.join(clean_tr_list)}.")
            desc = " ".join(parts_desc)

            lat, lon = None, None
            alert_coords = []

            if isinstance(coords, list) and len(coords) > 0:
                if gtype == "Point" and len(coords) >= 2:
                    it_p = iter(coords)
                    lat, lon = sjtsk_to_wgs84(next(it_p), next(it_p))
                elif gtype == "LineString":
                    line = convert_ring(coords)
                    if line:
                        alert_coords.append(line)
                        mid = line[len(line) // 2]
                        it_m = iter(mid)
                        lat, lon = next(it_m), next(it_m)
                elif gtype == "MultiLineString":
                    for part in coords:
                        if isinstance(part, list):
                            line = convert_ring(part)
                            if line:
                                alert_coords.append(line)
                    if alert_coords:
                        first_line = next(iter(alert_coords))
                        mid = first_line[len(first_line) // 2]
                        it_m = iter(mid)
                        lat, lon = next(it_m), next(it_m)

            # Pokud SŽ poslala jen bod (Point), najdeme přesný průběh kolejí mezi stanicemi v GTFS shapes
            if not alert_coords and start_n and cil_n and start_n != cil_n:
                seg = find_track_segment_between_stations(start_n, cil_n)
                if len(seg) > 1:
                    alert_coords.append(seg)
                    if lat is None or lon is None:
                        mid = seg[len(seg) // 2]
                        it_m = iter(mid)
                        lat, lon = next(it_m), next(it_m)

            matched_sts = match_stations_in_text(f"{start_n} {cil_n}")
            if (lat is None or lon is None) and matched_sts:
                first_st = next(iter(matched_sts))
                lat, lon = first_st["lat"], first_st["lon"]

            if vlaky:
                clean_tr_list = []
                for raw_item in re.split(r"[,;]+", vlaky):
                    item_txt = next(iter(raw_item.strip().split("|"))).strip()
                    if "*" in item_txt:
                        item_txt = item_txt.split("*")[-1].strip()
                    if item_txt and item_txt not in clean_tr_list:
                        clean_tr_list.append(item_txt)
                if clean_tr_list:
                    parts_desc.append(f"Dotčené vlaky: {', '.join(clean_tr_list)}.")

            items.append({
                "id": f"sz_mu_{props.get('MU_ID', idx)}",
                "title": title,
                "description": desc,
                "source": "Správa železnic (Mapy SŽ)",
                "lat": lat,
                "lon": lon,
                "coords": alert_coords,
                "stop_ids": [s["id"] for s in matched_sts],
                "stop_names": [s["name"] for s in matched_sts],
                "trip_ids": [],
                "train_numbers": [x.split("|")[0].split("*")[-1].strip().lower() for x in re.split(r"[,;]+", vlaky) if x.strip()],
            })
    except Exception:
        pass
    cd_web_alerts_cache["timestamp"] = now
    cd_web_alerts_cache["items"] = items
    return items


def fetch_realtime_data():
    now = time.time()
    if now - live_cache["timestamp"] < 8:
        return live_cache

    feed = gtfs_realtime_pb2.FeedMessage()
    try:
        r = requests.get(GTFS_RT_URL, timeout=10)
        r.raise_for_status()
        feed.ParseFromString(r.content)
    except Exception:
        if live_cache["trains"]:
            return live_cache

    now_prg = datetime.now(PRAGUE_TZ)
    delays_by_trip = {}
    rt_alerts = []
    tu_count = 0
    vp_count = 0

    for entity in feed.entity:
        if entity.HasField("trip_update"):
            tu_count += 1
            tu = entity.trip_update
            t_id = norm_id(tu.trip.trip_id)
            sched_list = stop_times_by_trip.get(t_id, [])
            sched_by_seq = {st["seq"]: st for st in sched_list}
            sched_by_stop = {st["stop_id"]: st for st in sched_list}

            stop_delays = {}
            stop_platforms = {}
            seq_platforms = {}
            skipped_stops = set()
            added_stops = []
            latest_delay_sec = 0
            found_any = False

            for idx, stu in enumerate(tu.stop_time_update):
                raw_sid = norm_id(stu.stop_id)
                main_sid = child_to_parent.get(raw_sid, raw_sid)

                live_plat = ""
                if stu.HasField("stop_time_properties"):
                    assigned_id = norm_id(getattr(stu.stop_time_properties, "assigned_stop_id", ""))
                    if assigned_id:
                        live_plat = extract_platform_from_stop(assigned_id) or assigned_id
                if not live_plat and raw_sid:
                    live_plat = extract_platform_from_stop(raw_sid)

                sched_rel = getattr(stu, "schedule_relationship", 0)
                st_match = None
                seq_val = stu.stop_sequence if stu.HasField("stop_sequence") else None
                if seq_val is not None and seq_val in sched_by_seq:
                    st_match = sched_by_seq[seq_val]
                elif main_sid and main_sid in sched_by_stop:
                    st_match = sched_by_stop[main_sid]
                elif idx < len(sched_list):
                    st_match = sched_list[idx]

                d_sec = None
                if stu.HasField("arrival") and stu.arrival.HasField("delay") and stu.arrival.delay != 0:
                    d_sec = stu.arrival.delay
                elif stu.HasField("departure") and stu.departure.HasField("delay") and stu.departure.delay != 0:
                    d_sec = stu.departure.delay
                elif stu.HasField("arrival") and stu.arrival.HasField("time") and st_match:
                    d_sec = compute_delay_from_timestamp(stu.arrival.time, st_match["arr_sec"], now_prg)
                elif stu.HasField("departure") and stu.departure.HasField("time") and st_match:
                    d_sec = compute_delay_from_timestamp(stu.departure.time, st_match["dep_sec"], now_prg)
                elif stu.HasField("arrival") and stu.arrival.HasField("delay"):
                    d_sec = stu.arrival.delay
                elif stu.HasField("departure") and stu.departure.HasField("delay"):
                    d_sec = stu.departure.delay

                target_stop_key = st_match["stop_id"] if st_match else main_sid
                target_seq_key = st_match["seq"] if st_match else seq_val

                if sched_rel == 1 and target_stop_key:
                    skipped_stops.add(target_stop_key)
                elif not st_match and main_sid in stops:
                    st_obj = stops[main_sid]
                    arr_t = datetime.fromtimestamp(stu.arrival.time, PRAGUE_TZ).strftime("%H:%M:%S") if (stu.HasField("arrival") and stu.arrival.HasField("time")) else ""
                    dep_t = datetime.fromtimestamp(stu.departure.time, PRAGUE_TZ).strftime("%H:%M:%S") if (stu.HasField("departure") and stu.departure.HasField("time")) else arr_t
                    added_stops.append({
                        "stop_id": main_sid,
                        "stop_name": st_obj["name"],
                        "lat": st_obj["lat"],
                        "lon": st_obj["lon"],
                        "arrival": arr_t,
                        "departure": dep_t,
                        "seq": seq_val if seq_val is not None else (idx + 1) * 10 + 5,
                        "delay_min": round((d_sec or 0) / 60),
                        "live_platform": live_plat,
                        "passed": False,
                        "is_next": False,
                        "detour_added": True,
                        "skipped": False,
                    })

                if target_stop_key:
                    if d_sec is not None:
                        stop_delays[target_stop_key] = d_sec
                    if live_plat:
                        stop_platforms[target_stop_key] = live_plat

                if target_seq_key is not None and live_plat:
                    seq_platforms[target_seq_key] = live_plat

                if d_sec is not None:
                    if not found_any or d_sec != 0:
                        latest_delay_sec = d_sec
                        found_any = True

            delays_by_trip[t_id] = {
                "current_delay_min": round(latest_delay_sec / 60),
                "stops": stop_delays,
                "platforms": stop_platforms,
                "seq_platforms": seq_platforms,
                "skipped": list(skipped_stops),
                "added": added_stops,
            }

        elif entity.HasField("alert"):
            al = entity.alert
            header_txt = get_translated_text(al.header_text) or "Mimořádnost v provozu"
            desc_txt = get_translated_text(al.description_text)

            affected_stops = []
            affected_trips = []
            for inf in al.informed_entity:
                if inf.HasField("stop_id"):
                    s_clean = child_to_parent.get(norm_id(inf.stop_id), norm_id(inf.stop_id))
                    if s_clean in stops:
                        affected_stops.append(stops[s_clean])
                if inf.HasField("trip") and inf.trip.trip_id:
                    affected_trips.append(norm_id(inf.trip.trip_id))

            if not affected_stops:
                affected_stops = match_stations_in_text(f"{header_txt} {desc_txt}")

            lat = affected_stops[0]["lat"] if affected_stops else None
            lon = affected_stops[0]["lon"] if affected_stops else None

            rt_alerts.append({
                "id": entity.id or f"rt_alert_{len(rt_alerts)}",
                "title": header_txt,
                "description": desc_txt,
                "source": "GTFS-RT Výstraha",
                "lat": lat,
                "lon": lon,
                "coords": alert_coords,
                "stop_ids": [s["id"] for s in affected_stops],
                "stop_names": [s["name"] for s in affected_stops],
                "trip_ids": affected_trips,
            })

        trains_map = {}
    matched = 0
    delayed = 0

    for entity in feed.entity:
        if entity.HasField("vehicle"):
            vp_count += 1
            vp = entity.vehicle
            raw_t_id = norm_id(vp.trip.trip_id)
            t_id = find_best_matching_trip(raw_t_id, vp.position.latitude, vp.position.longitude) if "find_best_matching_trip" in globals() else raw_t_id
            t_info = trips.get(t_id, {})

            if not (47.0 <= vp.position.latitude <= 52.5 and 11.0 <= vp.position.longitude <= 20.0):
                continue
            sched_check = stop_times_by_trip.get(t_id, [])
            if sched_check:
                min_d = min(
                    (abs(st["lat"] - vp.position.latitude) + abs(st["lon"] - vp.position.longitude))
                    for st in sched_check if st.get("lat") is not None and st.get("lon") is not None
                )
                if min_d > 0.25:
                    continue
            d_info = delays_by_trip.get(t_id)

            if d_info:
                matched += 1
                d_min = d_info["current_delay_min"]
            else:
                d_min = 0

            if d_min != 0:
                delayed += 1

            train_num = t_info.get("short_name") or vp.vehicle.label or t_id
            train_name = learned_train_names.get(train_num) or t_info.get("train_name", "")

            trains_map[t_id] = {
                "trip_id": t_id,
                "train_number": train_num,
                "train_name": train_name,
                "headsign": t_info.get("headsign", "Neznámý cíl"),
                "agency": t_info.get("agency", "Dopravce neuveden"),
                "lat": vp.position.latitude,
                "lon": vp.position.longitude,
                "bearing": vp.position.bearing if vp.position.HasField("bearing") else 0,
                "delay_min": d_min,
                "current_stop_seq": vp.current_stop_sequence if vp.HasField("current_stop_sequence") else None,
            }

    all_alerts = rt_alerts + fetch_cd_web_alerts()

    for al in all_alerts:
        if al["lat"] is None and al["trip_ids"]:
            for tid in al["trip_ids"]:
                if tid in trains_map:
                    al["lat"] = trains_map[tid]["lat"]
                    al["lon"] = trains_map[tid]["lon"]
                    break

    live_cache["timestamp"] = now
    live_cache["trains"] = list(trains_map.values())
    live_cache["delays_by_trip"] = delays_by_trip
    live_cache["alerts"] = all_alerts
    live_cache["stats"] = {
        "vehicles": vp_count,
        "trip_updates": tu_count,
        "matched": matched,
        "delayed": delayed,
        "alerts": len(all_alerts),
    }
    return live_cache

@app.get("/api/route_search")
def api_route_search(from_q: str, to_q: str):
    def norm_st_q(q: str) -> str:
        s = q.strip().lower()
        s = s.replace("hl.n.", "hlavní nádraží").replace("hl. n.", "hlavní nádraží")
        s = s.replace("m.", "město").replace("zast.", "zastávka")
        return " ".join(s.split())

    fq = norm_st_q(from_q)
    tq = norm_st_q(to_q)

    from_stops = [s["id"] for s in stops.values() if fq in s["name"].lower()][:10]
    to_stops = [s["id"] for s in stops.values() if tq in s["name"].lower()][:10]
    if not from_stops or not to_stops:
        return {"results": [], "error": "Stanice nenalezena"}

    to_set = set(to_stops)
    data = fetch_realtime_data()

    found = []
    seen_sig = set()

    # 1. Přímé spoje 0:00 - 24:00 (sloučené přes různé kalendářní varianty podle čísla vlaku a času odjezdu)
    for fs in from_stops:
        for item in stop_times_by_stop.get(fs, []):
            t_id = item["trip_id"]
            t_info = trips.get(t_id)
            if not t_info:
                continue
            dep_sec = item.get("dep_sec")
            if dep_sec is None or dep_sec >= 86400:
                continue

            dep_str = fmt_gtfs_time(item["departure"])
            sn = t_info.get("short_name", "")
            sig = ("direct", sn, dep_str)
            if sig in seen_sig:
                continue

            sched = stop_times_by_trip.get(t_id, [])
            idx_from = next((i for i, st in enumerate(sched) if st["stop_id"] == fs), None)
            if idx_from is None:
                continue

            for st_to in sched[idx_from + 1:]:
                if st_to["stop_id"] in to_set:
                    seen_sig.add(sig)
                    arr_sec = st_to.get("arr_sec") or st_to.get("dep_sec") or dep_sec
                    rt_info = data["delays_by_trip"].get(t_id, {"current_delay_min": 0})
                    found.append({
                        "type": "direct",
                        "trip_id": t_id,
                        "train_number": sn,
                        "agency": t_info.get("agency", ""),
                        "from_name": sched[idx_from]["stop_name"],
                        "to_name": st_to["stop_name"],
                        "dep_time": dep_str,
                        "arr_time": fmt_gtfs_time(st_to["arrival"] or st_to["departure"]),
                        "duration_min": max(1, round((arr_sec - dep_sec) / 60)),
                        "delay_min": rt_info.get("current_delay_min", 0),
                        "sort_sec": dep_sec,
                    })
                    break

    # 2. Spoje s 1 přestupem 0:00 - 24:00 (pokud je málo přímých spojů)
    if len(found) < 8:
        first_legs = []
        seen_leg1 = set()
        for fs in from_stops[:4]:
            for item in stop_times_by_stop.get(fs, []):
                t_id = item["trip_id"]
                t_info = trips.get(t_id)
                if not t_info:
                    continue
                dep_sec = item.get("dep_sec")
                if dep_sec is None or dep_sec >= 86400:
                    continue
                leg1_sig = (t_info.get("short_name", ""), fmt_gtfs_time(item["departure"]))
                if leg1_sig in seen_leg1:
                    continue
                seen_leg1.add(leg1_sig)

                sched = stop_times_by_trip.get(t_id, [])
                idx_f = next((i for i, st in enumerate(sched) if st["stop_id"] == fs), None)
                if idx_f is not None:
                    for mid_st in sched[idx_f + 1:]:
                        m_arr = mid_st.get("arr_sec") or mid_st.get("dep_sec")
                        if m_arr:
                            first_legs.append((t_id, t_info, sched[idx_f], mid_st, dep_sec, m_arr))

        first_legs.sort(key=lambda x: x[4])
        for t1_id, t1_info, st_f, st_m, dep1, arr1 in first_legs:
            mid_id = st_m["stop_id"]
            best_for_this_leg1 = None
            for item2 in stop_times_by_stop.get(mid_id, []):
                t2_id = item2["trip_id"]
                if t2_id == t1_id:
                    continue
                t2_info = trips.get(t2_id)
                if not t2_info:
                    continue
                dep2 = item2.get("dep_sec")
                if dep2 is None or not (arr1 + 180 <= dep2 <= arr1 + 3600):
                    continue
                sched2 = stop_times_by_trip.get(t2_id, [])
                idx_m2 = next((i for i, st in enumerate(sched2) if st["stop_id"] == mid_id), None)
                if idx_m2 is not None:
                    for st_to in sched2[idx_m2 + 1:]:
                        if st_to["stop_id"] in to_set:
                            arr2 = st_to.get("arr_sec") or st_to.get("dep_sec") or dep2
                            if best_for_this_leg1 is None or arr2 < best_for_this_leg1["arr2"]:
                                best_for_this_leg1 = {
                                    "t2_id": t2_id,
                                    "t2_info": t2_info,
                                    "st_to": st_to,
                                    "dep2": dep2,
                                    "arr2": arr2,
                                }
                            break
            if best_for_this_leg1:
                b = best_for_this_leg1
                sig = ("transfer", t1_info.get("short_name", ""), fmt_gtfs_time(st_f["departure"]), b["t2_info"].get("short_name", ""))
                if sig not in seen_sig:
                    seen_sig.add(sig)
                    rt1 = data["delays_by_trip"].get(t1_id, {"current_delay_min": 0})
                    found.append({
                        "type": "transfer",
                        "trip_id": t1_id,
                        "trip2_id": b["t2_id"],
                        "train_number": f"{t1_info.get('short_name','')} ➔ {b['t2_info'].get('short_name','')}",
                        "agency": f"Přestup: {st_m['stop_name']} ({round((b['dep2'] - arr1)/60)} min)",
                        "from_name": st_f["stop_name"],
                        "to_name": b["st_to"]["stop_name"],
                        "dep_time": fmt_gtfs_time(st_f["departure"]),
                        "arr_time": fmt_gtfs_time(b["st_to"]["arrival"] or b["st_to"]["departure"]),
                        "duration_min": max(1, round((b["arr2"] - dep1) / 60)),
                        "delay_min": rt1.get("current_delay_min", 0),
                        "sort_sec": dep1,
                    })

    found.sort(key=lambda x: x["sort_sec"])
    return {"results": found[:60]}


@app.get("/")
def serve_index():
    return FileResponse("index.html")


@app.get("/leaflet.css")
def serve_leaflet_css():
    return FileResponse("leaflet.css")


@app.get("/leaflet.js")
def serve_leaflet_js():
    return FileResponse("leaflet.js")



@app.get("/api/trains")
def get_trains():
    data = fetch_realtime_data()
    return {
        "count": len(data["trains"]),
        "stats": data["stats"],
        "trains": data["trains"],
        "alerts": data["alerts"],
    }


def find_best_matching_trip(t_id: str, lat: float = None, lon: float = None) -> str:
    """Vybere spoj se stejným číslem vlaku, jehož trasa skutečně odpovídá GPS poloze."""
    if lat is None or lon is None:
        return t_id
    t_info = trips.get(t_id)
    sn = (t_info.get("short_name", "") if t_info else "").strip()
    digits = "".join(re.findall(r"\d+", sn))

    def min_dist_to_trip(cand_id: str) -> float:
        sched = stop_times_by_trip.get(cand_id, [])
        best = 999.0
        for st in sched:
            if st.get("lat") is not None and st.get("lon") is not None:
                d = abs(st["lat"] - lat) + abs(st["lon"] - lon)
                if d < best:
                    best = d
        return best

    curr_dist = min_dist_to_trip(t_id)
    if curr_dist < 0.08:
        return t_id

    if not sn and not digits:
        return t_id

    best_id = t_id
    best_dist = curr_dist
    for cand_id, cand_info in trips.items():
        c_sn = (cand_info.get("short_name") or "").strip()
        c_dig = "".join(re.findall(r"\d+", c_sn))
        if (sn and c_sn == sn) or (digits and len(digits) >= 3 and c_dig == digits):
            d = min_dist_to_trip(cand_id)
            if d < best_dist:
                best_dist = d
                best_id = cand_id
    return best_id


def find_next_train_turnaround(t_id: str, t_info: dict, schedule: list) -> Optional[dict]:
    """Zjistí následující vlak, na který souprava přechází v cílové stanici."""
    if not schedule or len(schedule) < 2:
        return None
    last_stop = schedule[-1]
    end_stop_id = last_stop["stop_id"]
    arr_sec = last_stop.get("arr_sec") or last_stop.get("dep_sec")
    if arr_sec is None:
        return None

    blk = t_info.get("block_id", "")
    agency = t_info.get("agency", "")
    route_id = t_info.get("route_id", "")
    sn = t_info.get("short_name", "")
    cat_m = re.match(r"^([A-Za-z]+)", sn.strip())
    cat = cat_m.group(1).lower() if cat_m else ""
    trip_stops_set = {s["stop_id"] for s in schedule}

    best_block_match = None
    best_line_turn = None

    for item in stop_times_by_stop.get(end_stop_id, []):
        cand_id = item["trip_id"]
        if cand_id == t_id:
            continue
        cand_info = trips.get(cand_id)
        if not cand_info:
            continue
        if active_services_today and cand_info.get("service_id") not in active_services_today:
            continue

        cand_sched = stop_times_by_trip.get(cand_id, [])
        if len(cand_sched) < 2 or next(iter(cand_sched))["stop_id"] != end_stop_id:
            continue

        dep_sec = item.get("dep_sec")
        if dep_sec is None or dep_sec < arr_sec:
            continue
        wait_min = round((dep_sec - arr_sec) / 60)

        if blk and cand_info.get("block_id") == blk and 0 <= wait_min <= 180:
            if best_block_match is None or dep_sec < best_block_match["sort_sec"]:
                best_block_match = {
                    "trip_id": cand_id,
                    "train_number": cand_info.get("short_name", ""),
                    "headsign": cand_info.get("headsign") or cand_sched[-1]["stop_name"],
                    "dep_time": fmt_gtfs_time(item["departure"]),
                    "wait_min": wait_min,
                    "exact": True,
                    "sort_sec": dep_sec,
                }

        cand_sn = cand_info.get("short_name", "")
        cand_cat_m = re.match(r"^([A-Za-z]+)", cand_sn.strip())
        cand_cat = cand_cat_m.group(1).lower() if cand_cat_m else ""
        same_route_or_back = (
            (route_id and cand_info.get("route_id") == route_id)
            or (cand_sched[-1]["stop_id"] in trip_stops_set)
        )

        if (
            cand_info.get("agency") == agency
            and cat and cand_cat == cat
            and same_route_or_back
            and 6 <= wait_min <= 65
        ):
            if best_line_turn is None or dep_sec < best_line_turn["sort_sec"]:
                best_line_turn = {
                    "trip_id": cand_id,
                    "train_number": cand_sn,
                    "headsign": cand_info.get("headsign") or cand_sched[-1]["stop_name"],
                    "dep_time": fmt_gtfs_time(item["departure"]),
                    "wait_min": wait_min,
                    "exact": False,
                    "sort_sec": dep_sec,
                }

    return best_block_match or best_line_turn


def fmt_gtfs_time(t_str: str) -> str:
    """Převede GTFS časy po půlnoci (např. 24:00, 25:07) na standardní 00:00, 01:07."""
    if not t_str or ":" not in t_str:
        return (t_str or "")[:5]
    parts = t_str.strip().split(":")
    try:
        it = iter(parts)
        h = int(next(it)) % 24
        mm = int(next(it))
        return f"{h:02d}:{mm:02d}"
    except Exception:
        return t_str[:5]


def build_trip_detail_response(trip_id: str):
    t_id = norm_id(trip_id)
    if t_id not in trips:
        raise HTTPException(status_code=404, detail="Spoj nenalezen")

    data = fetch_realtime_data()
    vp_check = next((tr for tr in data["trains"] if tr["trip_id"] == t_id), None)
    if vp_check:
        t_id = find_best_matching_trip(t_id, vp_check["lat"], vp_check["lon"])
    t_info = trips[t_id].copy()
    sn = t_info.get("short_name", "")
    if sn in learned_train_names:
        t_info["train_name"] = learned_train_names[sn]

    rt_info = data["delays_by_trip"].get(
        t_id, {"current_delay_min": 0, "stops": {}, "platforms": {}, "seq_platforms": {}}
    )
    schedule = stop_times_by_trip.get(t_id, [])

    now_prg = datetime.now(PRAGUE_TZ)
    now_sec = now_prg.hour * 3600 + now_prg.minute * 60 + now_prg.second
    if now_prg.hour < 3:
        now_sec += 86400

    vp_train = next((tr for tr in data["trains"] if tr["trip_id"] == t_id), None)
    vp_seq = vp_train.get("current_stop_seq") if vp_train else None

    enriched_schedule = []
    trip_stop_ids = set()
    next_assigned = False
    sn_clean_trip = " ".join((t_info.get("short_name") or "").split()).lower()
    sn_digits_trip = "".join(re.findall(r"\d+", sn_clean_trip))
    fetched_live_for_trip = 0

    for st in schedule:
        s_id = st["stop_id"]
        trip_stop_ids.add(s_id)
        seq = st["seq"]
        d_sec = rt_info["stops"].get(s_id, rt_info["current_delay_min"] * 60)
        d_min = round(d_sec / 60)
        ref_sec = st["dep_sec"] if st["dep_sec"] is not None else st["arr_sec"]

        if vp_seq is not None:
            passed = seq < vp_seq
        elif ref_sec is not None:
            passed = (ref_sec + d_sec) < now_sec
        else:
            passed = False

        is_next = False
        if not passed and not next_assigned:
            is_next = True
            next_assigned = True

        sz_trip_plats = {}
        if "fetch_sz_station_platforms" in globals():
            # Pro následující 2 stanice na trase stáhneme živou tabuli SŽ, pro ostatní použijeme cache
            if not passed and fetched_live_for_trip < 2:
                sz_trip_plats = fetch_sz_station_platforms(s_id, st["stop_name"])
                fetched_live_for_trip += 1
            elif s_id in sz_board_cache:
                sz_trip_plats = sz_board_cache[s_id].get("plats", {})

        live_plat = (
            sz_trip_plats.get(sn_clean_trip)
            or (sz_trip_plats.get(sn_digits_trip) if sn_digits_trip else None)
            or rt_info.get("seq_platforms", {}).get(seq)
            or rt_info.get("platforms", {}).get(s_id)
            or st["platform"]
            or ""
        )

        is_skipped = s_id in set(rt_info.get("skipped", []))
        enriched_schedule.append({
            "stop_id": s_id,
            "stop_name": st["stop_name"],
            "lat": st["lat"],
            "lon": st["lon"],
            "arrival": fmt_gtfs_time(st["arrival"]),
            "departure": fmt_gtfs_time(st["departure"]),
            "seq": seq,
            "delay_min": d_min,
            "live_platform": live_plat,
            "passed": passed,
            "is_next": False if is_skipped else is_next,
            "skipped": is_skipped,
            "detour_added": False,
        })

    if rt_info.get("added"):
        enriched_schedule.extend(rt_info["added"])
        enriched_schedule.sort(key=lambda x: x["seq"])

    sn_low = " ".join((t_info.get("short_name") or "").split()).lower()
    sn_dig = "".join(re.findall(r"\d+", sn_low))
    related_alerts = [
        al for al in data["alerts"]
        if t_id in al.get("trip_ids", [])
        or any(sid in trip_stop_ids for sid in al.get("stop_ids", []))
        or (sn_low and any(sn_low in tn or (sn_dig and sn_dig == "".join(re.findall(r"\d+", tn))) for tn in al.get("train_numbers", [])))
    ]
    has_detour = any(s.get("skipped") or s.get("detour_added") for s in enriched_schedule) or any("odklon" in (a.get("title", "") + a.get("description", "")).lower() for a in related_alerts)

    shape_id = t_info.get("shape_id", "")
    shape_coords = shapes_by_id.get(shape_id, [])

    return {
        "trip": t_info,
        "delay_min": rt_info["current_delay_min"],
        "train_pos": [vp_train["lat"], vp_train["lon"]] if vp_train else None,
        "shape_coords": shape_coords,
        "has_detour": has_detour,
        "alerts": related_alerts,
        "next_turn": find_next_train_turnaround(t_id, t_info, schedule),
        "schedule": enriched_schedule,
    }


@app.get("/api/trip")
def get_trip_detail_query(id: str):
    return build_trip_detail_response(id)


@app.get("/api/trip/{trip_id:path}")
def get_trip_detail_path(trip_id: str):
    return build_trip_detail_response(trip_id)
@app.get("/api/stations")
def search_stations(q: str = ""):
    q_low = q.lower()
    res = [s for s in stops.values() if q_low in s["name"].lower()]
    res.sort(key=lambda s: (not s["name"].lower().startswith(q_low), len(s["name"])))
    return res[:25]


@app.get("/api/stations_in_bounds")
def stations_in_bounds(min_lat: float, max_lat: float, min_lon: float, max_lon: float):
    res = [
        s for s in stops.values()
        if min_lat <= s["lat"] <= max_lat and min_lon <= s["lon"] <= max_lon
    ]
    return res[:160]


def get_sz_tabule_key(station_name: str) -> str:
    """Najde interní Key stanice na provoz.spravazeleznic.cz/tabule podle jejího názvu."""
    if not station_name:
        return ""
    clean_name = station_name.strip()
    first_char = next(iter(clean_name)).upper()
    # Mapování českých znaků na písmena v StationList.aspx
    letter_map = {"Č": "C", "Ď": "D", "Ě": "E", "Ň": "N", "Ř": "R", "Š": "S", "Ť": "T", "Ú": "U", "Ů": "U", "Ž": "Z"}
    letter = letter_map.get(first_char, first_char)

    host = "https://provoz." + "spravazeleznic.cz/tabule/Pages"
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

    if letter not in sz_letter_keys:
        mapping = {}
        try:
            r = requests.get(f"{host}/StationList.aspx?Key={urllib.parse.quote(letter)}", headers=headers, timeout=2.5)
            if r.status_code == 200:
                soup = BeautifulSoup(r.text, "html.parser")
                for a in soup.find_all("a", href=True):
                    href = a["href"]
                    if "StationTable.aspx?Key=" in href:
                        st_txt = a.get_text(" ", strip=True)
                        key_val = next(iter(href.split("Key=")[-1].split("&")))
                        if st_txt and key_val:
                            mapping[st_txt.lower()] = key_val
        except Exception:
            pass
        sz_letter_keys[letter] = mapping

    mapping = sz_letter_keys.get(letter, {})
    low = clean_name.lower()
    if low in mapping:
        return mapping[low]
    # Částečná shoda (např. bez rozlišovacích závorek)
    base_low = next(iter(low.split("("))).strip()
    for k_name, k_val in mapping.items():
        if k_name == base_low or k_name.startswith(base_low + " "):
            return k_val
    return ""


import threading
sz_board_cache: Dict[str, dict] = {}
sz_board_fetching: set = set()
sz_letter_keys: Dict[str, Dict[str, str]] = {}


def _bg_fetch_sz_platforms(stop_id: str, station_name: str):
    try:
        plats_by_train: Dict[str, str] = {}
        sz_key = get_sz_tabule_key(station_name)
        if sz_key:
            host = "https://provoz." + "spravazeleznic.cz/tabule/Pages"
            headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}
            for view_param in ("", "&ViewType=1"):
                try:
                    r = requests.get(f"{host}/StationTable.aspx?Key={sz_key}{view_param}", headers=headers, timeout=3)
                    if r.status_code != 200:
                        continue
                    soup = BeautifulSoup(r.text, "html.parser")
                    for tr in soup.select("tr"):
                        cells = [c.get_text(" ", strip=True) for c in tr.find_all("td")]
                        if len(cells) >= 8:
                            plat_val = cells[-1].strip()
                            if not plat_val or plat_val == "-" or len(plat_val) > 8:
                                continue
                            row_txt = " ".join(cells[:6])
                            m_tr = re.search(r"\b([A-Za-z]{1,4}\s*\d{1,5})\b", row_txt)
                            if m_tr:
                                tnum = " ".join(m_tr.group(1).split())
                                plats_by_train[tnum.lower()] = plat_val
                                digits = "".join(re.findall(r"\d+", tnum))
                                if digits:
                                    plats_by_train[digits] = plat_val
                except Exception:
                    continue
        sz_board_cache[stop_id] = {"ts": time.time(), "plats": plats_by_train}
    finally:
        sz_board_fetching.discard(stop_id)


def fetch_sz_station_platforms(stop_id: str, station_name: str) -> Dict[str, str]:
    """Stáhne nástupiště ze SŽ s limitem čekání 1.5s, aby byla dostupná hned při prvním otevření."""
    now = time.time()
    cached = sz_board_cache.get(stop_id)
    if cached and (now - cached["ts"] < 25):
        return cached["plats"]

    if stop_id not in sz_board_fetching:
        sz_board_fetching.add(stop_id)
        t = threading.Thread(target=_bg_fetch_sz_platforms, args=(stop_id, station_name), daemon=True)
        t.start()
        t.join(timeout=1.5)

    cached = sz_board_cache.get(stop_id)
    return cached["plats"] if cached else {}


def build_station_board_response(stop_id: str):
    s_id = norm_id(stop_id)
    if s_id not in stops:
        raise HTTPException(status_code=404, detail="Stanice nenalezena")

    data = fetch_realtime_data()
    now_prg = datetime.now(PRAGUE_TZ)
    now_sec = now_prg.hour * 3600 + now_prg.minute * 60 + now_prg.second
    if now_prg.hour < 3:
        now_sec += 86400

    sz_live_plats = fetch_sz_station_platforms(s_id, stops[s_id].get("name", "")) if "fetch_sz_station_platforms" in globals() else {}

    departures = []
    arrivals = []

    for item in stop_times_by_stop.get(s_id, []):
        t_id = item["trip_id"]
        t_info = trips.get(t_id)
        if not t_info:
            continue
        if active_services_today and t_info["service_id"] not in active_services_today:
            continue

        trip_sched = stop_times_by_trip.get(t_id, [])
        if not trip_sched:
            continue

        first_stop = next(iter(trip_sched))
        last_stop = trip_sched[-1]
        seq = item.get("seq")

        is_first_stop = (seq == first_stop["seq"])
        is_last_stop = (seq == last_stop["seq"])

        rt_info = data["delays_by_trip"].get(
            t_id, {"current_delay_min": 0, "stops": {}, "platforms": {}, "seq_platforms": {}}
        )
        d_sec = rt_info["stops"].get(s_id, rt_info["current_delay_min"] * 60)
        d_min = round(d_sec / 60)

        sn = t_info.get("short_name", "")
        t_name = learned_train_names.get(sn) or t_info.get("train_name", "")
        sn_digits = "".join(re.findall(r"\d+", sn))

        plat = (
            sz_live_plats.get(" ".join(sn.split()).lower())
            or (sz_live_plats.get(sn_digits) if sn_digits else None)
            or (rt_info.get("seq_platforms", {}).get(seq) if seq is not None else None)
            or rt_info.get("platforms", {}).get(s_id)
            or item["platform"]
            or ""
        )

        dep_sec = item.get("dep_sec")
        if dep_sec is not None and not is_last_stop:
            if (dep_sec + max(0, d_sec)) >= (now_sec - 120):
                departures.append({
                    "trip_id": t_id,
                    "train_number": sn,
                    "train_name": t_name,
                    "headsign": t_info.get("headsign") or last_stop["stop_name"],
                    "agency": t_info.get("agency", ""),
                    "scheduled_dep": fmt_gtfs_time(item["departure"]),
                    "sort_sec": dep_sec,
                    "delay_min": d_min,
                    "platform": plat,
                })

        arr_sec = parse_gtfs_time_to_seconds(item.get("arrival", ""))
        if arr_sec is not None and not is_first_stop:
            if (arr_sec + max(0, d_sec)) >= (now_sec - 120):
                arrivals.append({
                    "trip_id": t_id,
                    "train_number": sn,
                    "train_name": t_name,
                    "origin": first_stop["stop_name"],
                    "agency": t_info.get("agency", ""),
                    "scheduled_arr": fmt_gtfs_time(item["arrival"]),
                    "sort_sec": arr_sec,
                    "delay_min": d_min,
                    "platform": plat,
                })

    if not departures and not arrivals and active_services_today:
        for item in stop_times_by_stop.get(s_id, []):
            t_id = item["trip_id"]
            t_info = trips.get(t_id)
            trip_sched = stop_times_by_trip.get(t_id, [])
            if not t_info or not trip_sched:
                continue
            first_stop = next(iter(trip_sched))
            last_stop = trip_sched[-1]
            seq = item.get("seq")
            dep_sec = item.get("dep_sec")
            if dep_sec is not None and seq != last_stop["seq"] and dep_sec >= (now_sec - 120):
                departures.append({
                    "trip_id": t_id,
                    "train_number": t_info.get("short_name", ""),
                    "train_name": t_info.get("train_name", ""),
                    "headsign": t_info.get("headsign") or last_stop["stop_name"],
                    "agency": t_info.get("agency", ""),
                    "scheduled_dep": fmt_gtfs_time(item["departure"]),
                    "sort_sec": dep_sec,
                    "delay_min": 0,
                    "platform": item.get("platform", ""),
                })
    departures.sort(key=lambda x: x["sort_sec"])
    arrivals.sort(key=lambda x: x["sort_sec"])
    station_alerts = [al for al in data["alerts"] if s_id in al.get("stop_ids", [])]
    return {
        "station": stops[s_id],
        "alerts": station_alerts,
        "departures": departures[:35],
        "arrivals": arrivals[:35],
    }


@app.get("/api/board")
def get_station_board_query(id: str):
    return build_station_board_response(id)


@app.get("/api/board/{stop_id:path}")
def get_station_board_path(stop_id: str):
    return build_station_board_response(stop_id)
def extract_vagonweb_title_name(soup: BeautifulSoup, kat: str, num: str) -> str:
    title_tag = soup.find("title")
    if title_tag:
        txt = title_tag.get_text(" ", strip=True)
        txt = re.sub(r"^vagonWEB\s*»\s*Řazení vlaků\s*»\s*\d+\s*»\s*", "", txt, flags=re.IGNORECASE)
        txt = re.sub(rf"^{re.escape(kat)}\s*{re.escape(num)}\s*", "", txt, flags=re.IGNORECASE)
        if txt and "(" in txt:
            txt = txt.split("(", 1)
        if txt and len(txt) <= 35 and not txt.lower().startswith("řazení"):
            return txt
    return ""

@app.get("/api/razeni")
def get_train_composition_query(num: str):
    return fetch_razeni_logic(num)


@app.get("/api/razeni/{train_number:path}")
def get_train_composition_path(train_number: str):
    return fetch_razeni_logic(train_number)


def fetch_razeni_logic(train_number: str):
    sn_clean = " ".join(norm_id(train_number).split())
    if not sn_clean:
        return {"images": [], "train_name": "", "source_url": None}

    if sn_clean in razeni_cache:
        return razeni_cache[sn_clean]

    m = re.match(r"^([A-Za-z]+)\s*(\d+)$", sn_clean)
    kat = m.group(1) if m else ""
    num = m.group(2) if m else "".join(re.findall(r"\d+", sn_clean))

    if not num:
        return {"images": [], "train_name": "", "source_url": None}

    year = datetime.now().year
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        "Referer": "https://vagonweb.cz",
    }

    candidate_urls = []
    if kat:
        candidate_urls.append(f"https://vagonweb.czvlak.php?zeme=CD&kategorie={kat}&cislo={num}&rok={year}")
        candidate_urls.append(f"https://vagonweb.czvlak.php?zeme=RJ&kategorie={kat}&cislo={num}&rok={year}")
        candidate_urls.append(f"https://vagonweb.czvlak.php?zeme=LE&kategorie={kat}&cislo={num}&rok={year}")
    candidate_urls.append(f"https://vagonweb.czvyhledavani.php?cislo={num}&rok={year}")

    images = []
    used_url = candidate_urls[0] if candidate_urls else None
    found_name = ""

    try:
        for url in candidate_urls:
            r = requests.get(url, headers=headers, timeout=2.5)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")

            if "vyhledavani.php" in url:
                link = soup.find("a", href=re.compile(r"vlak\.php\?"))
                if link:
                    detail_url = "https://vagonweb.cz" + link["href"].lstrip("/")
                    r2 = requests.get(detail_url, headers=headers, timeout=2.5)
                    if r2.status_code == 200:
                        soup = BeautifulSoup(r2.text, "html.parser")
                        url = detail_url

            found_name = extract_vagonweb_title_name(soup, kat, num)
            extracted = []
            for img in soup.find_all("img"):
                src = img.get("src", "")
                if any(k in src for k in ("/obrazky/", "/fotogalerie/", "vozy/")) and any(
                    src.lower().endswith(ext) for ext in (".gif", ".png", ".jpg")
                ):
                    if any(skip in src.lower() for skip in ("ikony", "flag", "vlajka", "logo", "spacer")):
                        continue
                    full_src = src if src.startswith("http") else f"https://vagonweb.cz{src.lstrip('/')}"
                    label = (img.get("title") or img.get("alt") or "")
                    extracted.append({
                        "proxy_url": f"/api/img_proxy?url={urllib.parse.quote(full_src, safe='')}",
                        "title": label,
                    })

            if extracted:
                images = extracted
                used_url = url
                break

        if found_name:
            learned_train_names[sn_clean] = found_name

        result = {"images": images, "train_name": found_name, "source_url": used_url}
        razeni_cache[sn_clean] = result
        return result
    except Exception:
        return {"images": [], "train_name": "", "source_url": used_url}


@app.get("/api/img_proxy")
def proxy_vagonweb_image(url: str):
    if not url.startswith("https://vagonweb.cz"):
        raise HTTPException(status_code=400, detail="Nepovolená doména")
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        "Referer": "https://vagonweb.cz",
    }
    r = requests.get(url, headers=headers, timeout=8)
    if r.status_code != 200:
        raise HTTPException(status_code=404, detail="Obrázek nenalezen")
    return Response(content=r.content, media_type=r.headers.get("Content-Type", "image/gif"))


if __name__ == "__main__":
    import uvicorn
    uvicorn.run(app, host="127.0.0.1", port=8000)

