#!/usr/bin/env python3
"""
Сборщик своего IPTV-плейлиста.

Источник данных: открытая база iptv-org (репозитории iptv-org/database и iptv-org/iptv
на GitHub) - каналы, языки, категории, логотипы и ссылки на потоки.
Мы берём сырые данные и собираем плейлист по своим правилам (config.toml).

Только стандартная библиотека Python 3.11+, без pip-зависимостей.

Запуск:
    python build.py              # полная сборка с проверкой потоков
    python build.py --no-check   # быстро, без проверки (для проверки правил)

Результат в папке dist/:
    playlist.m3u   - весь плейлист (для OTT Play, VLC и нашего плеера)
    kids.m3u       - только детские группы
    channels.json  - то же с запасными ссылками (для нашего плеера)
    report.txt     - сводка: сколько каналов в группах, сколько отброшено
"""

from __future__ import annotations

import os
import argparse
import concurrent.futures as cf
import csv
import datetime as dt
import io
import json
import re
import socket
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path

# Сборка в облаке GitHub Actions (там переменная GITHUB_ACTIONS=true)
CLOUD = os.environ.get("GITHUB_ACTIONS") == "true"

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    sys.exit("Нужен Python 3.11 или новее (модуль tomllib).")

ROOT = Path(__file__).resolve().parent
SOURCES = {
    "database": "https://codeload.github.com/iptv-org/database/zip/refs/heads/master",
    "iptv": "https://codeload.github.com/iptv-org/iptv/zip/refs/heads/master",
}
UA_DEFAULT = "Mozilla/5.0 (Linux; Android 11) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36"
KIDS_CATS = {"kids", "animation", "education", "family"}
QUALITY_RE = re.compile(r"\((\d{3,4})[pi]\)")


# ---------------------------------------------------------------- загрузка базы

def fetch_zip(name: str, url: str, cache: Path, max_age_h: float) -> zipfile.ZipFile:
    cache.mkdir(parents=True, exist_ok=True)
    f = cache / f"{name}.zip"
    if not f.exists() or time.time() - f.stat().st_mtime > max_age_h * 3600:
        print(f"  скачиваю {name} ...", flush=True)
        req = urllib.request.Request(url, headers={"User-Agent": "iptv-playlist-builder"})
        with urllib.request.urlopen(req, timeout=120) as r:
            data = r.read()
        f.write_bytes(data)
    else:
        print(f"  {name}: беру из кэша", flush=True)
    return zipfile.ZipFile(f)


def zip_text(z: zipfile.ZipFile, suffix: str) -> str:
    for n in z.namelist():
        if n.endswith(suffix):
            return z.read(n).decode("utf-8")
    raise FileNotFoundError(suffix)


def read_csv(z: zipfile.ZipFile, name: str) -> list[dict]:
    return list(csv.DictReader(io.StringIO(zip_text(z, f"/data/{name}"))))


def parse_streams(z: zipfile.ZipFile) -> list[dict]:
    """Все ссылки на потоки из streams/*.m3u."""
    out = []
    for n in z.namelist():
        if "/streams/" not in n or not n.endswith(".m3u"):
            continue
        cur, opts = None, {}
        for line in z.read(n).decode("utf-8", "replace").splitlines():
            line = line.strip()
            if line.startswith("#EXTINF"):
                m = re.search(r'tvg-id="([^"]*)"', line)
                title = line.split(",", 1)[1] if "," in line else ""
                q = QUALITY_RE.search(title)
                cur = {
                    "tvg": m.group(1) if m else "",
                    "title": title,
                    "q": int(q.group(1)) if q else 0,
                    "geo": "[Geo-blocked]" in title,
                    "not247": "[Not 24/7]" in title,
                }
                opts = {}
            elif line.startswith("#EXTVLCOPT:http-user-agent="):
                opts["ua"] = line.split("=", 1)[1]
            elif line.startswith("#EXTVLCOPT:http-referrer="):
                opts["ref"] = line.split("=", 1)[1]
            elif line and not line.startswith("#") and cur is not None:
                if not supported_url(line):
                    cur, opts = None, {}
                    continue
                cur.update(opts)
                cur["url"] = line
                out.append(cur)
                cur, opts = None, {}
    return out


def supported_url(u: str) -> bool:
    """Только то, что наш плеер умеет показать: http(s)-потоки. Не rtmp/rtsp и не веб-страницы с плеером."""
    low = u.lower()
    if not low.startswith(("http://", "https://")):
        return False
    return not any(x in low for x in ("/iframe/", "youtube.com/", "youtu.be/", "twitch.tv/", "/embed/"))


# ---------------------------------------------------------------- отбор и группы

CYR = re.compile(r"[А-Яа-яЁёІіЇїЄєҐґ]")


def local_name_any(ch: dict, s: dict) -> str:
    """Название канала из названия потока (для сверки со списками), если оно кириллицей."""
    t = clean_title(s.get("title", ""))
    return t if CYR.search(t) else ch["name"]


def clean_title(t: str) -> str:
    """'24 Канал (1080p) [Geo-blocked]' -> '24 Канал'"""
    return re.sub(r"\s*(\(\d{3,4}[pi]\)|\[[^\]]*\])", "", t).strip()


_TR = dict(zip("абвгдеёжзийклмнопрстуфхцчшщъыьэюяіїєґ",
               ["a", "b", "v", "g", "d", "e", "e", "zh", "z", "i", "i", "k", "l", "m", "n", "o", "p", "r",
                "s", "t", "u", "f", "h", "c", "ch", "sh", "sh", "", "i", "", "e", "yu", "ya", "i", "i", "e", "g"]))


def name_key(s: str) -> str:
    """Ключ для сравнения названий: 'Muzhskoe kino' и 'Мужское кино' дают одно и то же."""
    s = "".join(_TR.get(c, c) for c in s.lower())
    s = re.sub(r"\b(hd|fhd|uhd|4k|sd|\+\d+)\b", "", s)
    for a, b in [("shch", "sh"), ("sch", "sh"), ("kh", "h"), ("ts", "c"), ("tz", "c"), ("zh", "j"),
                 ("yo", "e"), ("ye", "e"), ("ya", "a"), ("yu", "u"), ("ia", "a"), ("iu", "u"),
                 ("iy", "i"), ("yi", "i"), ("y", "i"), ("j", "i"), ("w", "v"), ("x", "ks"),
                 ("ck", "k"), ("q", "k")]:
        s = s.replace(a, b)
    s = re.sub(r"[^a-z0-9]", "", s)
    return re.sub(r"(.)\1+", r"\1", s)


def load_names(path: Path) -> dict:
    """Словарь названий. Строка 'Название' - узнаётся автоматически,
    строка 'Latin = Кириллица' - точное ручное соответствие (важнее автоматики)."""
    idx, manual = {}, {}
    if path.exists():
        for line in path.read_text("utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            if " = " in line:
                lat, ru = (x.strip() for x in line.split(" = ", 1))
                manual[lat.lower()] = ru
                continue
            k = name_key(line)
            if len(k) >= 2:
                idx.setdefault(k, line)
            k2 = name_key(re.sub(r"(?i)\b(tv|тв)\b", "", line))
            if len(k2) >= 4:
                idx.setdefault(k2, line)
    return {"auto": idx, "manual": manual}


def provider_order(path: Path) -> dict:
    """Номер канала в списке провайдера: ключ названия -> позиция (первое вхождение)."""
    pos = {}
    if path.exists():
        n = 0
        for line in path.read_text("utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                pos.setdefault(name_key(line), n)
                n += 1
    return pos


def ru_name(names: dict, lat: str) -> str | None:
    if lat.lower() in names["manual"]:
        return names["manual"][lat.lower()]
    a = names["auto"]
    return a.get(name_key(lat)) or a.get(name_key(re.sub(r"(?i)\b(tv|тв)\b", "", lat)))


def local_name(r: dict) -> str:
    """Название по-русски/по-украински, если оно есть в alt_names, иначе как в базе."""
    if CYR.search(r["name"]):
        return r["name"]
    for alt in r.get("alt_names", "").split(";"):
        if CYR.search(alt):
            return alt.strip()
    return r["name"]


def pick_group(ch: dict, langs: set, groups: list[dict]) -> str | None:
    cats = set(ch["cats"])
    for g in groups:
        if "categories" in g and not cats & set(g["categories"]):
            continue
        if "countries" in g and ch["country"] not in g["countries"]:
            continue
        if g.get("multilang") and len(langs) < 2:
            continue
        return g["name"]
    return None


def build_channels(db: zipfile.ZipFile, ip: zipfile.ZipFile, cfg: dict) -> dict:
    sel = cfg["select"]
    ru_names = load_names(ROOT / "names_ru.txt")
    blocked = {r["channel"] for r in read_csv(db, "blocklist.csv")}
    channels = {}
    for r in read_csv(db, "channels.csv"):
        channels[r["id"]] = {
            "id": r["id"],
            "name": local_name(r),
            "country": r["country"],
            "cats": [c for c in r["categories"].split(";") if c],
            "nsfw": r["is_nsfw"].upper() == "TRUE",
            "closed": bool(r["closed"]),
        }
    feeds = {}            # (channel, feed) -> {name, langs, main}
    main_feed = {}
    for r in read_csv(db, "feeds.csv"):
        key = (r["channel"], r["id"])
        area = r["broadcast_area"].split(";")
        feeds[key] = {"name": r["name"], "langs": set(filter(None, r["languages"].split(";"))),
                      "main": r["is_main"].upper() == "TRUE",
                      # регион/город, а не вся страна: s/RU-NIZ, ct/RUMOW ...
                      "regional": bool(area) and all(a.startswith(("s/", "ct/")) for a in area if a)}
        if feeds[key]["main"]:
            main_feed[r["channel"]] = r["id"]
    logos = {}
    for r in read_csv(db, "logos.csv"):
        logos.setdefault((r["channel"], r["feed"]), r["url"])
        logos.setdefault((r["channel"], ""), r["url"])

    want_c, want_l = set(sel["countries"]), set(sel["languages"])
    excl_reg = set(sel.get("exclude_regional", []))
    reg_names = set()
    rf = ROOT / "regional_ru.txt"
    if rf.exists():
        reg_names = {name_key(x) for x in rf.read_text("utf-8").splitlines() if x.strip() and not x.startswith("#")}
    excl = set(sel.get("exclude_categories", []))
    result = {}           # key "channel@feed" -> запись
    skipped = defaultdict(int)
    for s in parse_streams(ip):
        cid, _, fid = s["tvg"].partition("@")
        ch = channels.get(cid)
        if not ch:
            skipped["нет tvg-id или нет в базе"] += 1
            continue
        if ch["nsfw"] or cid in blocked or ch["closed"]:
            skipped["закрыт/запрещён"] += 1
            continue
        fid = fid or main_feed.get(cid, "")
        feed = feeds.get((cid, fid), {"name": "", "langs": set(), "main": True, "regional": False})
        langs = feed["langs"]
        ok = ch["country"] in want_c and (bool(langs & want_l) or not langs)
        if not ok and sel.get("kids_english") and set(ch["cats"]) & KIDS_CATS and "eng" in langs:
            ok = True
        if not ok:
            continue
        if name_key(ch["name"]) in reg_names or name_key(local_name_any(ch, s)) in reg_names or (
                ch["country"] in excl_reg and feed.get("regional")):
            skipped["региональный"] += 1
            continue
        if set(ch["cats"]) & excl:
            skipped["исключённая категория"] += 1
            continue
        group = pick_group(ch, langs, cfg["group"])
        if not group:
            continue
        key = f"{cid}@{fid}" if fid else cid
        rec = result.get(key)
        if rec is None:
            name = ch["name"]
            if not feed["main"] and feed["name"] and feed["name"] not in ("SD", "HD"):
                name = f'{name} {feed["name"]}'
            rec = result[key] = {
                "id": key, "name": name, "group": group, "country": ch["country"],
                "langs": sorted(langs), "logo": logos.get((cid, fid)) or logos.get((cid, ""), ""),
                "streams": [],
            }
        t = clean_title(s["title"])
        if t and CYR.search(t) and not CYR.search(rec["name"]):
            rec["name"] = t          # у потока есть кириллическое название - берём его
        if not CYR.search(rec["name"]):
            m_sfx = re.search(r"\s*(\+\d+)$", rec["name"])
            base = rec["name"][: m_sfx.start()] if m_sfx else rec["name"]
            rn = ru_name(ru_names, base)
            if rn:
                # латиница из базы -> русское/украинское название; сдвиг "+2" (часовой пояс) сохраняем
                rec["name"] = rn + (f" {m_sfx.group(1)}" if m_sfx else "")
        if all(x["url"] != s["url"] for x in rec["streams"]):
            rec["streams"].append({k: s[k] for k in ("url", "q", "geo", "not247", "ua", "ref") if k in s})
    return {"channels": result, "skipped": dict(skipped)}


# ---------------------------------------------------------------- проверка потоков

def check_one(st: dict, timeout: float) -> tuple[str, str]:
    """(ok | dead | soft, тип: hls | ts | ""). soft = таймаут/закрыто по стране."""
    headers = {"User-Agent": st.get("ua") or UA_DEFAULT}
    if st.get("ref"):
        headers["Referer"] = st["ref"]
    req = urllib.request.Request(st["url"], headers=headers)
    ctx = ssl.create_default_context()
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as r:
            ctype = (r.headers.get("Content-Type") or "").lower()
            head = r.read(4096)
            if b"#EXTM3U" in head[:1024]:
                return "ok", "hls"
            if head[:1] == b"\x47" or "mp2t" in ctype or "octet-stream" in ctype:
                return "ok", "ts"
            if "text/html" in ctype or head.lstrip()[:1] == b"<":
                return "dead", ""          # веб-страница, а не поток
            if ".m3u8" in st["url"]:
                return "dead", ""
            return "ok", ""
    except urllib.error.HTTPError as e:
        if e.code in (401, 403, 429, 451, 502, 503, 504):
            return "soft", ""
        return "dead", ""
    except (TimeoutError, socket.timeout):
        return "soft", ""
    except ssl.SSLError:
        return "soft", ""
    except urllib.error.URLError as e:
        if isinstance(e.reason, (TimeoutError, socket.timeout)):
            return "soft", ""
        return "dead", ""
    except Exception:
        return "soft", ""


def _get(url: str, st: dict, timeout: float, limit: int | None = None) -> bytes:
    headers = {"User-Agent": st.get("ua") or UA_DEFAULT}
    if st.get("ref"):
        headers["Referer"] = st["ref"]
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=timeout,
                                context=ssl.create_default_context()) as r:
        return r.read(limit) if limit else r.read()


def speed_one(st: dict, timeout: float) -> bool | None:
    """Успевает ли поток грузиться быстрее, чем показывается (HLS).
    Качаем один свежий кусок видео и сравниваем время загрузки с его длительностью.
    True - быстрый, False - тормозит, None - не удалось проверить."""
    try:
        url = st["url"]
        text = _get(url, st, timeout, 200_000).decode("utf-8", "replace")
        if "#EXT-X-STREAM-INF" in text:            # главный список: берём вариант поменьше (как ТВ-плеер на старте)
            best = None
            lines = text.splitlines()
            for i, ln in enumerate(lines):
                if ln.startswith("#EXT-X-STREAM-INF"):
                    m = re.search(r"BANDWIDTH=(\d+)", ln)
                    bw = int(m.group(1)) if m else 10**9
                    nxt = next((x.strip() for x in lines[i + 1:] if x.strip() and not x.startswith("#")), None)
                    if nxt and (best is None or bw < best[0]):
                        best = (bw, nxt)
            if not best:
                return None
            url = urllib.parse.urljoin(url, best[1])
            text = _get(url, st, timeout, 200_000).decode("utf-8", "replace")
        segs, dur = [], None
        for ln in text.splitlines():
            if ln.startswith("#EXTINF:"):
                try:
                    dur = float(ln[8:].split(",")[0])
                except ValueError:
                    dur = None
            elif ln.strip() and not ln.startswith("#") and dur:
                segs.append((dur, urllib.parse.urljoin(url, ln.strip())))
                dur = None
        if not segs:
            return None
        d, seg = segs[-2] if len(segs) > 1 else segs[-1]   # почти живой край эфира
        t0 = time.monotonic()
        data = _get(seg, st, max(timeout, d * 2), 30_000_000)
        took = time.monotonic() - t0
        if len(data) < 1000:
            return None
        return took < d * 0.7                        # запас 30%: иначе на слабом Wi-Fi будет «буферизация»
    except Exception:
        return False


def check_all(chans: dict, cfg: dict, state_file: Path) -> dict:
    c = cfg["check"]
    state = json.loads(state_file.read_text("utf-8")) if state_file.exists() else {}
    urls = {s["url"]: s for ch in chans.values() for s in ch["streams"]}
    print(f"  проверяю {len(urls)} потоков ...", flush=True)
    res = {}
    with cf.ThreadPoolExecutor(c["workers"]) as ex:
        fut = {ex.submit(check_one, s, c["timeout_sec"]): u for u, s in urls.items()}
        for i, f in enumerate(cf.as_completed(fut), 1):
            res[fut[f]] = f.result()
            if i % 200 == 0:
                print(f"    {i}/{len(urls)}", flush=True)
    # скорость: только каналы для Сони (детские, музыка) и только на ПК (из Украины, как у зрителя)
    speed_groups = tuple(c.get("speed_groups", []))
    speed = {}
    if speed_groups and not CLOUD:
        want = {s["url"]: s for ch in chans.values() if ch["group"].startswith(speed_groups)
                for s in ch["streams"] if res.get(s["url"], ("",))[0] == "ok"}
        print(f"  проверяю скорость {len(want)} потоков (детские, музыка) ...", flush=True)
        with cf.ThreadPoolExecutor(8) as ex:
            fut = {ex.submit(speed_one, s, c["timeout_sec"]): u for u, s in want.items()}
            for f in cf.as_completed(fut):
                speed[fut[f]] = f.result()
        slow = sum(1 for v in speed.values() if v is False)
        print(f"    тормозят: {slow} из {len(want)}", flush=True)
    today = dt.date.today().isoformat()
    new_state = {}
    for u, (r, kind) in res.items():
        s = state.get(u, {"dead": 0, "soft": 0, "last_ok": ""})
        if r == "ok":
            s = {"dead": 0, "soft": 0, "last_ok": today, "kind": kind}
        elif r == "dead":
            s["dead"] += 1
        elif not CLOUD:
            # «не ответил / закрыт по стране»: в облаке GitHub (сервер в США) украинские
            # каналы часто закрыты по стране - такие ответы не считаем, судим только по ПК
            s["soft"] += 1
        s["now"] = r
        if u in speed and speed[u] is not None:
            s["slow"] = not speed[u]           # в облаке скорость не меряем - остаётся прошлая отметка с ПК
        new_state[u] = s
    state_file.parent.mkdir(parents=True, exist_ok=True)
    state_file.write_text(json.dumps(new_state, ensure_ascii=False, indent=0, sort_keys=True), "utf-8")
    return new_state


def alive(st: dict, cfg: dict) -> bool:
    """Ссылка, которая ни разу не работала и не работает сейчас, - сразу вон.
    Ссылка, которая раньше работала, - терпим max_dead_runs / max_soft_runs сборок подряд."""
    c = cfg["check"]
    if st["now"] == "dead" and not st.get("last_ok"):
        return False
    if st["now"] == "soft" and not st.get("last_ok") and not CLOUD:
        return False
    return st["dead"] < c["max_dead_runs"] and st["soft"] < c["max_soft_runs"]


# ---------------------------------------------------------------- вывод

def m3u_line(ch: dict, st: dict) -> str:
    attrs = f'tvg-id="{ch["id"]}" tvg-name="{ch["name"]}" tvg-logo="{ch["logo"]}" group-title="{ch["group"]}"'
    out = [f'#EXTINF:-1 {attrs},{ch["name"]}']
    if st.get("ua"):
        out.append(f'#EXTVLCOPT:http-user-agent={st["ua"]}')
    if st.get("ref"):
        out.append(f'#EXTVLCOPT:http-referrer={st["ref"]}')
    out.append(st["url"])
    return "\n".join(out)


def write_outputs(chans: dict, cfg: dict, health: dict | None, out: Path, skipped: dict) -> None:
    out.mkdir(parents=True, exist_ok=True)
    names_in_order = cfg["output"].get("display_order", []) + [g["name"] for g in cfg["group"]]
    order = {}
    for n in names_in_order:
        order.setdefault(n, len(order))
    rank = {"ok": 0, "soft": 1, "dead": 2, None: 1}
    # одинаковое название в одной группе = один канал с запасными ссылками
    merged = {}
    for ch in chans.values():
        k = (ch["group"], ch["name"].lower())
        if k in merged:
            have = {x["url"] for x in merged[k]["streams"]}
            merged[k]["streams"] += [x for x in ch["streams"] if x["url"] not in have]
        else:
            merged[k] = ch
    final, dropped = [], 0
    for ch in merged.values():
        sts = ch["streams"]
        if health is not None:
            sts = [s for s in sts if alive(health[s["url"]], cfg)]
            if ch["group"].startswith(tuple(cfg["check"].get("speed_groups", []))):
                sts = [s for s in sts if not health[s["url"]].get("slow")]
            for s in sts:
                s["status"] = health[s["url"]]["now"]
                if health[s["url"]].get("kind"):
                    s["type"] = health[s["url"]]["kind"]
        if not sts:
            dropped += 1
            continue
        sts.sort(key=lambda s: (rank[s.get("status")], s.get("not247", False), -s.get("q", 0)))
        ch["streams"] = sts
        final.append(ch)
    prov = provider_order(ROOT / "provider_order.txt")
    big = 10 ** 6
    final.sort(key=lambda c: (order[c["group"]], prov.get(name_key(c["name"]), big), c["name"].lower()))

    head = "#EXTM3U" + (f' url-tvg="{cfg["output"]["epg_url"]}"' if cfg["output"].get("epg_url") else "")
    full = [head] + [m3u_line(c, c["streams"][0]) for c in final]
    kids = [head] + [m3u_line(c, c["streams"][0]) for c in final if c["group"].startswith("Детские")]
    (out / "playlist.m3u").write_text("\n".join(full) + "\n", "utf-8")
    (out / "kids.m3u").write_text("\n".join(kids) + "\n", "utf-8")
    meta = {"built": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
            "groups": sorted({g["name"] for g in cfg["group"]}, key=lambda n: order[n]), "channels": final}
    (out / "channels.json").write_text(json.dumps(meta, ensure_ascii=False, separators=(",", ":")), "utf-8")

    per = defaultdict(int)
    for c in final:
        per[c["group"]] += 1
    lines = [f"Сборка: {meta['built']}", f"Каналов в плейлисте: {len(final)}",
             f"Отброшено (все потоки мертвы): {dropped}", "", "По группам:"]
    lines += [f"  {g:32} {per.get(g, 0)}" for g in meta["groups"]]
    if skipped:
        lines += ["", "Не взято из базы:"] + [f"  {k}: {v}" for k, v in skipped.items()]
    if health is not None:
        cnt = defaultdict(int)
        for h in health.values():
            cnt[h["now"]] += 1
        lines += ["", f"Проверка потоков: работают {cnt['ok']}, не ответили/по стране {cnt['soft']}, мёртвые {cnt['dead']}"]
    (out / "report.txt").write_text("\n".join(lines) + "\n", "utf-8")
    print("\n".join(lines))


def main() -> None:
    ap = argparse.ArgumentParser(description="Сборщик IPTV-плейлиста")
    ap.add_argument("--no-check", action="store_true", help="не проверять потоки")
    ap.add_argument("--config", default=str(ROOT / "config.toml"))
    ap.add_argument("--out", default=str(ROOT / "dist"))
    ap.add_argument("--cache", default=str(ROOT / ".cache"))
    ap.add_argument("--cache-hours", type=float, default=6)
    a = ap.parse_args()

    cfg = tomllib.loads(Path(a.config).read_text("utf-8"))
    print("1. База iptv-org")
    db = fetch_zip("database", SOURCES["database"], Path(a.cache), a.cache_hours)
    ip = fetch_zip("iptv", SOURCES["iptv"], Path(a.cache), a.cache_hours)
    print("2. Отбор каналов и группы")
    r = build_channels(db, ip, cfg)
    health = None
    if not a.no_check:
        print("3. Проверка потоков")
        health = check_all(r["channels"], cfg, ROOT / "state" / "health.json")
    print("4. Запись плейлистов\n")
    write_outputs(r["channels"], cfg, health, Path(a.out), r["skipped"])


if __name__ == "__main__":
    main()
