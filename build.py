#!/usr/bin/env python3
"""Teknoloji Emeği Radarı: feeds.yaml'daki RSS kaynaklarını toplayıp statik site üretir.

Kullanım:
    python build.py            # çıktı: ./site
    python build.py ÇIKTI_YOLU # çıktı: verilen klasör
"""

from __future__ import annotations

import html
import http.cookiejar
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime
from pathlib import Path

import feedparser
import yaml
from jinja2 import Environment, FileSystemLoader, select_autoescape

ROOT = Path(__file__).resolve().parent
FEEDS_FILE = ROOT / "feeds.yaml"
TEMPLATES_DIR = ROOT / "templates"

TIMEOUT = 20
MAX_AGE_DAYS = 45
PAGE_LIMIT = 300
FEED_LIMIT = 100
SUMMARY_CHARS = 200
TITLE_FALLBACK_CHARS = 120
FILTER_SUMMARY_CHARS = 600  # anahtar kelime filtresi özetin ilk kaç karakterine bakar
# "Tümü" görünümünde her Bluesky hesabından en fazla kaç gönderi, kaç günlük
SOCIAL_ALL_PER_ACCOUNT = 3
SOCIAL_ALL_DAYS = 7
SOCIAL_PAGE_LIMIT = 300
# Filtre düğmelerinin sırası; feeds.yaml'daki başka kategoriler sona eklenir.
CATEGORY_ORDER = ["Haber taraması", "Sendikalar", "Analiz", "Sosyal medya"]
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

SITE_TITLE = "Teknoloji Emeği Radarı"
SITE_DESCRIPTION = (
    "Dünyada teknoloji ve oyun sektöründe örgütlenme, sendika ve işçi hakları "
    "haberleri."
)

TR_MONTHS = [
    "Ocak", "Şubat", "Mart", "Nisan", "Mayıs", "Haziran",
    "Temmuz", "Ağustos", "Eylül", "Ekim", "Kasım", "Aralık",
]

try:
    from zoneinfo import ZoneInfo

    ISTANBUL = ZoneInfo("Europe/Istanbul")
except Exception:  # tz veritabanı yoksa sabit UTC+3
    ISTANBUL = timezone(timedelta(hours=3), "Europe/Istanbul")


# --------------------------------------------------------------------------- #
# Yardımcılar
# --------------------------------------------------------------------------- #

def base_url() -> str:
    """GitHub Actions'ta Pages adresini ortam değişkenlerinden kurar."""
    repo_full = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if repo_full and "/" in repo_full:
        owner_env, repo = repo_full.split("/", 1)
        owner = (os.environ.get("GITHUB_REPOSITORY_OWNER") or owner_env).strip().lower()
        if repo.lower() == f"{owner}.github.io":
            return f"https://{owner}.github.io/"
        return f"https://{owner}.github.io/{repo}/"
    return "http://localhost:8000/"


def is_google_news(url: str) -> bool:
    return "news.google." in url


def is_bluesky(url: str) -> bool:
    return "bsky.app/" in url


def is_hackernews(url: str) -> bool:
    return "hnrss.org/" in url


BSKY_NOISE = re.compile(r"\[contains quote post or other embedded content\]", re.I)


# --------------------------------------------------------------------------- #
# Anahtar kelime filtresi (feeds.yaml'da isteğe bağlı `filter: labor|tech|both`)
# Sonu * ile biten kelimeler önek olarak eşleşir; diğerleri tam kelime olmalı.
# --------------------------------------------------------------------------- #

LABOR_KEYWORDS = [
    "union", "unions", "unionize*", "unionise*", "unionization", "unionisation",
    "strike", "strikes", "striking", "walkout*", "picket*", "layoff*", "laid off",
    "lay off", "redundanc*", "job cuts", "organizing", "organising", "organize",
    "organise", "collective bargaining", "union contract", "first contract", "NLRB",
    "union-bust*", "union bust*", "workers", "worker rights", "labor", "labour",
    "severance",
]
TECH_KEYWORDS = [
    "tech", "technology", "software", "developer*", "engineer*", "programmer*",
    "Google", "Alphabet", "Amazon", "Microsoft", "Meta", "Apple", "Netflix", "Tesla",
    "Uber", "TikTok", "OpenAI", "Anthropic", "Nvidia", "Salesforce", "IBM",
    "Activision", "Blizzard", "Ubisoft", "Rockstar", "EA", "Sony", "Nintendo", "Xbox",
    "PlayStation", "video game*", "game studio*", "game dev*", "gaming",
    "Silicon Valley", "startup*", "content moderat*", "data labeler*", "data workers",
    "gig workers", "platform workers", "artificial intelligence", "generative AI",
]
# Yalnızca bu ifadelerden gelen "emek" eşleşmeleri sayılmaz.
LABOR_EXCLUDE_PHRASES = [
    "European Union", "Soviet Union", "credit union", "airstrike", "air strike",
    "drone strike", "military strike", "strike a deal", "striking a balance",
    # aynı ifadelerin çekimli halleri
    "airstrikes", "air strikes", "drone strikes", "military strikes",
    "strikes a deal", "striking a deal", "strike a balance", "strikes a balance",
]


def _keyword_regex(words: list[str]) -> re.Pattern:
    parts = []
    for w in words:
        prefix = w.endswith("*")
        body = r"\s+".join(re.escape(x) for x in w.rstrip("*").split())
        parts.append(r"\b" + body + (r"\w*" if prefix else r"\b"))
    return re.compile("|".join(parts), re.IGNORECASE)


LABOR_RE = _keyword_regex(LABOR_KEYWORDS)
TECH_RE = _keyword_regex(TECH_KEYWORDS)
AI_RE = re.compile(r"\bAI\b")  # büyük harfle ve tek başına "AI"
LABOR_EXCLUDE_RE = re.compile(
    "|".join(r"\b" + r"\s+".join(re.escape(x) for x in p.split()) + r"\b" for p in LABOR_EXCLUDE_PHRASES),
    re.IGNORECASE,
)
FILTERS = {"labor", "tech", "both"}


def matches_labor(text: str) -> bool:
    # Hariç tutulan ifadeleri çıkar; geriye başka emek kelimesi kalıyorsa eşleşir.
    return bool(LABOR_RE.search(LABOR_EXCLUDE_RE.sub(" ", text)))


def matches_tech(text: str) -> bool:
    return bool(TECH_RE.search(text) or AI_RE.search(text))


def passes_filter(kind: str | None, text: str) -> bool:
    if not kind:
        return True
    if kind == "labor":
        return matches_labor(text)
    if kind == "tech":
        return matches_tech(text)
    return matches_labor(text) and matches_tech(text)  # both


def strip_html(text: str) -> str:
    text = re.sub(r"(?is)<(script|style)\b.*?</\1>", " ", text or "")
    text = re.sub(r"(?s)<[^>]+>", " ", text)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def shorten(text: str, limit: int = SUMMARY_CHARS) -> str:
    """Metni kelime sınırında keser, kısaltıldıysa sonuna "…" ekler."""
    if len(text) <= limit:
        return text
    cut = text[:limit]
    if " " in cut[limit // 2:]:
        cut = cut[: cut.rfind(" ")]
    return cut.rstrip(" ,.;:-–—") + "…"


def normalize_title(title: str) -> str:
    t = unicodedata.normalize("NFKC", title).lower()
    t = "".join(ch if (ch.isalnum() or ch.isspace()) else " " for ch in t)
    return re.sub(r"\s+", " ", t).strip()


def tr_date(dt: datetime) -> str:
    d = dt.astimezone(ISTANBUL)
    return f"{d.day} {TR_MONTHS[d.month - 1]} {d.year}"


def tr_datetime(dt: datetime) -> str:
    d = dt.astimezone(ISTANBUL)
    return f"{tr_date(d)}, {d:%H:%M}"


def entry_datetime(entry) -> datetime | None:
    for key in ("published_parsed", "updated_parsed", "created_parsed"):
        st = entry.get(key)
        if st:
            try:
                # feedparser tarihleri UTC struct_time olarak verir
                return datetime(*st[:6], tzinfo=timezone.utc)
            except (TypeError, ValueError, OverflowError):
                continue
    return None


# --------------------------------------------------------------------------- #
# Toplama
# --------------------------------------------------------------------------- #

def download(url: str) -> bytes:
    """Tarayıcı gibi indirir. Çerez kullanır (bazı siteler çerezsiz yönlendirme döngüsüne girer);
    429/5xx yanıtlarında kısa bir beklemeyle iki kez daha dener."""
    opener = urllib.request.build_opener(
        urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar())
    )
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/atom+xml, application/xml;q=0.9, text/xml;q=0.8, */*;q=0.5",
            "Accept-Language": "tr,en;q=0.8",
        },
    )
    for attempt in range(3):
        try:
            with opener.open(req, timeout=TIMEOUT) as resp:
                return resp.read()
        except urllib.error.HTTPError as exc:
            if attempt < 2 and (exc.code == 429 or exc.code >= 500):
                time.sleep(5 * (attempt + 1))
                continue
            raise
    raise RuntimeError("unreachable")


def fetch(feed: dict) -> tuple[dict, list[dict] | None, str | None]:
    """Bir kaynağı indirir. (feed, öğeler, hata) döndürür; hiçbir zaman istisna fırlatmaz."""
    try:
        parsed = feedparser.parse(download(feed["url"]))
        if not parsed.entries:
            reason = "Hiç öğe yok"
            if parsed.bozo:
                reason += f" (ayrıştırma hatası: {type(parsed.bozo_exception).__name__})"
            return feed, None, reason
        return feed, parse_entries(feed, parsed.entries), None
    except Exception as exc:  # ağ, HTTP, zaman aşımı, ayrıştırma...
        msg = str(exc) or type(exc).__name__
        return feed, None, f"{type(exc).__name__}: {msg}"[:200]


def parse_entries(feed: dict, entries) -> list[dict]:
    gn = is_google_news(feed["url"])
    bsky = is_bluesky(feed["url"])
    hn = is_hackernews(feed["url"])
    items = []
    for e in entries:
        link = (e.get("link") or "").strip()
        dt = entry_datetime(e)
        if not link or dt is None:
            continue

        source = feed["name"]
        summary_raw = e.get("summary") or ""
        if not summary_raw and e.get("content"):
            summary_raw = e["content"][0].get("value", "")
        summary = strip_html(summary_raw)
        title = strip_html(e.get("title", ""))
        # Filtre başlık + özetin girişine bakar. Bazı beslemeler (ör. Labor Notes) tam metnin
        # sonuna "son yazılar" listesi ekliyor; oradaki kelimeler yanlış eşleşme yaratmasın.
        match_text = f"{title} {summary[:FILTER_SUMMARY_CHARS]}"
        comments = ""
        if hn:
            source = "Hacker News"
            comments = (e.get("comments") or "").strip()
            summary = ""  # hnrss açıklaması yalnızca bağlantı/puan bilgisidir
            match_text = title
        if bsky:
            summary = re.sub(r"\s+", " ", BSKY_NOISE.sub(" ", summary)).strip()
            title = re.sub(r"\s+", " ", BSKY_NOISE.sub(" ", title)).strip()
            source = re.sub(r"\s*\(Bluesky\)\s*$", "", source, flags=re.I)

        # Başlıksız öğeler (ör. Bluesky gönderileri): metnin ilk 120 karakteri başlık olur.
        if not title or normalize_title(title) == normalize_title(summary):
            if not summary:
                continue
            title = shorten(summary, TITLE_FALLBACK_CHARS)
            summary = ""  # aynı metni ikinci kez göstermeyelim

        if gn:
            publisher = ""
            src = e.get("source")
            if isinstance(src, dict):
                publisher = (src.get("title") or "").strip()
            if " - " in title:
                head, tail = title.rsplit(" - ", 1)
                if not publisher or tail.strip() == publisher:
                    publisher = publisher or tail.strip()
                    title = head.strip()
            source = publisher or "Google Haberler"
            # Google Haberler özetleri yalnızca başlık + yayıncı tekrarıdır.
            summary = ""

        items.append({
            "title": title,
            "link": link,
            "source": source,
            "feed_url": feed["url"],
            "category": feed["category"],
            "dt": dt,
            "summary": shorten(summary) if summary else "",
            "is_gn": gn,
            "is_bsky": bsky,
            "is_social": bsky or hn,  # "Tümü"de kaynak başına sınırlanır
            "badge": "Bluesky" if bsky else ("HN" if hn else ""),
            "comments": comments,
            "match_text": match_text,
            "in_all": True,  # "Tümü" görünümünde gösterilsin mi
        })
    return items


def dedupe(items: list[dict]) -> list[dict]:
    # Google Haberler olmayan kopyalar önce gelsin ki tercih edilsinler.
    ordered = sorted(items, key=lambda i: (i["is_gn"], -i["dt"].timestamp()))
    seen_links: set[str] = set()
    seen_titles: set[str] = set()
    out = []
    for it in ordered:
        key_t = normalize_title(it["title"])
        if it["link"] in seen_links or (key_t and key_t in seen_titles):
            continue
        seen_links.add(it["link"])
        if key_t:
            seen_titles.add(key_t)
        out.append(it)
    return out


# --------------------------------------------------------------------------- #
# Çıktılar
# --------------------------------------------------------------------------- #

ATOM_NS = "http://www.w3.org/2005/Atom"


def write_rss(path: Path, items: list[dict], base: str, now: datetime) -> None:
    ET.register_namespace("atom", ATOM_NS)
    rss = ET.Element("rss", {"version": "2.0"})
    ch = ET.SubElement(rss, "channel")
    ET.SubElement(ch, "title").text = SITE_TITLE
    ET.SubElement(ch, "link").text = base
    ET.SubElement(ch, "description").text = SITE_DESCRIPTION
    ET.SubElement(ch, "language").text = "tr"
    ET.SubElement(ch, "lastBuildDate").text = format_datetime(now)
    ET.SubElement(ch, "generator").text = "Teknoloji Emeği Radarı build.py"
    ET.SubElement(ch, f"{{{ATOM_NS}}}link", {
        "href": base + "feed.xml", "rel": "self", "type": "application/rss+xml",
    })
    for it in items:
        el = ET.SubElement(ch, "item")
        ET.SubElement(el, "title").text = it["title"]
        ET.SubElement(el, "link").text = it["link"]
        ET.SubElement(el, "guid", {"isPermaLink": "true"}).text = it["link"]
        ET.SubElement(el, "pubDate").text = format_datetime(it["dt"])
        ET.SubElement(el, "category").text = it["category"]
        ET.SubElement(el, "source", {"url": it["feed_url"]}).text = it["source"]
        if it["summary"]:
            ET.SubElement(el, "description").text = it["summary"]
    tree = ET.ElementTree(rss)
    ET.indent(tree, space="  ")
    tree.write(path, encoding="utf-8", xml_declaration=True)


def write_opml(path: Path, feeds: list[dict], now: datetime) -> None:
    opml = ET.Element("opml", {"version": "2.0"})
    head = ET.SubElement(opml, "head")
    ET.SubElement(head, "title").text = f"{SITE_TITLE} kaynakları"
    ET.SubElement(head, "dateCreated").text = format_datetime(now)
    body = ET.SubElement(opml, "body")
    groups: dict[str, ET.Element] = {}
    for f in feeds:
        cat = f["category"]
        if cat not in groups:
            groups[cat] = ET.SubElement(body, "outline", {"text": cat, "title": cat})
        ET.SubElement(groups[cat], "outline", {
            "type": "rss", "text": f["name"], "title": f["name"], "xmlUrl": f["url"],
        })
    tree = ET.ElementTree(opml)
    ET.indent(tree, space="  ")
    tree.write(path, encoding="utf-8", xml_declaration=True)


def write_html(path: Path, items, feeds, failed, base, now) -> None:
    env = Environment(
        loader=FileSystemLoader(TEMPLATES_DIR),
        autoescape=select_autoescape(["html", "j2"]),
        trim_blocks=True,
        lstrip_blocks=True,
    )
    seen = list(dict.fromkeys(f["category"] for f in feeds))
    categories = [c for c in CATEGORY_ORDER if c in seen] + [c for c in seen if c not in CATEGORY_ORDER]
    page = env.get_template("index.html.j2").render(
        title=SITE_TITLE,
        description=SITE_DESCRIPTION,
        items=[{**it, "date_tr": tr_date(it["dt"]), "date_iso": it["dt"].isoformat()} for it in items],
        categories=categories,
        failed=failed,
        feed_count=len(feeds),
        feed_url=base + "feed.xml",
        opml_url=base + "feeds.opml",
        updated=tr_datetime(now),
        updated_iso=now.isoformat(),
    )
    path.write_text(page, encoding="utf-8")


# --------------------------------------------------------------------------- #

def main(argv: list[str]) -> int:
    out_dir = Path(argv[1]).resolve() if len(argv) > 1 else ROOT / "site"
    out_dir.mkdir(parents=True, exist_ok=True)

    feeds = yaml.safe_load(FEEDS_FILE.read_text(encoding="utf-8"))["feeds"]
    base = base_url()
    now = datetime.now(timezone.utc).replace(microsecond=0)
    cutoff = now - timedelta(days=MAX_AGE_DAYS)

    all_items: list[dict] = []
    failed: list[dict] = []
    filter_stats: list[tuple] = []
    # Google Haberler aynı anda çok istek gelince 429 döndürür: onları sırayla,
    # aralarında kısa bir beklemeyle çek; diğer kaynakları paralel çek.
    gn_feeds = [f for f in feeds if is_google_news(f["url"])]
    other_feeds = [f for f in feeds if not is_google_news(f["url"])]

    def fetch_gn_sequential():
        out = []
        for i, f in enumerate(gn_feeds):
            if i:
                time.sleep(2)
            out.append(fetch(f))
        return out

    with ThreadPoolExecutor(max_workers=8) as pool:
        gn_future = pool.submit(fetch_gn_sequential)
        other_results = list(pool.map(fetch, other_feeds))
        gn_results = gn_future.result()
    by_url = {r[0]["url"]: r for r in gn_results + other_results}
    results = [by_url[f["url"]] for f in feeds]
    for feed, items, err in results:
        if err:
            failed.append({"name": feed["name"], "url": feed["url"], "reason": err})
            print(f"  ✗ {feed['name']}: {err}")
            continue
        kind = (feed.get("filter") or "").strip().lower() or None
        if kind and kind not in FILTERS:
            print(f"  ! {feed['name']}: bilinmeyen filtre '{kind}', filtre uygulanmadı")
            kind = None
        fetched = len(items)
        if kind:
            items = [i for i in items if passes_filter(kind, i["match_text"])]
        recent = [i for i in items if cutoff <= i["dt"] <= now + timedelta(days=1)]
        if kind:
            filter_stats.append((feed["name"], kind, fetched, len(items), len(recent)))
            print(f"  ✓ {feed['name']}: {fetched} öğe çekildi, filtreden ({kind}) {len(items)} geçti, "
                  f"{len(recent)} son {MAX_AGE_DAYS} gün")
        else:
            print(f"  ✓ {feed['name']}: {fetched} öğe, {len(recent)} son {MAX_AGE_DAYS} gün")
        all_items.extend(recent)

    items = sorted(dedupe(all_items), key=lambda i: i["dt"], reverse=True)

    # Sosyal medya (Bluesky, Hacker News) gürültülü: "Tümü"de her kaynaktan son 7 günün
    # en fazla 3 öğesi.
    # "Sosyal medya" filtresi 45 gün içindeki tüm gönderileri gösterir.
    news = [i for i in items if not i["is_social"]][:PAGE_LIMIT]
    social = [i for i in items if i["is_social"]][:SOCIAL_PAGE_LIMIT]
    social_cutoff = now - timedelta(days=SOCIAL_ALL_DAYS)
    per_account: dict[str, int] = {}
    for it in social:  # en yeniden eskiye
        n = per_account.get(it["feed_url"], 0)
        it["in_all"] = it["dt"] >= social_cutoff and n < SOCIAL_ALL_PER_ACCOUNT
        if it["in_all"]:
            per_account[it["feed_url"]] = n + 1
    page_items = sorted(news + social, key=lambda i: i["dt"], reverse=True)
    rss_items = [i for i in page_items if i["in_all"]][:FEED_LIMIT]

    write_html(out_dir / "index.html", page_items, feeds, failed, base, now)
    write_rss(out_dir / "feed.xml", rss_items, base, now)
    write_opml(out_dir / "feeds.opml", feeds, now)

    if filter_stats:
        print("Filtre özeti (çekilen -> geçen -> son 45 gün):")
        for name, kind, fetched, kept, recent_n in filter_stats:
            print(f"  {name} [{kind}]: {fetched} -> {kept} -> {recent_n}")
    print(
        f"Bitti: sayfada {len(page_items)} öğe ({len(news)} haber, {len(social)} sosyal medya; "
        f"Tümü görünümünde {sum(i['in_all'] for i in page_items)}), feed.xml'de {len(rss_items)} öğe, "
        f"{len(feeds) - len(failed)}/{len(feeds)} kaynak çalıştı. Adres: {base} -> {out_dir}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
