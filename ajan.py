import datetime
import html
from html.parser import HTMLParser
import json
import os
import re
import smtplib
import time
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36"
)
REQUEST_TIMEOUT = 30
GEMINI_TIMEOUT = 180
MAX_TOTAL_ITEMS = 60
MAX_DESC_LEN = 200
MAX_PAGE_TEXT = 1500
MAX_SELECTED_TOTAL = 10
MAX_SELECTED_PER_INTEREST = 3

TR_TZ = datetime.timezone(datetime.timedelta(hours=3))


def log(message: str) -> None:
    print(message, flush=True)


def fetch_bytes(url: str, timeout: int = REQUEST_TIMEOUT, retries: int = 2) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    last_err = None
    for attempt in range(retries + 1):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read()
        except Exception as err:
            last_err = err
            if attempt < retries:
                time.sleep(2)
    raise last_err


def decode_content(data: bytes, force_win1254: bool = False) -> str:
    if force_win1254:
        return data.decode("windows-1254", errors="replace")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("windows-1254", errors="replace")


def clean_whitespace(text: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(text or "")).strip()


def truncate(text: str, limit: int) -> str:
    text = clean_whitespace(text)
    if len(text) <= limit:
        return text
    return text[: limit - 3].rstrip() + "..."


class ResmiGazeteParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.in_fihrist_item = False
        self.item_depth = 0
        self.in_link = False
        self.current_href = ""
        self.current_text_parts: list[str] = []
        self.items: list[tuple[str, str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_dict = dict(attrs)
        if tag == "div":
            cls = attr_dict.get("class") or ""
            if "fihrist-item" in cls.split():
                self.in_fihrist_item = True
                self.item_depth = 1
            elif self.in_fihrist_item:
                self.item_depth += 1
        elif tag == "a" and self.in_fihrist_item:
            self.in_link = True
            self.current_href = attr_dict.get("href") or ""
            self.current_text_parts = []

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self.in_link:
            title = clean_whitespace("".join(self.current_text_parts))
            title = re.sub(r"^[–\-—\s]+", "", title).strip()
            href = self.current_href.strip()
            if title and href:
                if href.startswith("/"):
                    href = "https://www.resmigazete.gov.tr" + href
                elif not href.startswith("http"):
                    href = "https://www.resmigazete.gov.tr/" + href.lstrip("/")
                self.items.append((title, href))
            self.in_link = False
            self.current_href = ""
            self.current_text_parts = []
        elif tag == "div" and self.in_fihrist_item:
            self.item_depth -= 1
            if self.item_depth <= 0:
                self.in_fihrist_item = False
                self.item_depth = 0

    def handle_data(self, data: str) -> None:
        if self.in_link:
            self.current_text_parts.append(data)


class TextExtractor(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.skip_depth = 0
        self.parts: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in ("script", "style", "noscript", "head", "svg"):
            self.skip_depth += 1

    def handle_endtag(self, tag: str) -> None:
        if tag in ("script", "style", "noscript", "head", "svg") and self.skip_depth > 0:
            self.skip_depth -= 1

    def handle_data(self, data: str) -> None:
        if self.skip_depth == 0:
            cleaned = data.strip()
            if cleaned:
                self.parts.append(cleaned)


def strip_html(raw_html: str) -> str:
    parser = TextExtractor()
    parser.feed(raw_html)
    return clean_whitespace(" ".join(parser.parts))


def read_lines_file(path: str) -> list[str]:
    if not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8") as f:
        return [line.strip() for line in f if line.strip() and not line.strip().startswith("#")]


def parse_rss_items(xml_bytes: bytes, source_name: str, limit: int) -> list[dict]:
    items: list[dict] = []
    root = ET.fromstring(xml_bytes)

    channel_items = root.findall(".//item")
    if channel_items:
        for el in channel_items[:limit]:
            title = clean_whitespace(el.findtext("title") or "")
            link = (el.findtext("link") or "").strip()
            pub_date = clean_whitespace(el.findtext("pubDate") or el.findtext("{http://purl.org/dc/elements/1.1/}date") or "")
            desc_raw = el.findtext("description") or ""
            desc = truncate(strip_html(desc_raw), MAX_DESC_LEN)
            if title and link:
                items.append({
                    "title": title,
                    "link": link,
                    "date": pub_date,
                    "source": source_name,
                    "description": desc,
                })
        return items

    # Atom fallback
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entries = root.findall(".//atom:entry", ns)
    for el in entries[:limit]:
        title = clean_whitespace(el.findtext("atom:title", default="", namespaces=ns))
        link_el = el.find("atom:link", ns)
        link = (link_el.attrib.get("href", "") if link_el is not None else "").strip()
        pub_date = clean_whitespace(
            el.findtext("atom:updated", default="", namespaces=ns)
            or el.findtext("atom:published", default="", namespaces=ns)
        )
        summary_raw = (
            el.findtext("atom:summary", default="", namespaces=ns)
            or el.findtext("atom:content", default="", namespaces=ns)
        )
        desc = truncate(strip_html(summary_raw), MAX_DESC_LEN)
        if title and link:
            items.append({
                "title": title,
                "link": link,
                "date": pub_date,
                "source": source_name,
                "description": desc,
            })
    return items


def fetch_resmi_gazete(today_str: str) -> tuple[list[dict], str]:
    url = f"https://www.resmigazete.gov.tr/fihrist?tarih={today_str}"
    log("Resmî Gazete okunuyor...")
    try:
        data = fetch_bytes(url)
        html_text = decode_content(data, force_win1254=False)
        parser = ResmiGazeteParser()
        parser.feed(html_text)
        items = [
            {
                "title": title,
                "link": link,
                "date": today_str,
                "source": "Resmî Gazete",
                "description": "",
            }
            for title, link in parser.items
        ]
        log(f"Resmî Gazete: {len(items)} madde alındı")
        return items, f"{len(items)} madde"
    except Exception as err:
        log(f"Resmî Gazete hatası: {err}")
        return [], f"Hata: {err}"


def fetch_ogm_rss() -> tuple[list[dict], str]:
    url = "https://ogm.meb.gov.tr/meb_iys_dosyalar/xml/rss_duyurular.xml"
    log("OGM duyuruları okunuyor...")
    try:
        data = fetch_bytes(url)
        items = parse_rss_items(data, "OGM", 15)
        log(f"OGM: {len(items)} madde alındı")
        return items, f"{len(items)} madde"
    except Exception as err:
        log(f"OGM hatası: {err}")
        return [], f"Hata: {err}"


def fetch_google_news(interests: list[str]) -> tuple[list[dict], list[tuple[str, str]]]:
    all_items: list[dict] = []
    statuses: list[tuple[str, str]] = []
    for interest in interests:
        encoded = urllib.parse.quote(interest)
        url = f"https://news.google.com/rss/search?q={encoded}+when:1d&hl=tr&gl=TR&ceid=TR:tr"
        label = f"Google Haberler ({interest})"
        log(f"{label} okunuyor...")
        try:
            data = fetch_bytes(url)
            items = parse_rss_items(data, f"Google Haberler: {interest}", 5)
            all_items.extend(items)
            log(f"{label}: {len(items)} madde alındı")
            statuses.append((label, f"{len(items)} madde"))
        except Exception as err:
            log(f"{label} hatası: {err}")
            statuses.append((label, f"Hata: {err}"))
    return all_items, statuses


def fetch_extra_rss(urls: list[str]) -> tuple[list[dict], list[tuple[str, str]]]:
    all_items: list[dict] = []
    statuses: list[tuple[str, str]] = []
    for url in urls:
        parsed = urllib.parse.urlparse(url)
        source_name = parsed.netloc or url
        label = f"RSS ({source_name})"
        log(f"{label} okunuyor...")
        try:
            data = fetch_bytes(url)
            items = parse_rss_items(data, source_name, 10)
            all_items.extend(items)
            log(f"{label}: {len(items)} madde alındı")
            statuses.append((label, f"{len(items)} madde"))
        except Exception as err:
            log(f"{label} hatası: {err}")
            statuses.append((label, f"Hata: {err}"))
    return all_items, statuses


def get_previous_issue_links(repo: str, token: str) -> set[str]:
    if not repo or not token:
        return set()
    log("Önceki issue bağlantıları kontrol ediliyor...")
    url = f"https://api.github.com/repos/{repo}/issues?state=all&per_page=7"
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "User-Agent": USER_AGENT,
        },
    )
    links: set[str] = set()
    try:
        with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as resp:
            issues = json.loads(resp.read().decode("utf-8"))
        for issue in issues:
            body = issue.get("body") or ""
            for match in re.findall(r"https?://[^\s\)\]>\"']+", body):
                links.add(match.rstrip(".,;:"))
        log(f"Önceki issue'lardan {len(links)} bağlantı bulundu")
    except Exception as err:
        log(f"Önceki issue okunamadı: {err}")
    return links


def deduplicate_and_limit(items: list[dict], seen_links: set[str]) -> list[dict]:
    result: list[dict] = []
    local_seen = set(seen_links)
    for item in items:
        link = item["link"].strip().rstrip(".,;:")
        if not link or link in local_seen:
            continue
        local_seen.add(link)
        item["description"] = truncate(item.get("description", ""), MAX_DESC_LEN)
        result.append(item)
        if len(result) >= MAX_TOTAL_ITEMS:
            break
    return result


def call_gemini_single_model(model: str, api_key: str, prompt: str) -> str:
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
    payload = json.dumps({"contents": [{"parts": [{"text": prompt}]}]}).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        method="POST",
        headers={
            "x-goog-api-key": api_key,
            "Content-Type": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=GEMINI_TIMEOUT) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    candidates = data.get("candidates") or []
    if not candidates:
        raise RuntimeError(f"Gemini boş yanıt döndürdü: {data}")
    parts = (candidates[0].get("content") or {}).get("parts") or []
    text = "".join(p.get("text", "") for p in parts if isinstance(p, dict))
    if not text.strip():
        raise RuntimeError("Gemini yanıtında metin bulunamadı.")
    return text


def call_gemini(prompt: str, api_key: str, primary_model: str, fallback_model: str) -> tuple[str | None, str, str]:
    last_err = ""
    for attempt in range(3):
        try:
            log(f"Gemini çağrılıyor ({primary_model}, deneme {attempt + 1}/3)...")
            text = call_gemini_single_model(primary_model, api_key, prompt)
            return text, primary_model, ""
        except Exception as err:
            last_err = str(err)
            log(f"Gemini hatası ({primary_model}): {err}")
            if attempt < 2:
                log("20 saniye bekleniyor...")
                time.sleep(20)

    if fallback_model and fallback_model != primary_model:
        try:
            log(f"Yedek Gemini modeli çağrılıyor ({fallback_model})...")
            text = call_gemini_single_model(fallback_model, api_key, prompt)
            return text, fallback_model, f"Birincil model başarısız oldu ({last_err}); yedek kullanıldı."
        except Exception as err:
            last_err = f"Birincil ({primary_model}): {last_err} | Yedek ({fallback_model}): {err}"
            log(f"Yedek model hatası: {err}")

    return None, "", last_err


def extract_json_array(text: str) -> list[dict] | None:
    start = text.find("[")
    end = text.rfind("]")
    if start == -1 or end == -1 or end <= start:
        return None
    snippet = text[start : end + 1]
    try:
        parsed = json.loads(snippet)
        return parsed if isinstance(parsed, list) else None
    except json.JSONDecodeError:
        return None


def fetch_article_text(url: str) -> str:
    try:
        data = fetch_bytes(url, timeout=REQUEST_TIMEOUT, retries=2)
        is_rg_old = "resmigazete.gov.tr/eskiler/" in url.lower()
        raw_html = decode_content(data, force_win1254=is_rg_old)
        text = strip_html(raw_html)
        return text[:MAX_PAGE_TEXT]
    except Exception as err:
        log(f"Sayfa açılamadı ({url}): {err}")
        return ""


def build_source_status_md(statuses: list[tuple[str, str]], model_info: str = "") -> str:
    lines = ["", "## Kaynak durumu"]
    if model_info:
        lines.append(f"- **Kullanılan Gemini modeli:** {model_info}")
    for name, status in statuses:
        lines.append(f"- **{name}:** {status}")
    return "\n".join(lines)


def markdown_to_simple_html(md_text: str) -> str:
    escaped = html.escape(md_text)
    lines: list[str] = []
    for line in escaped.splitlines():
        if line.startswith("### "):
            lines.append(f"<h3>{line[4:]}</h3>")
        elif line.startswith("## "):
            lines.append(f"<h2>{line[3:]}</h2>")
        else:
            line = re.sub(
                r"\*\[([^\]]+)\]\((https?://[^\)]+)\)\*",
                r'<a href="\2"><em>\1</em></a>',
                line,
            )
            line = re.sub(
                r"\[([^\]]+)\]\((https?://[^\)]+)\)",
                r'<a href="\2">\1</a>',
                line,
            )
            line = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", line)
            if line.strip().startswith("- "):
                lines.append(f"<p>&bull; {line.strip()[2:]}</p>")
            elif line.strip():
                lines.append(f"<p>{line}</p>")
    return (
        "<html><body style='font-family: Arial, sans-serif; line-height: 1.5; color: #222;'>"
        + "\n".join(lines)
        + "</body></html>"
    )


def create_github_issue(repo: str, token: str, owner: str, title: str, body: str) -> str:
    if not repo or not token:
        log("GITHUB_REPOSITORY veya GITHUB_TOKEN eksik; issue açılamadı.")
        return ""
    log("GitHub issue açılıyor...")
    url = f"https://api.github.com/repos/{repo}/issues"
    payload_dict: dict = {"title": title, "body": body}
    if owner:
        payload_dict["assignees"] = [owner]
    payload = json.dumps(payload_dict).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        method="POST",
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as resp:
            result = json.loads(resp.read().decode("utf-8"))
        issue_url = result.get("html_url", "")
        log(f"Issue açıldı: {issue_url}")
        return issue_url
    except Exception as err:
        log(f"Issue açılamadı: {err}")
        return ""


def send_gmail(subject: str, md_body: str, issue_url: str) -> None:
    address = os.environ.get("GMAIL_ADDRESS", "").strip()
    app_password = os.environ.get("GMAIL_APP_PASSWORD", "").replace(" ", "").strip()
    if not address or not app_password:
        log("GMAIL_ADDRESS veya GMAIL_APP_PASSWORD tanımlı değil; e-posta atlandı.")
        return

    log("E-posta gönderiliyor...")
    full_md = md_body
    if issue_url:
        full_md += f"\n\n---\nIssue bağlantısı: [{issue_url}]({issue_url})"

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = address
    msg["To"] = address
    msg.attach(MIMEText(full_md, "plain", "utf-8"))
    msg.attach(MIMEText(markdown_to_simple_html(full_md), "html", "utf-8"))

    try:
        with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=30) as server:
            server.login(address, app_password)
            server.sendmail(address, [address], msg.as_string())
        log("E-posta başarıyla gönderildi.")
    except Exception as err:
        log(f"E-posta gönderilemedi: {err}")


def main() -> None:
    now_tr = datetime.datetime.now(TR_TZ)
    today_iso = now_tr.strftime("%Y-%m-%d")
    today_tr = now_tr.strftime("%d.%m.%Y")
    issue_title = f"Günlük bülten - {today_tr}"

    gemini_api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    primary_model = os.environ.get("GEMINI_MODEL", "gemini-4-hydrogen").strip() or "gemini-4-hydrogen"
    fallback_model = os.environ.get("GEMINI_FALLBACK_MODEL", "gemini-3.8-flash").strip() or "gemini-3.8-flash"
    github_repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    github_token = os.environ.get("GITHUB_TOKEN", "").strip()
    github_owner = os.environ.get("GITHUB_REPOSITORY_OWNER", "").strip()

    log("İlgi alanları okunuyor...")
    interests = read_lines_file("ilgi_alanlari.txt")
    if not interests:
        log("ilgi_alanlari.txt bulunamadı veya boş.")
        return

    extra_rss = read_lines_file("kaynaklar.txt")

    source_statuses: list[tuple[str, str]] = []
    raw_items: list[dict] = []

    rg_items, rg_status = fetch_resmi_gazete(today_iso)
    raw_items.extend(rg_items)
    source_statuses.append(("Resmî Gazete", rg_status))

    ogm_items, ogm_status = fetch_ogm_rss()
    raw_items.extend(ogm_items)
    source_statuses.append(("OGM", ogm_status))

    gn_items, gn_statuses = fetch_google_news(interests)
    raw_items.extend(gn_items)
    source_statuses.extend(gn_statuses)

    if extra_rss:
        rss_items, rss_statuses = fetch_extra_rss(extra_rss)
        raw_items.extend(rss_items)
        source_statuses.extend(rss_statuses)

    previous_links = get_previous_issue_links(github_repo, github_token)
    items = deduplicate_and_limit(raw_items, previous_links)
    log(f"Tekilleştirme ve filtre sonrası toplam {len(items)} madde hazır.")

    if not items:
        body = "Bugün kaynaklarda yeni bir madde bulunamadı.\n" + build_source_status_md(source_statuses)
        issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, body)
        send_gmail(issue_title, body, issue_url)
        return

    if not gemini_api_key:
        err_msg = "GEMINI_API_KEY tanımlı değil."
        log(err_msg)
        headings = "\n".join(f"- {it['title']} ({it['source']})" for it in items[:20])
        body = (
            f"## Gemini'ye ulaşılamadı\n\nHata: {err_msg}\n\n"
            f"### Toplanan başlıklar (ilk 20)\n{headings}\n"
            + build_source_status_md(source_statuses)
        )
        issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, body)
        send_gmail(issue_title, body, issue_url)
        return

    # 1. Gemini çağrısı: Seçim
    list_lines = []
    for idx, it in enumerate(items):
        list_lines.append(
            f"{idx}. Başlık: {it['title']} | Kaynak: {it['source']} | "
            f"Tarih: {it['date']} | Açıklama: {it['description']}"
        )
    selection_prompt = (
        "Sen bir günlük bülten editörüsün. Aşağıdaki ilgi alanları için verilen haber/duyuru listesinden "
        f"her ilgi alanı için en ilgili en fazla {MAX_SELECTED_PER_INTEREST} madde seç "
        f"(tüm ilgi alanları toplamında en fazla {MAX_SELECTED_TOTAL} madde).\n"
        "Listede olmayan madde uydurma. Yalnızca şu JSON biçiminde cevap ver:\n"
        '[{"ilgi_alani": "...", "maddeler": [numara, numara]}]\n\n'
        "İlgi alanları:\n"
        + "\n".join(f"- {i}" for i in interests)
        + "\n\nMadde listesi:\n"
        + "\n".join(list_lines)
    )

    log("Gemini seçim yapıyor...")
    sel_text, used_model_1, sel_note = call_gemini(selection_prompt, gemini_api_key, primary_model, fallback_model)
    selection_json = extract_json_array(sel_text) if sel_text else None

    if not sel_text or selection_json is None:
        err_detail = sel_note if not sel_text else "Gemini yanıtı geçerli JSON dizisi olarak ayrıştırılamadı."
        log(f"Seçim başarısız: {err_detail}")
        headings = "\n".join(f"- {it['title']} ({it['source']})" for it in items[:20])
        body = (
            f"## Gemini'ye ulaşılamadı\n\nHata: {err_detail}\n\n"
            f"### Toplanan başlıklar (ilk 20)\n{headings}\n"
            + build_source_status_md(source_statuses, model_info=used_model_1 or "Yok")
        )
        issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, body)
        send_gmail(issue_title, body, issue_url)
        return

    # Seçilen maddeleri doğrula ve içeriklerini getir
    selected_by_interest: dict[str, list[dict]] = {i: [] for i in interests}
    unique_selected_indices: list[int] = []
    seen_idx: set[int] = set()

    for entry in selection_json:
        if not isinstance(entry, dict):
            continue
        interest_name = str(entry.get("ilgi_alani", "")).strip()
        indices = entry.get("maddeler") or []
        if not isinstance(indices, list):
            continue
        target_key = next((i for i in interests if i.lower() == interest_name.lower()), interest_name)
        selected_by_interest.setdefault(target_key, [])
        for raw_idx in indices:
            if not isinstance(raw_idx, int) or raw_idx < 0 or raw_idx >= len(items):
                continue
            if len(selected_by_interest[target_key]) >= MAX_SELECTED_PER_INTEREST:
                break
            if raw_idx not in seen_idx and len(unique_selected_indices) >= MAX_SELECTED_TOTAL:
                continue
            selected_by_interest[target_key].append(items[raw_idx])
            if raw_idx not in seen_idx:
                seen_idx.add(raw_idx)
                unique_selected_indices.append(raw_idx)

    if not unique_selected_indices:
        log("Gemini hiçbir madde seçmedi; 2. çağrı yapılmıyor.")
        empty_sections = "\n\n".join(f"### {i}\nBugün yeni bir şey yok." for i in interests)
        body = empty_sections + "\n" + build_source_status_md(source_statuses, model_info=used_model_1)
        issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, body)
        send_gmail(issue_title, body, issue_url)
        return

    log("Seçim çağrısı sonrası 5 saniye bekleniyor...")
    time.sleep(5)

    log(f"Seçilen {len(unique_selected_indices)} maddenin içerikleri getiriliyor...")
    article_texts: dict[int, str] = {}
    for idx in unique_selected_indices:
        text = fetch_article_text(items[idx]["link"])
        article_texts[idx] = text or items[idx]["description"] or items[idx]["title"]

    # 2. Gemini çağrısı: Özet
    summary_input_blocks: list[str] = []
    for interest in interests:
        chosen = selected_by_interest.get(interest, [])
        if not chosen:
            summary_input_blocks.append(f"İlgi alanı: {interest}\n(Madde yok)")
            continue
        block = [f"İlgi alanı: {interest}"]
        for it in chosen:
            idx = items.index(it)
            block.append(
                f"- Başlık: {it['title']}\n"
                f"  Bağlantı: {it['link']}\n"
                f"  Kaynak: {it['source']}\n"
                f"  Tarih: {it['date']}\n"
                f"  Metin: {article_texts.get(idx, '')}"
            )
        summary_input_blocks.append("\n".join(block))

    summary_prompt = (
        "Aşağıdaki ilgi alanlarına göre gruplanmış maddeleri kullanarak Türkçe bir günlük bülten (Markdown) yaz.\n"
        "Kurallar:\n"
        "- Her ilgi alanı bir ara başlık olsun (### İlgi alanı).\n"
        "- Her madde şu biçimde yazılsın:\n"
        "  *[Başlık](bağlantı)* [Kaynak adı] · tarih\n"
        "  Altında 2-3 cümlelik Türkçe özet; son cümle 'bu neden benim için önemli' sorusuna cevap versin.\n"
        "- İçeriği olmayan ilgi alanı için yalnızca 'Bugün yeni bir şey yok.' yaz.\n"
        "- Yalnızca verilen metinlere dayan, bilgi uydurma; başlıkları ve bağlantıları aynen koru; yabancı dildeki haberleri Türkçe özetle.\n\n"
        + "\n\n".join(summary_input_blocks)
    )

    log("Gemini özet yazıyor...")
    sum_text, used_model_2, sum_note = call_gemini(summary_prompt, gemini_api_key, primary_model, fallback_model)

    if not sum_text:
        err_msg = sum_note or "Gemini özet çağrısı başarısız oldu."
        log(err_msg)
        headings = "\n".join(f"- {items[idx]['title']} ({items[idx]['source']})" for idx in unique_selected_indices[:20])
        body = (
            f"## Gemini'ye ulaşılamadı\n\nHata: {err_msg}\n\n"
            f"### Seçilen başlıklar\n{headings}\n"
            + build_source_status_md(source_statuses, model_info=f"Seçim: {used_model_1}, Özet: başarısız")
        )
        issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, body)
        send_gmail(issue_title, body, issue_url)
        return

    model_summary = f"Seçim: {used_model_1}, Özet: {used_model_2}"
    if sel_note or sum_note:
        model_summary += f" ({' | '.join(x for x in (sel_note, sum_note) if x)})"

    final_body = sum_text.strip() + "\n" + build_source_status_md(source_statuses, model_info=model_summary)
    issue_url = create_github_issue(github_repo, github_token, github_owner, issue_title, final_body)
    send_gmail(issue_title, final_body, issue_url)
    log("Tamamlandı.")


if __name__ == "__main__":
    main()
