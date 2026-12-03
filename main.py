import base64
import hashlib
import http.client
import json
import logging
import math
import os
import re
import secrets
import sys
import time
import uuid
from datetime import date, datetime, timedelta
from urllib.parse import urlsplit, unquote
from zoneinfo import ZoneInfo

import gspread
import requests
from google.oauth2.service_account import Credentials
from google.auth.transport.requests import Request

# ============================================================
# 基本設定
# ============================================================
PINTEREST_API = 'https://api.pinterest.com/v5'
JST = ZoneInfo('Asia/Tokyo')
DEFAULT_WORKSHEET_NAME = 'gitreport'
MEDIA = 'Pinterestアド'
GOOGLE_SHEETS_EPOCH = date(1899, 12, 30)
METRICS = ['TOTAL_IMPRESSION', 'TOTAL_CLICKTHROUGH', 'SPEND_IN_DOLLAR',
           'TOTAL_ADD_TO_CART', 'TOTAL_CHECKOUT', 'TOTAL_CHECKOUT_VALUE_IN_MICRO_DOLLAR']
AD_FIELDS = ['CAMPAIGN_NAME', 'AD_GROUP_NAME', 'PIN_PROMOTION_NAME']
HEADERS = ['media', 'scope', 'month', 'day', 'campaign_name', 'adset_name', 'ad_name',
           'impression', 'click', 'spend', 'add_to_cart', 'purchase', 'sales']
LEASE_SECONDS = 3600
RUN_STARTED = datetime.now(JST)
_LOG_FD = None

class ExportError(Exception):
    """Only fixed messages and validated HTTP/API codes are permitted."""

# ============================================================
# 安全なログ（ライブラリ読み込み後に開始）
# ============================================================
def suppress_output():
    global _LOG_FD
    _LOG_FD = os.dup(1)
    os.set_inheritable(_LOG_FD, False)
    sys.stdout.flush()
    sys.stderr.flush()
    with open(os.devnull, 'wb') as sink:
        os.dup2(sink.fileno(), 1)
        os.dup2(sink.fileno(), 2)
    sys.stdout = open(os.devnull, 'w', encoding='utf-8')
    sys.stderr = open(os.devnull, 'w', encoding='utf-8')
    logging.disable(sys.maxsize)
    http.client.HTTPConnection.debuglevel = 0


def report(message):
    if _LOG_FD is not None:
        os.write(_LOG_FD, (message + '\n').encode('utf-8'))

# ============================================================
# Secrets
# ============================================================
def load_secret():
    try:
        config = json.loads(os.environ['APP_SECRET_JSON'])
        p = config['pinterest']
        sheets = config['sheets']
        google = dict(config['gcp_service_account'])
        google['private_key'] = google['private_key'].replace('\\n', '\n')
        account_id = str(p['account_id'])
        if not re.fullmatch(r'[0-9]{1,18}', account_id):
            raise ValueError
        if not isinstance(sheets['spreadsheet_id'], str) or not re.fullmatch(r'[A-Za-z0-9_-]+', sheets['spreadsheet_id']):
            raise ValueError
        if sheets.get('worksheet_name', DEFAULT_WORKSHEET_NAME) != DEFAULT_WORKSHEET_NAME:
            raise ValueError
        if p.get('secret_manager_secret'):
            if not re.fullmatch(r'projects/[A-Za-z0-9_-]+/secrets/[A-Za-z0-9_-]+', p['secret_manager_secret']):
                raise ValueError
            for key in ('app_id', 'app_secret'):
                validate_token(p[key])
        else:
            validate_token(p['token'])
        return p, account_id, sheets['spreadsheet_id'], google
    except (KeyError, TypeError, ValueError, AttributeError):
        raise ExportError('Invalid or missing APP_SECRET_JSON configuration.') from None


def validate_token(value):
    if not isinstance(value, str) or not value or len(value) > 16384 or any(c.isspace() or ord(c) < 33 or ord(c) > 126 for c in value):
        raise ValueError
    return value

# ============================================================
# HTTP / API（認証情報・レスポンス本文は出力しない）
# ============================================================
class NoRedirectSession(requests.Session):
    def request(self, method, url, **kwargs):
        kwargs['allow_redirects'] = False
        return super().request(method, url, **kwargs)


def new_session():
    session = NoRedirectSession()
    session.trust_env = False
    return session


def checked_response(response):
    status = response.status_code
    if type(status) is not int or not 100 <= status <= 599:
        raise ExportError('Invalid HTTP status.')
    if not 200 <= status < 300:
        details = ''
        try:
            data = response.json()
            value = data.get('code') if isinstance(data, dict) else None
            if type(value) is int and 0 <= value <= 2147483647:
                details = f', code={value}'
        except Exception:
            pass
        raise ExportError(f'HTTP {status}{details}.')
    return response


def request(session, method, url, **kwargs):
    try:
        return checked_response(session.request(method, url, timeout=120, **kwargs))
    except requests.RequestException:
        raise ExportError('API connection failed.') from None


def json_response(response):
    try:
        return response.json()
    except ValueError:
        raise ExportError(f'Invalid API response (HTTP {response.status_code}).') from None


def reject_credential_cursor(cursor, credentials):
    if not isinstance(cursor, str) or not cursor or len(cursor) > 16384:
        raise ExportError('Invalid report cursor.')
    decoded = unquote(cursor)
    if any(value and (value in cursor or value in decoded) for value in credentials):
        raise ExportError('Credentials in report cursor.')
    if '://' in decoded or any(c.isspace() for c in decoded):
        raise ExportError('Invalid report cursor.')
    return cursor

# ============================================================
# OAuth（既存のライブラリで Secret Manager REST を利用可能）
# ============================================================
def get_access_token(p, google, session):
    if not p.get('secret_manager_secret'):
        return p['token']
    # Optional persistent refresh mode. Never store a rotating token in the repo.
    creds = Credentials.from_service_account_info(google, scopes=['https://www.googleapis.com/auth/cloud-platform'])
    creds.refresh(Request(session=new_session()))
    headers = {'Authorization': f'Bearer {creds.token}'}
    secret_url = 'https://secretmanager.googleapis.com/v1/' + p['secret_manager_secret']
    stored = json_response(request(session, 'GET', secret_url + '/versions/latest:access', headers=headers))
    try:
        payload = base64.b64decode(stored['payload']['data'], validate=True).decode('utf-8')
        state = json.loads(payload)
        refresh = validate_token(state['refresh_token'])
        access = state.get('access_token')
        expires = state.get('expires_at', 0)
        if access and type(expires) in (int, float) and expires > time.time() + 3600:
            return validate_token(access)
    except (KeyError, TypeError, ValueError, AttributeError):
        raise ExportError('Invalid stored OAuth configuration.') from None
    # OAuth token endpoint uses Basic authorization and a form-body refresh token.
    data = json_response(request(session, 'POST', PINTEREST_API + '/oauth/token',
                                 auth=(p['app_id'], p['app_secret']),
                                 data={'grant_type': 'refresh_token', 'refresh_token': refresh}))
    try:
        access = validate_token(data['access_token'])
        updated = validate_token(data['refresh_token'])
        seconds = data['expires_in']
        if type(seconds) is not int or not 0 < seconds <= 31536000:
            raise ValueError
    except (KeyError, TypeError, ValueError):
        raise ExportError('Invalid OAuth token response.') from None
    payload = base64.b64encode(json.dumps({'access_token': access, 'refresh_token': updated,
                                          'expires_at': int(time.time()) + seconds}).encode()).decode()
    request(session, 'POST', secret_url + ':addVersion', headers=headers, json={'payload': {'data': payload}})
    report('OAuth token updated.')
    return access

# ============================================================
# 日付処理
# ============================================================
def add_months(base_date, months):
    offset = base_date.month - 1 + months
    return date(base_date.year + offset // 12, offset % 12 + 1, 1)


def build_month_ranges(first_month, last_month, yesterday):
    ranges = []
    current = first_month
    while current <= last_month:
        end = min(add_months(current, 1) - timedelta(days=1), yesterday)
        ranges.append({'month': current, 'since': current, 'until': end})
        current = add_months(current, 1)
    return ranges


def get_target_date_ranges(today=None):
    yesterday = (today or RUN_STARTED.date()) - timedelta(days=1)
    latest = yesterday.replace(day=1)
    seven = build_month_ranges(add_months(latest, -6), latest, yesterday)
    two = build_month_ranges(add_months(latest, -1), latest, yesterday)
    return seven, two, two[0]['since'], yesterday


def date_to_sheet_serial(value):
    return (value - GOOGLE_SHEETS_EPOCH).days if value else ''

# ============================================================
# Pinterest 非同期レポート
# ============================================================
def parse_report_day(value):
    # Accept only explicit calendar dates or midnight ISO timestamps.
    if not isinstance(value, str):
        raise ValueError
    if re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", value):
        return date.fromisoformat(value)
    if re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}[T ]00:00:00(?:\.0{1,9})?(?:Z|\+00:00|\+0000)?", value):
        return date.fromisoformat(value[:10])
    raise ValueError


def unwrap_report_rows(payload, account_id, level, granularity, since, until):
    # Never print arbitrary keys or values from a remote report.
    if isinstance(payload, list):
        return payload
    if not isinstance(payload, dict):
        raise ExportError('Unexpected report JSON structure.')
    report('Report JSON root: object.')
    known = ('data', 'rows', 'report', 'results', 'items', 'columns',
             'metrics', 'metadata', 'column_names', 'records', 'error',
             'code', 'message', 'status', 'report_data', 'reportData',
             'headers', 'schema', 'total_count', 'row_count', 'bookmark')
    def describe(obj, prefix, depth=0):
        report(prefix + f' / object keys: {len(obj)}')
        report(prefix + f' / unknown keys: {sum(k not in known for k in obj)}')
        for key in known:
            if key not in obj:
                continue
            value = obj[key]
            path = prefix + '.' + key
            if isinstance(value, list):
                report(path + f' / array count: {len(value)}')
                if value:
                    report(path + (' / first item: object' if isinstance(value[0], dict)
                                   else ' / first item: array' if isinstance(value[0], list)
                                   else ' / first item: scalar'))
            elif isinstance(value, dict):
                if depth < 2:
                    describe(value, path, depth + 1)
                else:
                    report(path + ' / object')
            else:
                report(path + ' / scalar')
    describe(payload, 'JSON')
    # A successfully downloaded FINISHED report can be an empty object.
    if not payload:
        report('Empty report JSON object: no data rows.')
        return []
    # Accept only an explicit, unambiguous row array in a simple envelope.
    # Unexpected metadata, errors, or alternate shapes remain failures.
    for key in ('data', 'rows'):
        if set(payload) == {key} and isinstance(payload[key], list):
            if all(isinstance(row, dict) for row in payload[key]):
                report('Report JSON row envelope recognized: ' + key + '.')
                return payload[key]
    # Some report shapes group rows by entity ID. Accept only explicit
    # numeric identifiers and row objects; never flatten arbitrary metadata.
    numeric_keys = all(re.fullmatch(r'[0-9]{1,18}', k) for k in payload)
    report('JSON root keys numeric: ' + ('yes' if numeric_keys else 'no'))
    report('JSON root matches requested account: ' + ('yes' if set(payload) == {account_id} else 'no'))
    fields = set(METRICS + AD_FIELDS + ['DATE', 'DAY', 'ADVERTISER_ID', 'AD_ID', 'PIN_PROMOTION_ID', 'CAMPAIGN_ID', 'AD_GROUP_ID'])
    def shape(value, depth=0):
        if depth > 3:
            return
        prefix = 'JSON nested level ' + str(depth)
        if isinstance(value, dict):
            report(prefix + f' / object keys: {len(value)}')
            report(prefix + f' / recognized fields: {sum(k.strip().upper() in fields for k in value)}')
            report(prefix + f' / numeric keys: {sum(bool(re.fullmatch(r"[0-9]{1,18}", k)) for k in value)}')
            if value and not any(k.strip().upper() in fields for k in value):
                shape(next(iter(value.values())), depth+1)
        elif isinstance(value, list):
            report(prefix + f' / array count: {len(value)}')
            if value:
                shape(value[0], depth+1)
        else:
            report(prefix + ' / scalar')
    shape(next(iter(payload.values())))
    if granularity == 'DAY' and level == 'ADVERTISER':
        rows = []
        for key, value in payload.items():
            try:
                day = parse_report_day(key)
            except (TypeError, ValueError):
                report('Daily key begins with ISO date: ' + ('yes' if re.match(r'^[0-9]{4}-[0-9]{2}-[0-9]{2}', key) else 'no'))
                report('Daily key length: ' + str(len(key)))
                report('Daily key format: ' + ''.join('D' if c.isascii() and c.isdigit() else c if c in '-/: .TZ+_' else 'X' for c in key[:64]))
                raise ExportError('Invalid daily report envelope date.') from None
            if not since <= day <= until:
                raise ExportError('Daily report envelope date outside requested period.')
            if not isinstance(value, list) or len(value) != 1 or not isinstance(value[0], dict):
                raise ExportError('Invalid daily report envelope rows.')
            row = {k.strip().upper(): v for k, v in value[0].items()}
            if len(row) != len(value[0]):
                raise ExportError('Duplicate report column.')
            try:
                if any(k in row and parse_report_day(row[k]) != day for k in ('DATE', 'DAY')):
                    raise ValueError
            except (TypeError, ValueError):
                raise ExportError('Inconsistent daily report date.') from None
            if 'ADVERTISER_ID' in row and str(row['ADVERTISER_ID']) != account_id:
                raise ExportError('Inconsistent report entity ID.')
            missing = set(METRICS) - row.keys()
            for metric in sorted(METRICS):
                if metric in missing:
                    report('Daily metric omitted: ' + metric)
            # The sparse daily response may omit metrics without values.
            if not (set(METRICS) & row.keys()):
                raise ExportError('Daily report contains no requested metrics.')
            for metric in missing:
                row[metric] = 0
            row['DATE'] = day.isoformat()
            if 'DAY' in row:
                row['DAY'] = day.isoformat()
            rows.append(row)
        report('Date-keyed daily report envelope recognized.')
        return rows
    if numeric_keys and (level == 'PIN_PROMOTION' or set(payload) == {account_id}):
        rows = []
        for entity, value in payload.items():
            if isinstance(value, dict):
                value = [value]
            if not isinstance(value, list) or not value or not all(isinstance(row, dict) for row in value):
                raise ExportError('Invalid entity report rows.')
            for row in value:
                normalized = {k.strip().upper(): v for k, v in row.items()}
                if len(normalized) != len(row):
                    raise ExportError('Duplicate report column.')
                missing = set(METRICS) - normalized.keys()
                if level == 'PIN_PROMOTION':
                    if not (set(METRICS) & normalized.keys()):
                        raise ExportError('Ad report contains no requested metrics.')
                    if not all(isinstance(normalized.get(k), str) and normalized[k].strip() for k in AD_FIELDS):
                        raise ExportError('Invalid advertising hierarchy.')
                    for metric in sorted(missing):
                        report('Ad metric omitted: ' + metric)
                        normalized[metric] = 0
                elif missing:
                    raise ExportError('Entity report omitted requested metrics.')
                id_fields = ('ADVERTISER_ID',) if level == 'ADVERTISER' else ('AD_ID', 'PIN_PROMOTION_ID')
                if any(k in normalized and str(normalized[k]) != entity for k in id_fields):
                    raise ExportError('Inconsistent report entity ID.')
                rows.append(normalized)
        report('Entity ID report envelope recognized.')
        return rows
    raise ExportError('Unexpected report JSON structure.')


def download_report(session, url, token, account_id, level, granularity, since, until):
    # Signed download URL is separate from the fixed Pinterest API endpoint.
    # Never attach OAuth credentials, never follow redirects or log the URL.
    if not isinstance(url, str) or token in unquote(url):
        raise ExportError('Invalid report download URL.')
    parts = urlsplit(url)
    host = parts.hostname or ''
    if (parts.scheme != 'https' or parts.username or parts.password or parts.fragment
            or parts.port not in (None, 443) or not (
                host.endswith('.amazonaws.com') or host.endswith('.pinterest.com')
                or host.endswith('.pinimg.com') or host == 'storage.googleapis.com')):
        raise ExportError('Unexpected report download host.')
    with new_session() as download_session:
        response = request(download_session, 'GET', url)
    try:
        payload = response.json()
    except ValueError:
        raise ExportError('Invalid report JSON.') from None
    payload = unwrap_report_rows(payload, account_id, level, granularity, since, until)
    if not all(isinstance(row, dict) for row in payload):
        raise ExportError('Invalid report JSON row.')
    rows = []
    for row in payload:
        normalized = {key.strip().upper(): value for key, value in row.items()}
        if len(normalized) != len(row):
            raise ExportError('Duplicate report column.')
        if 'DATE' not in normalized and 'DAY' in normalized:
            normalized['DATE'] = normalized['DAY']
        rows.append(normalized)
    return rows


def fetch_pinterest_report(session, account_id, token, since, until, level, granularity):
    endpoint = f'{PINTEREST_API}/ad_accounts/{account_id}/reports'
    columns = METRICS + (AD_FIELDS if level == 'PIN_PROMOTION' else [])
    headers = {'Authorization': f'Bearer {token}'}
    body = {'start_date': since.isoformat(), 'end_date': until.isoformat(),
            'level': level, 'granularity': granularity, 'columns': columns,
            'click_window_days': 7, 'view_window_days': 1, 'engagement_window_days': 0,
            'conversion_report_time': 'TIME_OF_CONVERSION',
            'reporting_timezone': 'PINTEREST_TIME_ZONE', 'report_format': 'JSON'}
    report('Pinterest report creation: ' + ('ad' if level == 'PIN_PROMOTION' else 'day' if granularity == 'DAY' else 'month') + f' / {since.isoformat()} to {until.isoformat()}')
    created = json_response(request(session, 'POST', endpoint, headers=headers, json=body))
    report('Pinterest report creation succeeded.')
    if not isinstance(created, dict):
        raise ExportError('Invalid report creation response.')
    cursor = reject_credential_cursor(created.get('token'), [token])
    deadline = time.monotonic() + 180
    while time.monotonic() < deadline:
        report('Pinterest report status check.')
        result = json_response(request(session, 'GET', endpoint, headers=headers, params={'token': cursor}))
        if not isinstance(result, dict):
            raise ExportError('Invalid report status response.')
        status = result.get('report_status')
        if status == 'FINISHED':
            report('Pinterest report download.')
            rows = download_report(session, result.get('url'), token, account_id, level, granularity, since, until)
            report(f'JSON data row count: {len(rows)}')
            required = set(columns) | ({'DATE'} if granularity == 'DAY' else set())
            if rows:
                missing = {column for column in required if any(column not in row for row in rows)}
                if missing:
                    for column in sorted(required):
                        report('Expected column: ' + column + (' / missing' if column in missing else ' / present'))
                    raise ExportError('Report omitted requested columns.')
            return rows
        if status not in ('IN_PROGRESS', 'PENDING', 'RUNNING'):
            raise ExportError('Report generation failed.')
        time.sleep(5)
    raise ExportError('Report generation timed out.')


def to_number(value):
    if value is None or value == '':
        return 0
    try:
        if isinstance(value, bool):
            raise ValueError
        num = float(value)
        if not math.isfinite(num) or num < 0:
            raise ValueError
        return int(num) if num.is_integer() else num
    except (ValueError, TypeError, OverflowError):
        raise ExportError('Invalid report metric.') from None


def extract_metrics(item):
    values = [to_number(item[key]) for key in METRICS]
    values[-1] /= 1000000
    return values


def make_output_row(scope, month, metrics, day=None, names=('', '', '')):
    return [MEDIA, scope, date_to_sheet_serial(month), date_to_sheet_serial(day), *names, *metrics]


def fetch_pinterest_rows(session, account_id, token, seven, two, daily_since, daily_until):
    rows = []
    for period in seven:
        data = fetch_pinterest_report(session, account_id, token, period['since'], period['until'], 'ADVERTISER', 'TOTAL')
        if len(data) > 1:
            raise ExportError('Unexpected account total rows.')
        if data:
            metrics = extract_metrics(data[0])
            rows.append(make_output_row('month', period['month'], metrics))
    report('Month report retrieved.')
    data = fetch_pinterest_report(session, account_id, token, daily_since, daily_until, 'ADVERTISER', 'DAY')
    days = {}
    for item in data:
        try:
            day = date.fromisoformat(item['DATE'])
            if day.isoformat() != item['DATE'] or not daily_since <= day <= daily_until or day in days:
                raise ValueError
        except (KeyError, TypeError, ValueError):
            raise ExportError('Invalid daily report date.') from None
        days[day] = extract_metrics(item)
    for day, metrics in days.items():
        rows.append(make_output_row('day', day.replace(day=1), metrics, day))
    report('Day report retrieved.')
    for period in two:
        data = fetch_pinterest_report(session, account_id, token, period['since'], period['until'], 'PIN_PROMOTION', 'TOTAL')
        for item in data:
            names = tuple(item[key] for key in AD_FIELDS)
            if not all(isinstance(name, str) and name.strip() for name in names):
                raise ExportError('Invalid advertising hierarchy.')
            rows.append(make_output_row('ad', period['month'], extract_metrics(item), names=names))
    report('Ad report retrieved.')
    return rows

# ============================================================
# Google Sheets（参考コードのロック・アトミック更新方式）
# ============================================================
def connect_spreadsheet(sheet_id, google):
    try:
        creds = Credentials.from_service_account_info(google, scopes=['https://www.googleapis.com/auth/spreadsheets'])
        from google.auth.transport.requests import AuthorizedSession
        class SafeAuthorizedSession(AuthorizedSession):
            def request(self, method, url, *args, **kwargs):
                kwargs['allow_redirects'] = False
                return super().request(method, url, *args, **kwargs)
        authorized = SafeAuthorizedSession(creds, auth_request=Request(session=new_session()))
        authorized.trust_env = False
        return gspread.authorize(creds, session=authorized).open_by_key(sheet_id)
    except Exception:
        raise ExportError('Google Sheets connection failed.') from None

def sheet_state(book):
    return book.fetch_sheet_metadata(params={
        "fields": "sheets(properties(sheetId,title,sheetType,gridProperties(rowCount,columnCount))),"
                  "namedRanges(namedRangeId,name)"
    })


def range_names(state):
    return {item["name"]: item["namedRangeId"] for item in state.get("namedRanges", [])}


def delete_range(range_id):
    return {"deleteNamedRange": {"namedRangeId": range_id}}


def add_range(name, range_id, sheet_id):
    return {"addNamedRange": {"namedRange": {
        "name": name, "namedRangeId": range_id,
        "range": {"sheetId": sheet_id, "startRowIndex": 0, "endRowIndex": 1,
                  "startColumnIndex": 0, "endColumnIndex": 1},
    }}}


def lease_time(range_id):
    match = re.fullmatch(r"bike_([0-9]+)_[0-9a-f]{32}", range_id)
    if not match:
        raise ExportError("Unexpected Sheets lock. Check named ranges.")
    return int(match.group(1))


def acquire_lease(book, title):
    # All runners compete for one unique name. Each acquisition uses a fresh ID.
    key = hashlib.sha256(title.casefold().encode()).hexdigest()[:24]
    lock = "bike_lock_" + key
    state = sheet_state(book)
    existing = range_names(state).get(lock)
    now = int(time.time())
    if existing and now < lease_time(existing) + LEASE_SECONDS:
        return None
    token = f"bike_{now}_{uuid.uuid4().hex}"
    anchor = next(s["properties"]["sheetId"] for s in state["sheets"]
                  if s["properties"].get("sheetType", "GRID") == "GRID")
    lease = {"id": token, "name": lock, "receipt_prefix": "bike_done_" + key + "_",
             "anchor": anchor}
    ops = [delete_range(existing)] if existing else []
    ops.append(add_range(lock, token, anchor))
    try:
        book.batch_update({"requests": ops})
    except Exception:
        owner = range_names(sheet_state(book)).get(lock)
        if owner == token:
            return lease
        if owner and owner != existing:
            return None
        raise ExportError("Sheets lock acquisition failed.") from None
    return lease


def release_lease(book, lease):
    # IDs are never reused. A delayed cleanup cannot unlock the successor.
    try:
        if range_names(sheet_state(book)).get(lease["name"]) == lease["id"]:
            book.batch_update({"requests": [delete_range(lease["id"])]})
    except Exception:
        report("Sheets lock cleanup unconfirmed. Expiry permits recovery.")


def previous_report_height(book, title, new_height, column_count):
    escaped = title.replace("'", "''")
    width = min(column_count, len(HEADERS))
    last_column = chr(ord("A") + width - 1)
    result = book.values_get(
        f"'{escaped}'!A:{last_column}", params={"valueRenderOption": "FORMULA"}
    )
    values = result.get("values", [])
    height = 0
    if width >= 2 and values and values[0] == HEADERS[:width]:
        height = 1
        for row in values[1:]:
            if len(row) < 2 or row[0] != MEDIA:
                break
            if row[1] not in {"month", "day", "ad"}:
                break
            height += 1
    if any(any(cell != "" for cell in row) for row in values[height:]):
        raise ExportError("Sheets output overlaps existing non-report data.")
    return height


def write_to_sheet(book, title, rows, lease):
    state = sheet_state(book)
    names = range_names(state)
    if names.get(lease["name"]) != lease["id"]:
        raise ExportError("Sheets lock ownership changed.")
    # A missing owner ID invalidates this *whole* batch even after the preliminary read.
    receipt_id = "receipt_" + lease["id"]
    receipt = lease["receipt_prefix"] + lease["id"]
    ops = [{"updateNamedRange": {"namedRange": {"namedRangeId": lease["id"], "name": receipt},
                                 "fields": "name"}},
           delete_range(lease["id"]), add_range(receipt, receipt_id, lease["anchor"])]
    # Keep receipts long enough for a timed-out writer to confirm its own commit.
    cutoff = int(time.time()) - 86400
    for name, range_id in names.items():
        saved_token = range_id.removeprefix("receipt_")
        if name == lease["receipt_prefix"] + saved_token and lease_time(saved_token) < cutoff:
            ops.append(delete_range(range_id))
    props = next((s["properties"] for s in state["sheets"]
                  if s["properties"]["title"] == title), None)
    output = [HEADERS, *rows]
    if props is None:
        sheet_id = secrets.randbelow(2**31 - 1) + 1
        height = len(output)
        ops.append({"addSheet": {"properties": {
            "sheetId": sheet_id, "title": title,
            "gridProperties": {"rowCount": max(1000, len(rows) + 100), "columnCount": len(HEADERS)},
        }}})
    else:
        sheet_id = props["sheetId"]
        grid = props["gridProperties"]
        height = max(len(output), previous_report_height(book, title, len(output), grid["columnCount"]))
        for dimension, current, needed in (("ROWS", grid["rowCount"], max(height, 100)),
                                            ("COLUMNS", grid["columnCount"], len(HEADERS))):
            if needed > current:
                ops.append({"appendDimension": {"sheetId": sheet_id, "dimension": dimension,
                                                "length": needed - current}})
    # updateCells with an explicit range clears only surplus values in the old report.
    cell_rows = []
    for row in output:
        cells = []
        for value in row:
            field = "numberValue" if isinstance(value, (int, float)) else "stringValue"
            cells.append({"userEnteredValue": {field: value}})
        cell_rows.append({"values": cells})
    ops.append({"updateCells": {
        "range": {"sheetId": sheet_id, "startRowIndex": 0, "endRowIndex": height,
                  "startColumnIndex": 0, "endColumnIndex": len(HEADERS)},
        "rows": cell_rows, "fields": "userEnteredValue",
    }})
    if rows:
        ops.append({"repeatCell": {
            "range": {"sheetId": sheet_id, "startRowIndex": 1, "endRowIndex": len(output),
                      "startColumnIndex": 2, "endColumnIndex": 4},
            "cell": {"userEnteredFormat": {"numberFormat": {"type": "DATE", "pattern": "yyyy-mm-dd"}}},
            "fields": "userEnteredFormat.numberFormat",
        }})
    ops.append({"updateSheetProperties": {
        "properties": {"sheetId": sheet_id, "gridProperties": {"frozenRowCount": 1}},
        "fields": "gridProperties.frozenRowCount",
    }})
    try:
        book.batch_update({"requests": ops})
    except Exception:
        try:
            confirmed = range_names(sheet_state(book)).get(receipt) == receipt_id
        except Exception:
            raise ExportError("Sheets commit could not be confirmed.") from None
        if not confirmed:
            raise ExportError("Sheets commit was not confirmed.") from None



# ============================================================
# 並び替え / main
# ============================================================
def sort_rows(rows):
    order = {'month': 0, 'day': 1, 'ad': 2}
    return sorted(rows, key=lambda row: (order[row[1]], -(row[3] or row[2]), *row[4:7]))


def main():
    report('=== Start Pinterest Export ===')
    report('Build: pinterest-ad-v4')
    p, account_id, sheet_id, google = load_secret()
    book = connect_spreadsheet(sheet_id, google)
    lease = acquire_lease(book, DEFAULT_WORKSHEET_NAME)
    if lease is None:
        report('Export skipped: another run owns the destination.')
        return
    try:
        with new_session() as session:
            token = get_access_token(p, google, session)
            report('Pinterest ad account timezone check.')
            account = json_response(request(session, 'GET', f'{PINTEREST_API}/ad_accounts/{account_id}', headers={'Authorization': f'Bearer {token}'}))
            if not isinstance(account, dict):
                raise ExportError('Invalid Pinterest ad account response.')
            timezone = account.get('time_zone')
            report('Ad account timezone configured.' if isinstance(timezone, str) and timezone.strip() else 'Ad account timezone missing or not returned.')
            rows = fetch_pinterest_rows(session, account_id, token, *get_target_date_ranges())
        write_to_sheet(book, DEFAULT_WORKSHEET_NAME, sort_rows(rows), lease)
    except Exception:
        release_lease(book, lease)
        raise
    report(f'Total rows written: {len(rows)}')
    report('=== Completed ===')


if __name__ == '__main__':
    try:
        suppress_output()
        main()
    except ExportError as exc:
        report(str(exc))
        sys.exit(1)
    except Exception:
        report('Export failed: unexpected configuration, service, or response error.')
        sys.exit(1)
    sys.exit(0)
