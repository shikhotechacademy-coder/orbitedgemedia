import os
import json
import gzip
import secrets
import hmac
import hashlib
import logging
import re
import uuid
import requests
import copy
import threading
import time
import csv
import io
import zipfile

from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from functools import wraps, lru_cache
from flask import (
    Flask, request, redirect, url_for, session,
    flash, render_template_string, jsonify, g, Response,
    before_render_template, template_rendered, has_request_context
)
from markupsafe import Markup

# ==========================================================
# A SQUARE SUPERMART - CONFIGURATION
# ==========================================================

app = Flask(__name__)

def _extract_drive_file_id(value):
    """Extract a Google Drive file ID from common share/thumbnail URLs."""
    value = str(value or "").strip()
    if not value:
        return ""
    patterns = (
        r"[?&]id=([A-Za-z0-9_-]{10,})",
        r"/file/d/([A-Za-z0-9_-]{10,})",
        r"/d/([A-Za-z0-9_-]{10,})",
    )
    for pattern in patterns:
        match = re.search(pattern, value)
        if match:
            return match.group(1)
    return ""

@lru_cache(maxsize=4096)
def _image_src_cached(value, size):
    """Cache normalized image URLs so large product lists render with less repeated work."""
    if not value:
        return ""
    drive_id = _extract_drive_file_id(value)
    if drive_id and "drive.google.com" in value:
        safe_size = size if size.isdigit() else "480"
        return "https://drive.google.com/thumbnail?id=%s&sz=w%s" % (drive_id, safe_size)
    return value


def _image_src(value, size="480"):
    """Return an embeddable, appropriately sized URL for Google Drive images."""
    return _image_src_cached(str(value or "").strip(), str(size or "480"))

app.jinja_env.filters["image_src"] = _image_src
app.jinja_env.filters["drive_id"] = _extract_drive_file_id
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=os.environ.get("RENDER", "").lower() == "true",
    PERMANENT_SESSION_LIFETIME=timedelta(days=365),
    MAX_CONTENT_LENGTH=4 * 1024 * 1024
)

# SECURITY CONFIGURATION
# Keep this GitHub repository PRIVATE. These generated values are paired with Code.gs.
# Only GOOGLE_APPS_SCRIPT_URL is required in Render Environment.
app.secret_key = '1Hn7OoMNtb9Y9lPSjLm74UKkJJhrscG9yGYzECU5WeQ92NvQP8yi9U85DzZp9ozG'
ADMIN_USERNAME = 'admin'
_ADMIN_PASSWORD_HASH = 'e06f800895e4f181815c7a71100a15c8$2ea389276c0eb2f8bad2b5ef2dbb0ea0fa551812a052d9c74883ee8c5033a217'
GOOGLE_APPS_SCRIPT_SECRET = 'oPLTphi5BbmY9j2cRlK8ERGxtiVTQyVMwzrclNIQRffb0xdN_WN1ZlySqUIidMJm'
GOOGLE_APPS_SCRIPT_URL = os.environ.get("GOOGLE_APPS_SCRIPT_URL", "").strip()

def _verify_owner_password(candidate):
    try:
        salt, expected = _ADMIN_PASSWORD_HASH.split("$", 1)
        actual = hashlib.pbkdf2_hmac("sha256", str(candidate).encode("utf-8"), salt.encode("utf-8"), 600000).hex()
        return hmac.compare_digest(actual, expected)
    except Exception:
        return False

if not GOOGLE_APPS_SCRIPT_URL:
    raise RuntimeError("Set GOOGLE_APPS_SCRIPT_URL in Render Environment to your deployed Apps Script Web App URL.")

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger("a_square_supermart")

# ==========================================================
# GOOGLE APPS SCRIPT DATABASE
# Compatible with get_all and save_all actions
# ==========================================================

DEFAULT_DATA = {
    "products": [],
    "orders": [],
    "customers": [],
    "delivery_persons": [],
    "delivery_ledger": [],
    "delivery_payments": [],
    "staff_accounts": [],
    "staff_activity_logs": [],
    "trash": [],
    "inventory": [],
    "payments": [],
    "services": [],
    "reels": [],
    "custom_forms": [],
    "form_submissions": [],
    "categories": ["General"],
    "settings": {
        "store_name": "A SQUARE SUPERMART",
        "brand_name": "A SQUARE",
        "brand_tagline": "SUPERMART",
        "store_description": "Your neighbourhood destination for everyday essentials, trusted value and convenient shopping.",
        "store_phone": "",
        "store_email": "",
        "invoice_gstin": "",
        "invoice_bank_name": "",
        "invoice_bank_account": "",
        "invoice_bank_ifsc": "",
        "invoice_bank_branch": "",
        "store_hours": "",
        "customer_support": "",
        "currency": "INR",
        "upi_id": "9970713062@YBL",
        "payment_qr_image": "",
        "store_latitude": "",
        "store_longitude": "",
        "store_address": "",
        "store_logo_image": "",
        "store_banner_image": "",
        "delivery_radius_km": 10,
        "low_stock_threshold": 5,
        "delivery_slot_capacity": 5,
        "delivery_eta_min_minutes": 60,
        "delivery_eta_max_minutes": 120,
        "business_modules": {"products": True, "services": False, "printing": False, "reels": False, "custom_forms": False}
    },
    "_meta": {"revision": 0}
}


class StoreError(Exception):
    pass


class StoreConflictError(StoreError):
    """The remote database changed after this request loaded its snapshot."""
    pass


# Reuse HTTPS connections to Google Apps Script instead of creating a new TLS
# connection for every page navigation.
_HTTP_LOCAL = threading.local()
_DATA_CACHE_LOCK = threading.RLock()
_DATA_CACHE = {"value": None, "updated": 0.0}
_DATA_CACHE_TTL = 20.0
_DATA_FETCH_LOCK = threading.Lock()
_WRITE_REQUEST_LOCK = threading.RLock()


def _http_session():
    session_obj = getattr(_HTTP_LOCAL, "session", None)
    if session_obj is None:
        session_obj = requests.Session()
        _HTTP_LOCAL.session = session_obj
    return session_obj


def google_request(action, data=None, expected_revision=None, delete_product_id=None):
    if not GOOGLE_APPS_SCRIPT_URL:
        raise StoreError("Google Apps Script URL is missing.")

    payload = {
        "secret": GOOGLE_APPS_SCRIPT_SECRET,
        "action": action,
        "store_name": str((data or {}).get("settings", {}).get("store_name") or _cached_store_settings().get("store_name") or "A SQUARE SUPERMART"),
        "data": data or {}
    }
    if expected_revision is not None:
        payload["expected_revision"] = int(expected_revision)
    # Only the authenticated admin product-delete route supplies this marker.
    if delete_product_id is not None:
        payload["delete_product_id"] = str(delete_product_id)

    try:
        # Compact JSON removes whitespace from the full-store payload. This is
        # especially useful because the current Apps Script contract saves one
        # complete JSON snapshot per database write.
        request_body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        api_started = time.perf_counter()
        response = _http_session().post(
            GOOGLE_APPS_SCRIPT_URL,
            data=request_body,
            headers={"Content-Type": "application/json; charset=utf-8"},
            timeout=(8, 60),
            allow_redirects=True
        )
        api_elapsed_ms = (time.perf_counter() - api_started) * 1000
        logger.info("Apps Script action=%s status=%s time=%.0f ms request_bytes=%d response_bytes=%d",
                    action, response.status_code, api_elapsed_ms, len(request_body), len(response.content or b""))

        if response.status_code == 401:
            raise StoreError(
                "Google Apps Script returned HTTP 401. Check its Web App access "
                "permission (Anyone), latest deployment version, and that "
                "ASQ_APP_SECRET matches Render's ASQ_GOOGLE_APPS_SCRIPT_SECRET."
            )
        response.raise_for_status()

        try:
            result = response.json()
        except ValueError:
            raise StoreError(
                "Google Apps Script returned an invalid response. "
                "Check Web App deployment."
            )

        if not isinstance(result, dict):
            raise StoreError("Invalid database response.")

        if not result.get("success"):
            message = str(result.get("error", "Google Apps Script error"))
            if result.get("error_code") == "REVISION_CONFLICT":
                raise StoreConflictError(
                    "Database changed in another request. Nothing was overwritten. "
                    "Refresh the page and retry your change."
                )
            raise StoreError(message)

        return result.get("data")

    except StoreError:
        raise
    except requests.RequestException as exc:
        logger.exception("Google Apps Script connection error")
        raise StoreError(
            "Could not connect to Google Apps Script. "
            "Check the deployment URL and permissions."
        ) from exc


def _normalise_store_data(result):
    """Normalize known fields while preserving unknown/future collections."""
    if not isinstance(result, dict):
        raise StoreError("Google Drive returned invalid store data.")

    # Preserve every top-level field returned by Apps Script. This prevents a
    # newer module's collection from disappearing when an older Flask build
    # performs the next save_all snapshot.
    data = dict(result)
    for key, default_value in DEFAULT_DATA.items():
        if key not in data:
            data[key] = copy.deepcopy(default_value)

    if not isinstance(data.get("_meta"), dict):
        data["_meta"] = {"revision": 0}
    try:
        data["_meta"]["revision"] = max(0, int(data["_meta"].get("revision", 0)))
    except (TypeError, ValueError):
        data["_meta"]["revision"] = 0

    # A malformed collection must stop the write instead of silently turning
    # real records into an empty list. Missing legacy collections are defaulted.
    for key in ("products", "orders", "customers", "delivery_persons", "delivery_ledger",
                "delivery_payments", "staff_accounts", "staff_activity_logs", "trash",
                "inventory", "payments", "services", "reels", "custom_forms", "form_submissions", "categories"):
        if key not in data:
            data[key] = copy.deepcopy(DEFAULT_DATA.get(key, []))
        elif not isinstance(data.get(key), list):
            raise StoreError("Database collection '" + key + "' is not a list. Save cancelled to protect existing data.")

    if not isinstance(data.get("settings"), dict):
        raise StoreError("Database settings are invalid. Save cancelled to protect existing data.")
    merged_settings = dict(DEFAULT_DATA["settings"])
    merged_settings.update(data["settings"])
    data["settings"] = merged_settings

    existing_categories = []
    seen_categories = set()
    for raw_category in data["categories"]:
        category_name = str(raw_category).strip()
        if category_name and category_name.casefold() not in seen_categories:
            existing_categories.append(category_name)
            seen_categories.add(category_name.casefold())
    for product in data.get("products", []):
        if not isinstance(product, dict):
            continue
        if not str(product.get("image") or "").strip():
            for image_key in ("image_url", "imageUrl", "product_image", "image_link", "photo", "thumbnail"):
                candidate = str(product.get(image_key) or "").strip()
                if candidate.startswith(("https://", "http://", "data:image/")):
                    product["image"] = candidate
                    break
        category = str(product.get("category", "General")).strip() or "General"
        if category.casefold() not in seen_categories:
            existing_categories.append(category)
            seen_categories.add(category.casefold())
    data["categories"] = existing_categories or ["General"]
    return data



def load_data(force_refresh=False):
    """Serve warm reads locally and collapse concurrent cache misses into one API call."""
    now = time.monotonic()
    if not force_refresh:
        with _DATA_CACHE_LOCK:
            cached = _DATA_CACHE["value"]
            if cached is not None and now - _DATA_CACHE["updated"] <= _DATA_CACHE_TTL:
                return copy.deepcopy(cached)

    # A single refresh prevents several simultaneous page requests from each
    # downloading the complete database from Apps Script at the same time.
    with _DATA_FETCH_LOCK:
        if not force_refresh:
            with _DATA_CACHE_LOCK:
                cached = _DATA_CACHE["value"]
                if cached is not None and time.monotonic() - _DATA_CACHE["updated"] <= _DATA_CACHE_TTL:
                    return copy.deepcopy(cached)

        started = time.perf_counter()
        remote_snapshot = google_request("get_all")
        # Never turn an incomplete Apps Script response into empty default
        # collections: the next save_all could otherwise overwrite real customer
        # profiles/orders with blank arrays. A healthy store snapshot includes
        # these core collections, even when a collection is legitimately empty.
        if not isinstance(remote_snapshot, dict):
            raise StoreError("Google Apps Script returned an invalid store snapshot. No data was changed.")
        missing_core = [key for key in ("products", "orders")
                        if key not in remote_snapshot or not isinstance(remote_snapshot.get(key), list)]
        if missing_core:
            raise StoreError("Google Apps Script returned incomplete store data (" + ", ".join(missing_core) + "). Refusing to use this snapshot so existing data is not overwritten.")
        if not isinstance(remote_snapshot.get("customers"), list):
            # Some older Apps Script deployments may not return the newer
            # customer collection yet. Preserve this worker's last known list
            # instead of silently replacing it with an empty array.
            with _DATA_CACHE_LOCK:
                cached_snapshot = _DATA_CACHE.get("value")
                cached_customers = cached_snapshot.get("customers", []) if isinstance(cached_snapshot, dict) else []
            remote_snapshot["customers"] = copy.deepcopy(cached_customers) if isinstance(cached_customers, list) else []
            logger.warning("Apps Script response omitted the customers collection; preserving cached customer records where available. Check Code.js get_all/save_all.")
        result = _normalise_store_data(remote_snapshot)
        elapsed_ms = (time.perf_counter() - started) * 1000
        logger.info("Store data refresh completed in %.0f ms (products=%d, orders=%d)",
                    elapsed_ms, len(result.get("products", [])), len(result.get("orders", [])))
        with _DATA_CACHE_LOCK:
            _DATA_CACHE["value"] = copy.deepcopy(result)
            _DATA_CACHE["updated"] = time.monotonic()
        return result



def _staff_device_summary(user_agent_text):
    """Store coarse browser/device information, not a raw fingerprint or IP."""
    ua = str(user_agent_text or "")[:600]
    os_name, os_version = "Unknown OS", ""
    android = re.search(r"Android\s+([0-9.]+)", ua, re.I)
    if android:
        os_name, os_version = "Android", android.group(1)
    elif re.search(r"iPhone|iPad|iPod", ua, re.I):
        os_name = "iOS"
        ios = re.search(r"OS\s+([0-9_]+)", ua, re.I)
        os_version = ios.group(1).replace("_", ".") if ios else ""
    elif re.search(r"Windows NT 10", ua, re.I):
        os_name, os_version = "Windows", "10/11"
    elif re.search(r"Windows NT 6", ua, re.I):
        os_name, os_version = "Windows", "6.x"
    elif re.search(r"Mac OS X", ua, re.I):
        os_name = "macOS"
        mac = re.search(r"Mac OS X\s+([0-9_\.]+)", ua, re.I)
        os_version = mac.group(1).replace("_", ".") if mac else ""
    elif "Linux" in ua:
        os_name = "Linux"
    browser, browser_version = "Unknown Browser", ""
    for pattern, name in ((r"Edg/([0-9.]+)", "Edge"), (r"Chrome/([0-9.]+)", "Chrome"),
                          (r"Firefox/([0-9.]+)", "Firefox"), (r"Version/([0-9.]+).*Safari", "Safari")):
        match = re.search(pattern, ua, re.I)
        if match:
            browser, browser_version = name, match.group(1)
            break
    device_type = "Mobile" if re.search(r"Mobile|Android|iPhone|iPod", ua, re.I) else ("Tablet" if re.search(r"iPad|Tablet", ua, re.I) else "Desktop")
    return {"device_type": device_type, "os_name": os_name, "os_version": os_version,
            "browser": browser, "browser_version": browser_version}


_STAFF_ACTION_LABELS = {
    "admin_update_order": "Updated an order", "admin_save_delivery_person": "Edited delivery partner",
    "admin_delivery_team": "Added delivery partner", "admin_record_delivery_payment": "Recorded delivery payment",
    "admin_add_product": "Added product", "admin_edit_product": "Edited product",
    "admin_update_stock": "Updated product stock", "admin_delete_product": "Deleted product",
    "admin_toggle_product": "Changed product availability", "admin_duplicate_product": "Duplicated product",
    "admin_settings": "Updated store settings", "admin_edit_customer": "Edited customer",
    "admin_delete_customer": "Deleted customer", "admin_payment_update": "Updated payment",
    "admin_categories": "Updated categories", "admin_rename_category": "Renamed category",
    "admin_delete_category": "Deleted category", "admin_publish_announcement": "Published customer announcement",
    "admin_invoice_fields": "Updated invoice fields", "admin_edit_invoice_values": "Edited invoice details",
    "admin_returns": "Updated return/refund request", "admin_staff_create": "Created staff account",
    "admin_staff_update": "Updated staff permissions", "admin_staff_toggle": "Changed staff account status",
    "admin_staff_reset_password": "Reset staff password", "admin_export_workbook": "Exported store workbook",
    "admin_monthly_bills": "Downloaded bills archive", "admin_record_delivery_payment": "Recorded delivery payment"
}


def _staff_action_detail(endpoint):
    """Capture useful, non-secret context only; never log passwords or form contents."""
    if endpoint == "admin_update_order":
        order_id = str(request.view_args.get("order_id", "") if request.view_args else request.form.get("order_id", ""))[:50]
        status = str(request.form.get("status", ""))[:40]
        return "Order " + order_id + (" · Status: " + status if status else "")
    if endpoint in {"admin_save_delivery_person", "admin_toggle_delivery_person"}:
        return "Delivery partner record updated"
    if endpoint == "admin_record_delivery_payment":
        return "Delivery payment recorded for selected partner"
    if endpoint in {"admin_add_product", "admin_edit_product", "admin_update_stock"}:
        return "Product catalogue / stock record updated"
    return "Admin operation completed"


def _append_staff_activity(data, action, detail="", session_id=None, timestamp=None):
    now_text = timestamp or india_now().isoformat(timespec="seconds")
    record = {
        "id": uuid.uuid4().hex,
        "session_id": str(session_id or session.get("admin_session_log_id", "")),
        "staff_id": str(session.get("admin_staff_id", "")),
        "username": str(session.get("admin_username", "Staff"))[:40],
        "action": str(action)[:100], "detail": str(detail)[:180],
        "at": now_text, "last_seen_at": now_text,
        **_staff_device_summary(request.headers.get("User-Agent", "") if has_request_context() else "")
    }
    logs = data.setdefault("staff_activity_logs", [])
    logs.append(record)
    data["staff_activity_logs"] = logs[-2000:]
    return record

def save_data(data, delete_product_id=None):
    """Persist with optimistic concurrency; only explicit last-product deletion may empty products."""
    if has_request_context() and session.get("admin_role") == "staff" and request.method == "POST" and (request.endpoint or "").startswith("admin_"):
        endpoint = request.endpoint or "admin_action"
        if endpoint not in {"admin_login", "admin_logout", "admin_activity_logs"}:
            action = _STAFF_ACTION_LABELS.get(endpoint, "Updated " + endpoint.replace("admin_", "").replace("_", " "))
            _append_staff_activity(data, action, _staff_action_detail(endpoint))
    normalised = _normalise_store_data(data)
    expected_revision = int(normalised.get("_meta", {}).get("revision", 0))
    result = google_request(
        "save_all", normalised, expected_revision=expected_revision,
        delete_product_id=delete_product_id
    )
    if not isinstance(result, dict) or "revision" not in result:
        raise StoreError("Database save returned no revision confirmation.")

    saved = copy.deepcopy(normalised)
    saved["_meta"] = {
        "revision": int(result["revision"]),
        "updated_at": result.get("updated_at", "")
    }
    with _DATA_CACHE_LOCK:
        _DATA_CACHE["value"] = copy.deepcopy(saved)
        _DATA_CACHE["updated"] = time.monotonic()
    return result


def upload_drive_image(data_uri, folder_type, record_id, filename):
    """Upload an already browser-compressed image to its own Google Drive file."""
    if not data_uri:
        return ""
    match = re.fullmatch(r"data:(image/(?:jpeg|png|webp));base64,([A-Za-z0-9+/=]+)", data_uri)
    if not match:
        raise ValueError("Image format is not supported. Use JPG, PNG or WebP.")
    mime_type, encoded = match.groups()
    if len(encoded) > 850000:
        raise ValueError("Compressed image is still too large. Please choose a smaller image.")
    result = google_request("upload_file", {
        "folder_type": str(folder_type),
        "record_id": str(record_id),
        "filename": str(filename)[:120],
        "mime_type": mime_type,
        "base64": encoded
    })
    if not isinstance(result, dict) or not result.get("url"):
        raise StoreError("Google Drive did not return an image URL.")
    return result["url"]


def get_data_or_flash():
    try:
        return load_data()
    except StoreError as exc:
        logger.error("Database error: %s", exc)
        flash(str(exc), "error")
        return None


# ==========================================================
# SECURITY
# ==========================================================

def csrf_token():
    session.permanent = True
    if "customer_id" not in session:
        session["customer_id"] = uuid.uuid4().hex
    if "csrf_token" not in session:
        session["csrf_token"] = secrets.token_hex(32)
    return session["csrf_token"]


@app.before_request
def start_request_timer():
    g._asq_request_started = time.perf_counter()


@app.after_request
def log_request_timing(response):
    started = getattr(g, "_asq_request_started", None)
    if started is not None:
        elapsed_ms = (time.perf_counter() - started) * 1000
        response.headers["Server-Timing"] = "app;dur=%.1f" % elapsed_ms
        if elapsed_ms >= 700:
            logger.warning("Slow request: %s %s -> %s in %.0f ms",
                           request.method, request.path, response.status_code, elapsed_ms)
        else:
            logger.info("Request: %s %s -> %s in %.0f ms",
                        request.method, request.path, response.status_code, elapsed_ms)
    return response


@app.before_request
def protect_post_requests():
    if request.method == "POST":
        submitted = request.form.get("_csrf_token", "")

        # JSON API requests may use their own authentication.
        if request.is_json:
            return None

        expected = session.get("csrf_token", "")

        if not expected or not hmac.compare_digest(
            submitted, expected
        ):
            return "Invalid or expired form token. Please refresh.", 400


_DATABASE_WRITE_ENDPOINTS = {
    "profile", "checkout", "orders",
    "admin_add_product", "admin_edit_product", "admin_update_stock",
    "admin_delete_product", "admin_toggle_product", "admin_duplicate_product",
    "admin_update_order", "admin_categories", "admin_rename_category",
    "admin_delete_category", "admin_payment_update", "admin_settings",
    "admin_edit_customer", "admin_delete_customer",
    "account_register", "account_login", "account_logout", "account_change_password",
    "admin_delivery_team", "admin_toggle_delivery_person", "admin_toggle_customer_account",
    "admin_invoice_fields", "admin_delete_invoice_field", "admin_edit_invoice_values",
    "admin_staff_create", "admin_staff_update", "admin_staff_toggle", "admin_staff_reset_password",
    "admin_save_delivery_person", "admin_record_delivery_payment", "admin_staff_delete",
    "admin_activity_logs_delete", "admin_trash_restore", "admin_trash_permanent_delete"
}


@app.before_request
def serialize_database_writes():
    # Serialize only shared-database writes. Cart, wishlist and other
    # session-only requests no longer wait behind an Apps Script save.
    if request.method == "POST" and request.endpoint in _DATABASE_WRITE_ENDPOINTS:
        _WRITE_REQUEST_LOCK.acquire()
        g._asq_write_lock_acquired = True


@app.after_request
def release_database_write_lock(response):
    if getattr(g, "_asq_write_lock_acquired", False):
        g._asq_write_lock_acquired = False
        _WRITE_REQUEST_LOCK.release()
    return response


@app.teardown_request
def release_database_write_lock_on_error(error=None):
    if getattr(g, "_asq_write_lock_acquired", False):
        g._asq_write_lock_acquired = False
        _WRITE_REQUEST_LOCK.release()


@app.after_request
def compress_text_response(response):
    """Compress larger HTML/JSON responses without adding a dependency."""
    accepted = request.headers.get("Accept-Encoding", "").lower()
    if ("gzip" not in accepted or request.method == "HEAD"
            or response.status_code in (204, 304)
            or response.headers.get("Content-Encoding")
            or response.mimetype not in ("text/html", "application/json", "text/plain")
            or response.direct_passthrough):
        return response
    try:
        original = response.get_data()
        if len(original) < 1200:
            return response
        compressed = gzip.compress(original, compresslevel=5)
        if len(compressed) < len(original):
            response.set_data(compressed)
            response.headers["Content-Encoding"] = "gzip"
            response.headers["Content-Length"] = str(len(compressed))
            vary = response.headers.get("Vary", "")
            if "accept-encoding" not in vary.lower():
                response.headers["Vary"] = (vary + ", Accept-Encoding").strip(", ")
    except Exception:
        logger.exception("Response compression skipped")
    return response


@app.after_request
def privacy_headers(response):
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    if request.path in ("/profile", "/checkout", "/orders") or request.path.startswith("/admin"):
        response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, private"
        response.headers["Pragma"] = "no-cache"
    return response


def _cached_store_settings():
    # Never trigger a remote API call from a template context processor.
    with _DATA_CACHE_LOCK:
        cached = _DATA_CACHE.get("value")
        settings = cached.get("settings", {}) if isinstance(cached, dict) else {}
        return {**DEFAULT_DATA["settings"], **(settings if isinstance(settings, dict) else {})}


@app.context_processor
def inject_globals():
    settings = _cached_store_settings()
    return {
        "csrf_token": csrf_token,
        "current_year": datetime.now().year,
        "store_name": settings.get("store_name") or "Store",
        "brand_name": settings.get("brand_name") or settings.get("store_name") or "Store",
        "brand_tagline": settings.get("brand_tagline", ""),
        "store_settings": settings
    }


ADMIN_PERMISSION_ENDPOINTS = {
    "admin_dashboard": "dashboard", "admin_dashboard_chart_data": "dashboard", "admin_products": "products", "admin_add_product": "products",
    "admin_edit_product": "products", "admin_update_stock": "products", "admin_duplicate_product": "products",
    "admin_toggle_product": "products", "admin_delete_product": "products",
    "admin_categories": "categories", "admin_rename_category": "categories", "admin_delete_category": "categories",
    "admin_orders": "orders", "admin_update_order": "orders", "admin_delete_order": "orders",
    "admin_delivery_team": "delivery_team", "admin_toggle_delivery_person": "delivery_team",
    "admin_save_delivery_person": "delivery_team", "admin_record_delivery_payment": "delivery_team",
    "admin_returns": "returns", "admin_inventory": "inventory", "admin_payments": "payments",
    "admin_payment_update": "payments", "admin_reports": "reports", "admin_settings": "settings",
    "admin_invoice_fields": "invoice", "admin_delete_invoice_field": "invoice",
    "admin_edit_invoice_values": "orders", "admin_customers": "customers", "admin_edit_customer": "customers",
    "admin_delete_customer": "customers", "admin_toggle_customer_account": "customers", "admin_customer_history": "customers",
    "admin_customer_care": "customer_care", "admin_publish_announcement": "customer_care",
    "admin_issue_temp_password": "customer_care", "admin_close_recovery": "customer_care",
    "admin_delete_recovery": "customer_care", "admin_delete_announcement": "customer_care",
    "admin_export": "exports", "admin_export_workbook": "exports", "admin_monthly_bills": "exports",
    "database_check": "settings", "admin_activity_logs": "settings", "admin_staff_create": "settings", "admin_staff_update": "settings",
    "admin_staff_toggle": "settings", "admin_staff_reset_password": "settings",
    "admin_staff_delete": "settings", "admin_activity_logs_delete": "settings", "admin_trash": "settings",
    "admin_trash_restore": "settings", "admin_trash_permanent_delete": "settings"
}
ADMIN_PERMISSION_LABELS = {
    "dashboard": "Dashboard", "products": "Products", "categories": "Categories",
    "orders": "Orders (view & update)", "delivery_team": "Delivery Team",
    "returns": "Returns / Refunds", "inventory": "Inventory", "payments": "Payments",
    "reports": "Reports", "settings": "Store Settings & Team Access",
    "invoice": "Invoice Builder", "customers": "Customer Accounts",
    "customer_care": "Customer Care & Offers", "exports": "Export Data & Bills"
}

def _staff_landing_endpoint():
    permissions = set(session.get("admin_permissions", []))
    preferred = [("orders", "admin_orders"), ("delivery_team", "admin_delivery_team"),
                 ("products", "admin_products"), ("inventory", "admin_inventory"),
                 ("customers", "admin_customers"), ("reports", "admin_reports"),
                 ("dashboard", "admin_dashboard")]
    for permission, endpoint in preferred:
        if permission in permissions:
            return endpoint
    return "admin_logout"

def admin_can(permission):
    if not session.get("admin_logged_in"):
        return False
    if session.get("admin_role") != "staff":
        return True
    return permission in set(session.get("admin_permissions", []))

app.jinja_env.globals["admin_can"] = admin_can

def admin_required(fn):
    @wraps(fn)
    def wrapper(*args, **kwargs):
        if not session.get("admin_logged_in"):
            return redirect(url_for("admin_login"))
        if session.get("admin_role") == "staff":
            try:
                current_data = load_data()
                staff = next((a for a in current_data.get("staff_accounts", [])
                              if str(a.get("id")) == str(session.get("admin_staff_id"))), None)
                if (not staff or not staff.get("active", True)
                        or str(staff.get("auth_version", "")) != str(session.get("admin_staff_auth_version", ""))):
                    session.clear()
                    flash("This staff account is inactive. Contact the store owner.", "error")
                    return redirect(url_for("admin_login"))
                permissions = list(staff.get("permissions", []))
                session["admin_permissions"] = permissions
            except StoreError:
                flash("Could not verify staff access right now. Please retry.", "error")
                return redirect(url_for("admin_login"))
            permission = ADMIN_PERMISSION_ENDPOINTS.get(request.endpoint)
            if not permission or permission not in set(session.get("admin_permissions", [])):
                landing = _staff_landing_endpoint()
                if landing == request.endpoint or landing == "admin_logout":
                    flash("You do not have permission to open that section.", "error")
                    return redirect(url_for("admin_logout"))
                flash("That section is not enabled for your account.", "error")
                return redirect(url_for(landing))
        return fn(*args, **kwargs)
    return wrapper


def money(value):
    try:
        return "₹{:,.2f}".format(float(value))
    except (ValueError, TypeError):
        return "₹0.00"


def get_low_stock_threshold(data):
    settings = data.get("settings", {}) if isinstance(data, dict) else {}
    try:
        return min(10000, max(1, int(settings.get("low_stock_threshold", 5))))
    except (TypeError, ValueError, AttributeError):
        return 5


app.jinja_env.filters["money"] = money


# ==========================================================
# SHARED DESIGN - HTML + CSS + JAVASCRIPT
# ==========================================================

BASE_HTML = r"""
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#ffffff">
<title>{{ title }} | {{ store_name }}</title>

<style>
:root {
    --primary:#176b45;
    --primary-dark:#105437;
    --primary-light:#eaf5ee;
    --accent:#f4a62a;
    --text:#202a24;
    --muted:#778078;
    --border:#e8ece8;
    --surface:#ffffff;
    --background:#f7f9f7;
    --danger:#d94343;
    --shadow:0 8px 28px rgba(20,45,28,.07);
    --radius:16px;
}

* { box-sizing:border-box; }

body {
    margin:0;
    background:var(--background);
    color:var(--text);
    font-family:Inter,-apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif;
}

a { text-decoration:none; color:inherit; }
button,input,select,textarea { font:inherit; }
button { cursor:pointer; }

.top-strip {
    background:var(--primary-dark);
    color:white;
    text-align:center;
    padding:8px;
    font-size:12px;
    letter-spacing:.3px;
}

.header {
    background:white;
    border-bottom:1px solid var(--border);
    position:sticky;
    top:0;
    z-index:20;
}

.header-inner {
    max-width:1250px;
    margin:auto;
    min-height:76px;
    padding:12px 22px;
    display:flex;
    align-items:center;
    justify-content:space-between;
    gap:20px;
}

.brand {
    display:flex;
    align-items:center;
    gap:11px;
    font-size:20px;
    font-weight:900;
    letter-spacing:-.7px;
}

.brand-mark {
    background:var(--primary);
    color:white;
    width:43px;
    height:43px;
    display:grid;
    place-items:center;
    border-radius:13px;
    font-size:17px;
}

.brand small {
    display:block;
    font-size:9px;
    letter-spacing:2px;
    color:var(--primary);
    margin-top:3px;
}

.nav {
    display:flex;
    align-items:center;
    gap:25px;
    font-size:14px;
    font-weight:650;
}

.nav a:hover { color:var(--primary); }

.header-actions {
    display:flex;
    gap:10px;
    align-items:center;
}

.icon-link {
    border:1px solid var(--border);
    padding:10px 13px;
    border-radius:12px;
    background:white;
    font-size:13px;
}

.icon-link:hover {
    background:var(--primary-light);
    border-color:var(--primary);
}

.mobile-toggle {
    display:none;
    border:1px solid var(--border);
    background:white;
    padding:10px;
    border-radius:10px;
}

.container {
    max-width:1250px;
    margin:auto;
    padding:28px 22px 55px;
}

.hero {
    background:linear-gradient(115deg,#124c34,#218052);
    border-radius:24px;
    min-height:310px;
    padding:48px;
    color:white;
    display:flex;
    justify-content:space-between;
    align-items:center;
    overflow:hidden;
    position:relative;
}

.hero:after {
    content:"";
    position:absolute;
    width:300px;
    height:300px;
    border:45px solid rgba(255,255,255,.07);
    border-radius:50%;
    right:7%;
    top:-70px;
}

.hero-content { position:relative; z-index:1; max-width:570px; }

.hero-tag {
    display:inline-block;
    padding:8px 13px;
    background:rgba(255,255,255,.15);
    border-radius:30px;
    font-size:12px;
    margin-bottom:16px;
}

.hero h1 {
    font-size:clamp(30px,5vw,49px);
    line-height:1.12;
    margin:0 0 14px;
    letter-spacing:-1.5px;
}

.hero p {
    color:#e0f0e6;
    line-height:1.7;
    max-width:470px;
}

.hero-emoji {
    font-size:105px;
    position:relative;
    z-index:1;
    margin-right:45px;
}

.btn {
    display:inline-flex;
    align-items:center;
    justify-content:center;
    gap:7px;
    border:0;
    padding:12px 17px;
    border-radius:11px;
    background:var(--primary);
    color:white;
    font-weight:700;
    font-size:13px;
    transition:.2s;
}

.btn:hover {
    background:var(--primary-dark);
    transform:translateY(-1px);
}

.btn-white {
    background:white;
    color:var(--primary-dark);
    margin-top:10px;
}

.btn-outline {
    background:white;
    color:var(--text);
    border:1px solid var(--border);
}

.btn-danger { background:var(--danger); }
.btn-small { padding:9px 12px; font-size:12px; }

.section-head {
    display:flex;
    align-items:end;
    justify-content:space-between;
    gap:15px;
    margin:35px 0 18px;
}

.section-head h2 {
    font-size:23px;
    margin:0 0 5px;
    letter-spacing:-.5px;
}

.section-head p {
    margin:0;
    color:var(--muted);
    font-size:13px;
}

.toolbar {
    display:flex;
    gap:12px;
    margin-bottom:20px;
    flex-wrap:wrap;
}

.search-box {
    flex:1;
    min-width:220px;
    position:relative;
}

.search-box input {
    width:100%;
    border:1px solid var(--border);
    border-radius:12px;
    background:white;
    padding:14px 15px;
    outline:none;
}

.search-box input:focus,
.field input:focus,
.field textarea:focus,
.field select:focus {
    border-color:var(--primary);
    box-shadow:0 0 0 3px rgba(23,107,69,.08);
}

.category-select {
    border:1px solid var(--border);
    background:white;
    padding:12px;
    border-radius:12px;
    min-width:160px;
}

.product-grid {
    display:grid;
    grid-template-columns:repeat(4,minmax(0,1fr));
    gap:18px;
}

.product-card {
    background:white;
    border:1px solid var(--border);
    border-radius:17px;
    overflow:hidden;
    transition:.2s;
    position:relative;
}

.product-card:hover {
    transform:translateY(-4px);
    box-shadow:var(--shadow);
}

.product-image {
    height:190px;
    background:#f5f8f5;
    display:grid;
    place-items:center;
    padding:15px;
    position:relative;
}

.product-image img {
    width:100%;
    height:100%;
    object-fit:contain;
}

.product-placeholder { font-size:65px; }

.admin-product-thumb {
    width:54px;
    height:54px;
    display:block;
    object-fit:contain;
    background:#f5f8f5;
    border:1px solid var(--border);
    border-radius:10px;
    padding:4px;
}
.admin-product-thumb-placeholder {
    width:54px;
    height:54px;
    display:grid;
    place-items:center;
    background:#f5f8f5;
    border:1px solid var(--border);
    border-radius:10px;
    font-size:24px;
}

.product-info { padding:16px; }

.product-category {
    font-size:10px;
    color:var(--primary);
    text-transform:uppercase;
    letter-spacing:1px;
    font-weight:800;
}

.product-name {
    font-size:15px;
    margin:7px 0;
    min-height:37px;
}

.product-description {
    color:var(--muted);
    font-size:12px;
    min-height:32px;
}

.product-bottom {
    display:flex;
    justify-content:space-between;
    align-items:center;
    gap:8px;
    margin-top:14px;
}

.product-price { font-size:17px; font-weight:850; }

.stock-label { font-size:11px; color:var(--muted); margin-top:5px; }

.add-btn {
    background:var(--primary-light);
    color:var(--primary);
    border:0;
    padding:10px 12px;
    border-radius:10px;
    font-weight:800;
}

.add-btn:hover { background:var(--primary); color:white; }

.badge {
    display:inline-block;
    padding:6px 10px;
    background:var(--primary-light);
    color:var(--primary);
    border-radius:30px;
    font-size:11px;
    font-weight:750;
}

.badge-red { background:#fff0ed; color:#c33b31; }
.badge-orange { background:#fff5df; color:#986400; }

.card {
    background:white;
    border:1px solid var(--border);
    border-radius:var(--radius);
    padding:22px;
    box-shadow:0 3px 15px rgba(20,45,28,.025);
}

.grid-2 {
    display:grid;
    grid-template-columns:1fr 1fr;
    gap:20px;
}

.grid-3 {
    display:grid;
    grid-template-columns:repeat(3,1fr);
    gap:18px;
}

.stat-card {
    background:white;
    border:1px solid var(--border);
    border-radius:16px;
    padding:21px;
}

.stat-card .stat-icon {
    font-size:23px;
    margin-bottom:12px;
}

.stat-card .stat-value {
    font-size:27px;
    font-weight:850;
    margin:5px 0;
}

.stat-card .stat-label {
    font-size:12px;
    color:var(--muted);
}

.field { margin-bottom:16px; }

.field label {
    display:block;
    font-size:12px;
    font-weight:750;
    margin-bottom:7px;
}

.field input,
.field textarea,
.field select {
    width:100%;
    padding:13px;
    border:1px solid var(--border);
    border-radius:10px;
    background:white;
    outline:none;
}

.field textarea { min-height:100px; resize:vertical; }

.form-grid {
    display:grid;
    grid-template-columns:1fr 1fr;
    gap:15px;
}

.table-wrap {
    width:100%;
    overflow-x:auto;
    background:white;
    border:1px solid var(--border);
    border-radius:14px;
}

table {
    width:100%;
    border-collapse:collapse;
    min-width:650px;
}

th,td {
    padding:14px 16px;
    border-bottom:1px solid var(--border);
    text-align:left;
    font-size:13px;
}

th {
    background:#f7faf7;
    color:#657067;
    font-size:11px;
    text-transform:uppercase;
    letter-spacing:.6px;
}

tr:last-child td { border-bottom:0; }

.cart-layout {
    display:grid;
    grid-template-columns:1.6fr .8fr;
    gap:22px;
    align-items:start;
}

.cart-item {
    display:flex;
    gap:15px;
    align-items:center;
    padding:16px 0;
    border-bottom:1px solid var(--border);
}

.cart-item:last-child { border:0; }

.cart-thumb {
    width:75px;
    height:75px;
    background:#f4f7f4;
    border-radius:12px;
    display:grid;
    place-items:center;
    overflow:hidden;
    flex-shrink:0;
}

.cart-thumb img { width:100%; height:100%; object-fit:contain; }

.qty-control {
    display:flex;
    align-items:center;
    gap:10px;
    margin-top:9px;
}

.qty-control button {
    width:28px;
    height:28px;
    border:1px solid var(--border);
    border-radius:8px;
    background:white;
}

.summary-line {
    display:flex;
    justify-content:space-between;
    margin:14px 0;
    font-size:14px;
}

.summary-total {
    font-weight:900;
    font-size:20px;
    padding-top:15px;
    border-top:1px solid var(--border);
}

.flash {
    padding:13px 16px;
    border-radius:11px;
    margin-bottom:15px;
    font-size:13px;
    background:#eaf5ee;
    color:#176b45;
}

.flash.error { background:#fff0ed; color:#b9322a; }

.empty {
    text-align:center;
    padding:55px 20px;
    color:var(--muted);
}

.empty .empty-icon { font-size:55px; }

.footer {
    background:#142c20;
    color:#e5eee7;
    padding:40px 22px;
    margin-top:35px;
}

.footer-inner {
    max-width:1250px;
    margin:auto;
    display:flex;
    justify-content:space-between;
    gap:20px;
    flex-wrap:wrap;
}

.footer p { color:#aebdb2; font-size:12px; }

.admin-layout {
    display:grid;
    grid-template-columns:230px 1fr;
    gap:22px;
    align-items:start;
}

.sidebar {
    background:#173d2b;
    color:white;
    padding:18px;
    border-radius:16px;
    position:sticky;
    top:100px;
}

.sidebar a {
    display:block;
    padding:12px;
    margin:4px 0;
    border-radius:9px;
    font-size:13px;
}

.sidebar a:hover { background:rgba(255,255,255,.13); }

.sidebar .side-title {
    color:#a9c8b4;
    font-size:10px;
    padding:15px 12px 5px;
    letter-spacing:1px;
    text-transform:uppercase;
}

.admin-main { min-width:0; }

.login-wrap {
    max-width:420px;
    margin:45px auto;
}

.login-brand { text-align:center; margin-bottom:25px; }

.status-select {
    padding:9px;
    border:1px solid var(--border);
    border-radius:8px;
    background:white;
}

.toast {
    position:fixed;
    bottom:20px;
    right:20px;
    background:#173d2b;
    color:white;
    padding:14px 19px;
    border-radius:12px;
    z-index:100;
    opacity:0;
    transform:translateY(15px);
    transition:.25s;
    pointer-events:none;
}

.toast.show { opacity:1; transform:translateY(0); }

.hidden { display:none !important; }
.floating-cart{position:fixed;right:18px;bottom:18px;z-index:80;background:var(--primary);color:#fff;padding:14px 18px;border-radius:999px;box-shadow:0 8px 28px rgba(0,0,0,.2);font-size:13px;font-weight:800;display:flex;gap:10px;align-items:center}
.floating-cart strong{background:rgba(255,255,255,.18);padding:4px 8px;border-radius:20px}
.admin-actions{display:flex;gap:7px;flex-wrap:wrap}
.order-detail{background:#f8fbf8;border:1px solid var(--border);border-radius:12px;padding:13px;margin:8px 0;line-height:1.65;font-size:12px}
.map-frame{width:100%;height:280px;border:0;border-radius:12px;background:#eef3ee}
.status-timeline{display:grid;grid-template-columns:repeat(auto-fit,minmax(115px,1fr));gap:8px;margin:15px 0}
.status-step{padding:10px;border:1px solid var(--border);border-radius:10px;font-size:11px;text-align:center;background:#fff}
.status-step.active{background:var(--primary-light);border-color:var(--primary);color:var(--primary);font-weight:800}
.my-order-list{display:grid;grid-template-columns:repeat(auto-fit,minmax(250px,1fr));gap:12px}
.my-order-card{border:1px solid var(--border);border-radius:14px;padding:14px;background:#fff;min-width:0}
.my-order-top,.my-order-bottom{display:flex;justify-content:space-between;align-items:flex-start;gap:10px}
.my-order-items{display:grid;gap:5px;padding:12px 0;color:var(--muted);font-size:12px}
.my-order-bottom{align-items:center;border-top:1px solid var(--border);padding-top:10px}
.my-order-card .admin-actions form{margin:0}

.location-panel{display:grid;gap:10px;padding:17px;border:1px solid #dcebe0;background:#f3faf5;border-radius:14px;margin:16px 0}
.location-panel p,.muted-note{color:var(--muted);font-size:12px;line-height:1.6;margin:5px 0}
.location-panel small{color:var(--primary);font-weight:700}
.upi-panel{border:1px solid #f2d79c;background:#fffaf0;border-radius:15px;padding:18px;margin:14px 0}
.upi-panel p{font-size:13px;line-height:1.6}
.qr-box{background:white;border:1px dashed #d8ded8;border-radius:12px;padding:12px;text-align:center;margin:12px 0}
.qr-box img{max-width:190px;max-height:190px;object-fit:contain}
.image-preview{margin-top:10px;min-height:90px;max-width:240px;padding:10px;border:1px dashed #d6dfd7;border-radius:12px;color:var(--muted);font-size:12px;display:grid;place-items:center}
.image-preview img{max-width:100%;max-height:180px;object-fit:contain}
.profile-progress{display:flex;justify-content:space-between;gap:12px;align-items:center;margin-bottom:20px;font-weight:750}
.product-card .product-image{background:linear-gradient(145deg,#f7faf7,#eef5ef)}
.product-card .product-info{display:flex;flex-direction:column}
.product-description{line-height:1.5}
.order-summary-card{position:sticky;top:95px}
.btn:focus-visible,button:focus-visible,a:focus-visible,input:focus-visible,select:focus-visible,textarea:focus-visible{outline:3px solid rgba(23,107,69,.25);outline-offset:2px}


/* A Square Supermart modern storefront enhancements */
.store-announcement-stack{display:grid;gap:9px;margin:0 0 20px}
.store-announcement{display:flex;align-items:center;gap:12px;padding:13px 15px;border:1px solid #f1dca9;border-radius:14px;background:linear-gradient(110deg,#fff9e9,#fff);box-shadow:0 5px 18px rgba(110,80,20,.06)}
.store-announcement .announcement-icon{font-size:22px}.store-announcement p{margin:3px 0 0;color:var(--muted);font-size:13px;line-height:1.5}.announcement-tag{margin-left:auto;background:#fff0c8;color:#805b0a;border-radius:30px;padding:5px 9px;font-size:10px;font-weight:850;white-space:nowrap}
.category-quick-picks{display:flex;gap:8px;overflow-x:auto;padding:3px 0 12px;scrollbar-width:thin}
.category-chip{border:1px solid var(--border);border-radius:999px;background:#fff;padding:9px 14px;white-space:nowrap;font-size:12px;font-weight:750;color:var(--text);cursor:pointer}
.category-chip.is-active,.category-chip:hover{background:var(--primary);border-color:var(--primary);color:#fff}
.splash-screen{position:fixed;inset:0;z-index:9999;display:grid;place-items:center;background:radial-gradient(circle at 50% 40%,#287b50 0,#12452f 52%,#09291b 100%);color:#fff;opacity:1;visibility:visible;transition:opacity .45s ease,visibility .45s ease}
.splash-screen.is-hidden{opacity:0;visibility:hidden;pointer-events:none}
.splash-inner{text-align:center;padding:24px;animation:splash-rise .8s cubic-bezier(.2,.8,.2,1) both}
.splash-logo{width:76px;height:76px;margin:0 auto 18px;display:grid;place-items:center;border:1px solid rgba(255,255,255,.45);border-radius:24px;background:rgba(255,255,255,.13);font-size:28px;font-weight:950;box-shadow:0 16px 50px rgba(0,0,0,.2);animation:splash-pulse 1.4s ease-in-out infinite}
.splash-title{font-size:clamp(26px,6vw,44px);font-weight:950;letter-spacing:2px;margin:0;text-shadow:0 5px 25px rgba(0,0,0,.2)}
.splash-sub{font-size:11px;letter-spacing:5px;color:#d9f2e1;margin-top:8px}
.splash-line{width:150px;height:3px;border-radius:9px;background:rgba(255,255,255,.2);margin:24px auto 0;overflow:hidden}
.splash-line:after{content:"";display:block;width:45%;height:100%;background:#ffc45b;border-radius:9px;animation:splash-load 1.25s ease-in-out infinite}
@keyframes splash-rise{from{opacity:0;transform:translateY(18px) scale(.96)}to{opacity:1;transform:translateY(0) scale(1)}}
@keyframes splash-pulse{50%{transform:scale(1.06);box-shadow:0 18px 55px rgba(0,0,0,.28)}}
@keyframes splash-load{from{transform:translateX(-110%)}to{transform:translateX(240%)}}
.hero{background:radial-gradient(circle at 85% 20%,rgba(255,255,255,.18),transparent 26%),linear-gradient(118deg,#0d3e2a,#176b45 58%,#26935d);box-shadow:0 18px 45px rgba(16,84,55,.16)}
.hero:before{content:"";position:absolute;inset:0;background:linear-gradient(90deg,transparent 60%,rgba(255,255,255,.035));pointer-events:none}
.product-card{box-shadow:0 5px 18px rgba(20,45,28,.035)}
.product-card:hover{border-color:#c6dfcd;box-shadow:0 16px 35px rgba(20,70,40,.12)}
.product-image{background:linear-gradient(145deg,#fbfdfb,#edf5ef)}
.wishlist-btn{border:1px solid #e5ece6;background:#fff;color:#a34a55;border-radius:10px;padding:8px 10px;font-weight:800}
.wishlist-btn:hover{background:#fff1f2;border-color:#f2cbd0}.wishlist-btn.is-active{color:#e1263c;background:#fff0f2;border-color:#f4b9c1}.wishlist-btn{font-size:18px;min-width:40px}
.store-feature{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px;margin:22px 0}
.store-feature .card{padding:17px}
.store-feature strong{display:block;margin:7px 0}
.store-feature p{margin:0;color:var(--muted);font-size:12px;line-height:1.55}
.sort-select{border:1px solid var(--border);background:#fff;padding:12px;border-radius:12px}
.invoice-paper{max-width:850px;margin:30px auto;background:#fff;padding:34px;border:1px solid #e6ece7;border-radius:16px}
.invoice-table{width:100%;border-collapse:collapse;margin:20px 0}
.invoice-table th,.invoice-table td{padding:11px;border-bottom:1px solid #e8ece8;text-align:left;font-size:13px}
.invoice-table th:last-child,.invoice-table td:last-child{text-align:right}
@media(max-width:720px){.store-feature{grid-template-columns:1fr}.invoice-paper{margin:10px;padding:18px}.splash-logo{width:66px;height:66px}}
@media(prefers-reduced-motion:reduce){.splash-inner,.splash-logo,.splash-line:after{animation:none!important}.splash-screen{transition:none}}
.brand-logo-img{width:46px;height:46px;object-fit:contain;flex:0 0 46px;border-radius:10px;background:#fff;padding:3px;border:1px solid var(--border)}
.splash-logo img{width:100%;height:100%;object-fit:contain;border-radius:inherit;padding:7px;background:#fff}
.hero{position:relative;overflow:hidden}.hero-banner-media{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;opacity:.22;pointer-events:none}.hero-content,.hero-emoji{position:relative;z-index:1}
img{max-width:100%}
.container img,.admin-main img{max-width:100%;}
.product-image{height:clamp(150px,18vw,210px);min-height:150px;padding:10px;overflow:hidden;display:flex;align-items:center;justify-content:center}.product-image img{display:block;max-width:100%;max-height:100%;width:100%;height:100%;object-fit:contain;object-position:center}
.admin-main .table-wrap img{max-width:clamp(42px,7vw,88px);height:auto;object-fit:contain}
.customer-history-dialog img{max-width:100%;height:auto;object-fit:contain}.customer-history-dialog .card{min-width:0;overflow-wrap:anywhere}
@media(max-width:760px){.admin-main .table-wrap{max-width:100%;overflow-x:auto}.admin-main .table-wrap table{min-width:680px}.customer-history-dialog{width:calc(100vw - 18px)!important;max-width:none!important}.invoice-paper{max-width:100%}}
.product-info{min-width:0}.product-name{font-size:14px;line-height:1.35;min-height:2.7em;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;overflow-wrap:anywhere}
.my-order-item{display:flex;align-items:center;gap:10px;min-width:0;padding:7px 0;border-bottom:1px solid var(--border)}.my-order-item img{width:54px;height:54px;flex:0 0 54px;object-fit:contain;border:1px solid var(--border);border-radius:10px;background:#fff;padding:4px}.my-order-item .item-copy{min-width:0;overflow-wrap:anywhere}.tracking-item-image{width:72px;height:72px;object-fit:contain;border:1px solid var(--border);border-radius:12px;background:#fff;padding:5px;flex:0 0 72px}
.brand-upload-preview{min-height:100px;display:flex;align-items:center;justify-content:center;border:1px dashed var(--border);border-radius:12px;padding:10px;background:#fafcfb}.brand-upload-preview img{max-width:100%;max-height:150px;object-fit:contain}
.invoice-brand-logo{width:auto;height:auto;max-width:104px;max-height:64px;object-fit:contain;object-position:left center;display:block;margin:0 0 9px;padding:4px;background:#fff;border:1px solid #edf1ed;border-radius:9px;box-sizing:border-box}.invoice-brand-wrap{width:112px;height:70px;display:flex;align-items:center;justify-content:flex-start;overflow:hidden;margin-bottom:8px}.invoice-store-contact{font-size:12px;color:#66736a;line-height:1.6}
@keyframes asqFadeUp{from{opacity:0;transform:translateY(12px)}to{opacity:1;transform:translateY(0)}}
@keyframes asqSoftPop{from{opacity:0;transform:scale(.97)}to{opacity:1;transform:scale(1)}}
.admin-main .section-head h2{display:flex;align-items:center;gap:9px;flex-wrap:wrap}
.admin-info-btn{width:22px;height:22px;border:1px solid #d9dedb;border-radius:50%;background:#eef0ef;color:#68716c;font-size:12px;font-weight:900;line-height:1;display:inline-grid;place-items:center;padding:0;cursor:pointer;vertical-align:middle;transition:transform .18s,background .18s}
.admin-info-btn:hover{background:#e1e6e2;transform:translateY(-1px)}
.period-filter-bar{display:flex;align-items:end;gap:9px;flex-wrap:wrap;padding:12px;background:linear-gradient(135deg,#fbfdfb,#f5f9f6);border:1px solid var(--border);border-radius:14px;margin:12px 0 16px}
.filter-field{display:flex;flex-direction:column;gap:5px;min-width:118px;font-size:11px;font-weight:800;color:var(--muted)}
.filter-field .sort-select{min-width:118px;padding:10px 12px}
@media(max-width:640px){.period-filter-bar>*{flex:1 1 42%}.period-filter-bar input{flex-basis:100%!important}.filter-field{min-width:calc(50% - 8px)}}
.asq-help-dialog,.asq-settings-dialog{border:0;border-radius:22px;padding:0;width:min(560px,calc(100vw - 28px));max-width:560px;max-height:min(86vh,760px);overflow:auto;box-shadow:0 28px 90px rgba(9,35,21,.28);animation:asqSoftPop .2s ease-out}
.asq-help-dialog::backdrop,.asq-settings-dialog::backdrop{background:rgba(8,22,14,.58);backdrop-filter:blur(4px)}
.asq-dialog-head{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:18px 20px;border-bottom:1px solid var(--border);position:sticky;top:0;background:#fff;z-index:2}
.asq-dialog-head h3{margin:0;font-size:17px}
.asq-dialog-close{width:34px;height:34px;border:1px solid var(--border);border-radius:10px;background:#f7f9f7;font-size:20px;color:#526057}
.asq-help-body{padding:20px;line-height:1.7;color:#536057;font-size:14px}
.settings-edit-launch{display:flex;align-items:center;justify-content:space-between;gap:15px;flex-wrap:wrap;padding:20px;background:linear-gradient(120deg,#f2faf4,#fff);border:1px solid #dcebe0;border-radius:18px;margin-bottom:16px;animation:asqFadeUp .3s ease-out}
.settings-edit-launch p{margin:5px 0 0;color:var(--muted);font-size:13px}
.asq-settings-dialog{width:min(980px,calc(100vw - 24px));max-width:980px}
.asq-settings-dialog .card{border:0;box-shadow:none;border-radius:0;padding:20px}
.asq-settings-dialog .asq-dialog-head{padding:17px 20px}
.admin-main .card,.admin-main .stat-card,.admin-main .table-wrap{animation:asqFadeUp .22s ease-out both}
@media(prefers-reduced-motion:reduce){.admin-main .card,.admin-main .stat-card,.admin-main .table-wrap,.settings-edit-launch{animation:none!important}}
@media(max-width:720px){.product-image{height:clamp(112px,32vw,150px);min-height:112px;padding:7px}.product-name{font-size:12px;min-height:2.7em}.brand-logo-img{width:38px;height:38px;flex-basis:38px}.my-order-item img{width:48px;height:48px;flex-basis:48px}.invoice-paper{margin:8px;padding:14px}.asq-settings-dialog .card{padding:14px}.settings-edit-launch{padding:15px}}

@media(max-width:950px) {
    .product-grid { grid-template-columns:repeat(3,1fr); }
    .nav { gap:13px; }
}

@media(max-width:720px) {
    .header-inner { min-height:65px; padding:10px 15px; }
    .mobile-toggle { display:block; }
    .nav {
        display:none;
        position:absolute;
        top:65px;
        left:0;
        right:0;
        background:white;
        padding:17px;
        flex-direction:column;
        align-items:stretch;
        border-bottom:1px solid var(--border);
    }
    .nav.open { display:flex; }
    .header-actions .icon-link { padding:9px; }
    .brand { font-size:16px; }
    .brand-mark { width:37px; height:37px; }
    .container { padding:20px 14px 40px; }
    .hero { padding:28px 23px; min-height:280px; }
    .hero-emoji { font-size:60px; margin:0; }
    .product-grid { grid-template-columns:repeat(2,minmax(0,1fr)); gap:11px; }
    .product-image { height:145px; }
    .product-info { padding:12px; }
    .product-name { font-size:13px; }
    .product-price { font-size:15px; }
    .add-btn { padding:9px; font-size:11px; }
    .grid-2,.grid-3,.cart-layout { grid-template-columns:1fr; }
    .admin-layout { grid-template-columns:1fr; }
    .sidebar { position:static; }
    .sidebar-links { display:grid; grid-template-columns:1fr 1fr; }
    .form-grid { grid-template-columns:1fr; }
    .section-head h2 { font-size:20px; }
}

@media(max-width:390px) {
    .product-grid { grid-template-columns:1fr 1fr; }
    .hero-emoji { display:none; }
}

/* Polished 2D dashboard and customer experience */
.card:has(> #monthlySalesChart), .card:has(> #productLiveCard){box-shadow:0 12px 34px rgba(28,112,75,.07)}
#monthlySalesChart,#monthlySalesLine,#orderStatusPie{filter:drop-shadow(0 5px 10px rgba(26,116,75,.10))}
.my-order-card{border:1px solid rgba(28,135,84,.16);box-shadow:0 7px 22px rgba(30,80,55,.045);transition:transform .18s ease,box-shadow .18s ease,border-color .18s ease}
.my-order-card:hover{transform:translateY(-2px);border-color:rgba(28,135,84,.34);box-shadow:0 12px 28px rgba(30,120,75,.10)}
.status-timeline{gap:8px}.status-step{border-radius:12px;padding:10px 12px;background:rgba(100,120,110,.07);border:1px solid rgba(100,120,110,.10);transition:all .2s ease}.status-step.active{background:rgba(27,145,91,.12);border-color:rgba(27,145,91,.35);box-shadow:0 0 18px rgba(27,145,91,.13);color:var(--primary);font-weight:800}
@media(prefers-reduced-motion:reduce){.my-order-card,.status-step{transition:none}}
</style>
</head>

<body>

{% if not admin_page %}
<div class="splash-screen" id="storeSplash" aria-label="{{ store_name }} loading">
 <div class="splash-inner"><div class="splash-logo">{% if store_settings.get('store_logo_image') %}<img src="{{ store_settings.get('store_logo_image')|image_src('240') }}" alt="{{ brand_name }} logo">{% else %}{{ brand_name[:2]|upper }}{% endif %}</div><h1 class="splash-title">{{ brand_name }}</h1><div class="splash-sub">{{ brand_tagline }}</div><div class="splash-line"></div></div>
</div>
{% endif %}

{% if not admin_page %}
<div class="top-strip">
    Fresh products • Great prices • Easy shopping
</div>
{% endif %}

<header class="header">
    <div class="header-inner">
        <a class="brand" href="{{ url_for('home') }}">
            {% if store_settings.get('store_logo_image') %}<img class="brand-logo-img" src="{{ store_settings.get('store_logo_image')|image_src('160') }}" alt="{{ brand_name }} logo" loading="eager" decoding="async">{% else %}<span class="brand-mark">{{ brand_name[:2]|upper }}</span>{% endif %}
            <span>
                {{ brand_name }}
                <small>{{ brand_tagline }}</small>
            </span>
        </a>

        {% if admin_page %}
        <div class="header-actions">
            <a class="icon-link" href="{{ url_for('home') }}">View Store ↗</a>
            {% if session.get('admin_logged_in') %}
            <a class="icon-link" href="{{ url_for('admin_logout') }}">Logout</a>
            {% endif %}
        </div>
        {% else %}
        <button class="mobile-toggle" onclick="toggleMenu()">☰</button>
        <nav class="nav" id="mainNav">
            <a href="{{ url_for('home') }}">Home</a>
            <a href="{{ url_for('home') }}#products">Shop</a>
            <a href="{{ url_for('cart') }}">Cart</a>
            <a href="{{ url_for('orders') }}">My Orders</a>
            <a href="{{ url_for('wishlist') }}">♡ Wishlist</a>
            <a href="{{ url_for('store_info') }}">Store Info</a>
            <a href="{{ url_for('profile') }}">My Profile</a>
            {% if session.get('customer_logged_in') %}<a href="{{ url_for('account_change_password') }}">Change Password</a><a href="{{ url_for('account_logout') }}">Logout</a>{% else %}<a href="{{ url_for('account_login') }}">Login / Create Account</a>{% endif %}
        </nav>
        <div class="header-actions">
            {% if session.get('customer_logged_in') %}<a class="icon-link" href="{{ url_for('account_logout') }}">Logout</a>{% else %}<a class="icon-link" href="{{ url_for('account_login') }}">♙ Login</a>{% endif %}
            <a class="icon-link" href="{{ url_for('cart') }}" data-cart-indicator>🛒 <span data-cart-count>{{ cart_count }}</span></a>
        </div>
        {% endif %}
    </div>
</header>
{% if not admin_page and cart_count > 0 %}
<a class="floating-cart" href="{{ url_for('cart') }}" role="button" aria-label="Open shopping cart" onclick="window.location.href=this.href;return false;">🛒 View Cart <strong>{{ cart_count }} item{% if cart_count != 1 %}s{% endif %}</strong> →</a>
{% endif %}

<main class="container">

{% with messages = get_flashed_messages(with_categories=true) %}
{% for category,message in messages %}
<div class="flash {{ 'error' if category == 'error' else '' }}">
    {{ message }}
</div>
{% endfor %}
{% endwith %}

{{ body|safe }}

</main>

{% if not admin_page %}
<footer class="footer">
    <div class="footer-inner">
        <div>
            <strong>{{ store_name }}</strong>
            <p>{{ store_settings.get("store_description", "") }}</p>
        </div>
        <div>
            <strong>Quick Links</strong>
            <p><a href="/">Home</a> · <a href="/store-info">Store Info</a> · <a href="/wishlist">Wishlist</a> · <a href="/orders">My Orders</a> · <a href="/profile">Profile</a></p>
        </div>
        <div>
            <strong>Customer Support</strong>
            <p>{{ store_settings.get("customer_support") or "For order assistance, use the My Orders section." }}<br>{{ store_settings.get("store_phone", "") }} · {{ store_settings.get("store_email", "") }}</p>
        </div>
    </div>
    <div class="footer-inner">
        <p>© {{ current_year }} {{ store_name }}. All rights reserved.</p>
    </div>
</footer>
{% endif %}

<div id="toast" class="toast"></div>

{% if admin_page %}
<dialog class="asq-help-dialog" id="adminHelpDialog" aria-labelledby="adminHelpTitle">
  <div class="asq-dialog-head"><h3 id="adminHelpTitle">Page Help</h3><button type="button" class="asq-dialog-close" id="adminHelpClose" aria-label="Close help">×</button></div>
  <div class="asq-help-body" id="adminHelpBody">Use the controls on this page to manage your store. Save changes before leaving.</div>
</dialog>
<script>
(function(){
 const dialog=document.getElementById('adminHelpDialog');
 const title=document.getElementById('adminHelpTitle');
 const body=document.getElementById('adminHelpBody');
 const close=document.getElementById('adminHelpClose');
 if(!dialog||!title||!body)return;
 const closeDialog=()=>{if(dialog.open)dialog.close();};
 close?.addEventListener('click',closeDialog);
 dialog.addEventListener('click',e=>{if(e.target===dialog)closeDialog();});
 document.querySelectorAll('.admin-main .section-head h2').forEach(heading=>{
   if(heading.querySelector('.admin-info-btn'))return;
   const button=document.createElement('button');
   button.type='button';button.className='admin-info-btn';button.textContent='i';
   button.setAttribute('aria-label','Information about '+heading.textContent.trim());
   button.title='What can I do on this page?';
   button.addEventListener('click',()=>{
     title.textContent=heading.childNodes[0]?.textContent?.trim()||heading.textContent.trim()||'Page Help';
     const section=heading.closest('.section-head');
     const description=section?.querySelector('p')?.textContent?.trim()||'Use the options on this page to manage the related store information.';
     body.textContent=description+' You can use the search and filter controls where available. Review your changes before saving. If you are unsure about an action, avoid deleting records until you have exported a backup.';
     if(!dialog.open)dialog.showModal();
   });
   heading.appendChild(button);
 });
})();
</script>
{% endif %}

<script>
function toggleMenu() {
    document.getElementById("mainNav")?.classList.toggle("open");
}

function showToast(message) {
    const el = document.getElementById("toast");
    if (!el) return;
    el.textContent = message;
    el.classList.add("show");
    setTimeout(() => el.classList.remove("show"), 2500);
}

function filterProducts() {
    const search = (document.getElementById("productSearch")?.value || "").trim().toLowerCase();
    const category = (document.getElementById("categoryFilter")?.value || "").toLowerCase();
    document.querySelectorAll('.category-chip').forEach(b=>b.classList.toggle('is-active',(!category&&b.textContent.includes('All'))||b.textContent.trim().toLowerCase()===category));
    const inStockOnly = !!document.getElementById("inStockOnly")?.checked;
    const minPrice = Number(document.getElementById("productMinPrice")?.value || 0);
    const maxRaw = document.getElementById("productMaxPrice")?.value;
    const maxPrice = maxRaw === undefined || maxRaw === "" ? Infinity : Number(maxRaw);
    let visible = 0;
    document.querySelectorAll(".product-card").forEach(card => {
        const haystack = [card.dataset.name, card.dataset.category, card.dataset.description, card.dataset.brand].join(" ").toLowerCase();
        const cat = (card.dataset.category || "").toLowerCase();
        const show = haystack.includes(search) && (!category || cat === category)
            && (!inStockOnly || Number(card.dataset.stock || 0) > 0)
            && Number(card.dataset.price || 0) >= minPrice && Number(card.dataset.price || 0) <= maxPrice;
        card.style.display = show ? "" : "none";
        if (show) visible++;
    });
    const count = document.getElementById("productResultCount");
    if (count) count.textContent = visible + " product(s) found";
}
function quickPickCategory(value){
 const select=document.getElementById('categoryFilter');if(!select)return;
 select.value=value;document.querySelectorAll('.category-chip').forEach(b=>b.classList.toggle('is-active',(value===''&&b.textContent.includes('All'))||b.textContent.trim().toLowerCase()===String(value).toLowerCase()));
 filterProducts();document.getElementById('products')?.scrollIntoView({behavior:'smooth',block:'start'});
}
function resetProductFilters(){
 const search=document.getElementById("productSearch"),category=document.getElementById("categoryFilter"),sort=document.getElementById("productSort"),stock=document.getElementById("inStockOnly"),min=document.getElementById("productMinPrice"),max=document.getElementById("productMaxPrice");
 if(search)search.value="";if(category)category.value="";if(sort)sort.value="featured";if(stock)stock.checked=false;if(min)min.value="";if(max)max.value="";
 sortProducts();filterProducts();
}

// Show the branded intro only once when the storefront is first opened in this tab.
(function(){
 const splash=document.getElementById('storeSplash');if(!splash)return;
 try {
  if (sessionStorage.getItem('asqStoreIntroSeen') === '1') {
   splash.remove();
   return;
  }
  sessionStorage.setItem('asqStoreIntroSeen','1');
 } catch (e) {
  // If browser storage is unavailable, show the intro once for this page only.
 }
 window.setTimeout(()=>{
  splash.classList.add('is-hidden');
  window.setTimeout(()=>splash.remove(),500);
 },900);
})();

document.addEventListener('DOMContentLoaded',()=>{if(document.getElementById('productResultCount'))filterProducts();});
function sortProducts(){
 const grid=document.querySelector('.product-grid'),select=document.getElementById('productSort');
 if(!grid||!select)return;
 const cards=[...grid.querySelectorAll('.product-card')];
 const mode=select.value;
 cards.sort((a,b)=>mode==='price-low'?Number(a.dataset.price)-Number(b.dataset.price):mode==='price-high'?Number(b.dataset.price)-Number(a.dataset.price):mode==='name'?(a.dataset.name||'').localeCompare(b.dataset.name||''):Number(a.dataset.position)-Number(b.dataset.position));
 cards.forEach(card=>grid.appendChild(card));
}

document.querySelectorAll("[data-confirm]").forEach(form => {
    form.addEventListener("submit", event => {
        if (!confirm(form.dataset.confirm)) event.preventDefault();
    });
});

// Admin period filters update the content in place; no full-page navigation or scroll jump.
async function refreshAdminPeriod(url, sourceForm=null) {
    const main=document.querySelector('.admin-main');
    if(!main){ window.location.href=url; return; }
    const scrollY=window.scrollY;
    const keep={};
    if(sourceForm){
      sourceForm.querySelectorAll('input[id],select[id]').forEach(el=>{
        if(el.name==='year'||el.name==='month')return;
        keep[el.id]=el.type==='checkbox'?el.checked:el.value;
      });
    }
    try{
      const response=await fetch(url,{credentials:'same-origin',headers:{'X-Requested-With':'XMLHttpRequest'}});
      if(!response.ok)throw new Error('Unable to refresh this view');
      const html=await response.text();
      const parsed=new DOMParser().parseFromString(html,'text/html');
      const next=parsed.querySelector('.admin-main');
      if(!next)throw new Error('Admin view not available');
      main.innerHTML=next.innerHTML;
      Object.entries(keep).forEach(([id,value])=>{
        const el=main.querySelector('#'+CSS.escape(id));if(!el)return;
        if(el.type==='checkbox')el.checked=value;else el.value=value;
      });
      // Re-run page-local scripts after replacing the fragment.
      main.querySelectorAll('script').forEach(old=>{
        const fresh=document.createElement('script');
        for(const attr of old.attributes)fresh.setAttribute(attr.name,attr.value);
        fresh.textContent=old.textContent;old.replaceWith(fresh);
      });
      // Recreate the small information controls for refreshed headings.
      main.querySelectorAll('.section-head h2').forEach(heading=>{
        if(heading.querySelector('.admin-info-btn'))return;
        const b=document.createElement('button');b.type='button';b.className='admin-info-btn';b.textContent='i';b.title='Page information';
        b.addEventListener('click',()=>{const d=document.getElementById('adminHelpDialog');const t=document.getElementById('adminHelpTitle');const body=document.getElementById('adminHelpBody');if(!d||!t||!body)return;t.textContent=heading.childNodes[0]?.textContent?.trim()||'Page Help';body.textContent=heading.closest('.section-head')?.querySelector('p')?.textContent?.trim()||'Use the controls on this page to manage your store.';if(!d.open)d.showModal();});
        heading.appendChild(b);
      });
      window.scrollTo({top:scrollY,behavior:'auto'});
      if(typeof showToast==='function')showToast('Filters updated');
    }catch(err){console.error(err);window.location.href=url;}
}
document.addEventListener('change',event=>{
  const form=event.target.closest('form[data-auto-period-filter]');
  if(form && event.target.matches('[data-auto-period-change]')){
    event.preventDefault();const url=new URL(form.action,window.location.origin);
    new FormData(form).forEach((v,k)=>url.searchParams.set(k,v));
    refreshAdminPeriod(url.toString(),form);
  }
});
document.addEventListener('submit',event=>{
  const form=event.target.closest('form[data-auto-period-filter]');
  if(!form)return;event.preventDefault();const url=new URL(form.action,window.location.origin);
  new FormData(form).forEach((v,k)=>url.searchParams.set(k,v));refreshAdminPeriod(url.toString(),form);
});
document.addEventListener('click',event=>{
  const reset=event.target.closest('a[data-period-reset]');if(!reset)return;
  event.preventDefault();refreshAdminPeriod(reset.href,null);
});

// Customer cart and wishlist actions use lightweight JSON requests so the current
// page and its scroll position stay exactly where the customer left them.
(function(){
 const money=value=>'₹'+Number(value||0).toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2});
 function updateCartBadge(count){
   const indicator=document.querySelector('[data-cart-indicator]');
   if(indicator){let label=indicator.querySelector('[data-cart-count]');if(label)label.textContent=String(count);else indicator.textContent='🛒 '+count;}
   let floating=document.querySelector('.floating-cart');
   if(count>0&&!floating){floating=document.createElement('a');floating.className='floating-cart';floating.href='/cart';floating.setAttribute('aria-label','Open shopping cart');document.body.appendChild(floating);}
   if(floating){if(count>0){floating.innerHTML='🛒 View Cart <strong>'+count+' item'+(count===1?'':'s')+'</strong> →';floating.style.display='flex';}else floating.remove();}
 }
 function updateCartPage(data){
   const layout=document.querySelector('.cart-layout');if(!layout)return;
   if(!Array.isArray(data.cart_items))return;
   const byId=new Map(data.cart_items.map(item=>[String(item.product_id),item]));
   layout.querySelectorAll('[data-cart-product]').forEach(row=>{
     const id=String(row.dataset.cartProduct||'');const item=byId.get(id);
     if(!item){row.remove();return;}
     const q=row.querySelector('.cart-quantity'),sub=row.querySelector('.cart-line-subtotal');
     if(q)q.textContent=String(item.quantity);if(sub)sub.textContent=money(item.subtotal);
   });
   const sub=layout.querySelector('.cart-summary-subtotal'),total=layout.querySelector('.cart-summary-total');
   if(sub)sub.textContent=money(data.cart_total);if(total)total.textContent=money(data.cart_total);
   if(!data.cart_items||!data.cart_items.length){
     layout.innerHTML="<div class='card empty' style='grid-column:1/-1'><div class='empty-icon'>🛒</div><h2>Your cart is waiting</h2><p>You haven't added any products yet.</p><a class='btn' href='/'>Start Shopping</a></div>";
   }
 }
 document.addEventListener('submit',async event=>{
   const form=event.target.closest('form[data-ajax-action]');if(!form)return;
   if(form.dataset.ajaxBusy==='1'){event.preventDefault();return;}
   event.preventDefault();form.dataset.ajaxBusy='1';
   const button=form.querySelector('button[type="submit"],button:not([type])');
   const oldText=button?button.textContent:'';let actionSucceeded=false;if(form.dataset.ajaxAction==='admin-order-update'){const state=form.querySelector('.order-save-state');if(state)state.textContent='';}if(button){button.disabled=true;button.setAttribute('aria-busy','true');if(form.dataset.ajaxAction==='admin-order-update')button.textContent='Saving…';}
   try{
     const response=await fetch(form.action,{method:'POST',body:new URLSearchParams(new FormData(form)),credentials:'same-origin',headers:{'X-Requested-With':'XMLHttpRequest','Accept':'application/json'}});
     const result=await response.json();if(!response.ok||!result.success)throw new Error(result.error||result.message||'Action could not be completed.');
     if(Object.prototype.hasOwnProperty.call(result,'cart_count'))updateCartBadge(result.cart_count||0);updateCartPage(result);
     if(form.dataset.ajaxAction==='admin-customer-toggle'){const cell=form.closest('td');const badge=cell?.querySelector('.badge');const button=form.querySelector('button');if(badge)badge.textContent=result.verified?(result.enabled?'Active':'Disabled'):'Pending verification';if(button)button.textContent=result.enabled?'Disable':'Enable';}
     if(form.dataset.ajaxAction==='admin-order-update'){
       const row=form.closest('.admin-order-row');
       if(row){row.dataset.status=String(result.status||'').toLowerCase();row.dataset.payment=String(result.payment_status||'').toLowerCase();
         const cells=row.querySelectorAll('td');
         if(cells[4]){const note=cells[4].querySelector('.muted-note');if(note)note.textContent=result.delivery_person_name?(result.delivery_person_name+(result.delivery_person_phone?' · '+result.delivery_person_phone:'')):(result.delivery_assignment_status||'Awaiting dispatch');}
         if(cells[7]){const payment=cells[7].querySelector('.order-payment-label');if(payment)payment.textContent=result.payment_status||'Pending';}
         const status=form.querySelector('select[name="status"]');if(status)status.value=result.status||status.value;
         const partner=form.querySelector('select[name="delivery_person_id"]');if(partner&&result.delivery_person_id)partner.value=String(result.delivery_person_id);
         const state=form.querySelector('.order-save-state');if(state)state.textContent='Saved ✓';
       }
     }
     if(form.dataset.ajaxAction==='wishlist'){
       const active=!!result.wishlist_active;const b=form.querySelector('button');
       if(b){b.classList.toggle('is-active',active);b.textContent=b.classList.contains('wishlist-btn')?(active?'♥':'♡'):(active?'♥ Wishlist':'♡ Wishlist');b.title=active?'Remove from wishlist':'Save to wishlist';}
       const card=form.closest('[data-wishlist-product]');if(!active&&card){card.remove();const grid=document.querySelector('.product-grid');if(grid&&!grid.querySelector('[data-wishlist-product]'))grid.outerHTML='<div class="card empty"><div class="empty-icon">♡</div><h2>No saved products yet</h2><p>Tap the heart on any product to keep it here.</p><a class="btn" href="/#products">Explore Products</a></div>';}
     }
     actionSucceeded=true;
     if(typeof showToast==='function'&&result.message)showToast(result.message);
   }catch(error){if(typeof showToast==='function')showToast(error.message||'Please try again.');else window.alert(error.message||'Please try again.');}
   finally{form.dataset.ajaxBusy='0';if(button){button.disabled=false;button.removeAttribute('aria-busy');if(actionSucceeded&&form.dataset.ajaxAction==='admin-order-update')button.textContent='Saved ✓';else if(!actionSucceeded&&oldText)button.textContent=oldText;}}
 });
})();
</script>
</body>
</html>
"""


@lru_cache(maxsize=64)
def _compiled_template(template_source):
    """Compile static in-file templates once per worker instead of on every request."""
    return app.jinja_env.from_string(template_source)


def _render_cached_template(template_source, **context):
    # Match Flask's render_template_string context-processor behavior while
    # reusing the compiled template object for faster repeat page renders.
    render_context = dict(context)
    app.update_template_context(render_context)
    template = _compiled_template(template_source)
    before_render_template.send(app, template=template, context=render_context)
    rendered = template.render(render_context)
    template_rendered.send(app, template=template, context=render_context)
    return rendered


def page(title, content, admin=False, **context):
    body = _render_cached_template(content, **context)
    cached_settings = _cached_store_settings()
    page_settings = dict(cached_settings)
    supplied_settings = context.get("settings")
    if isinstance(supplied_settings, dict):
        page_settings.update(supplied_settings)

    return _render_cached_template(
        BASE_HTML,
        title=title,
        body=Markup(body),
        admin_page=admin,
        store_name=page_settings.get("store_name") or "Store",
        brand_name=page_settings.get("brand_name") or page_settings.get("store_name") or "Store",
        brand_tagline=page_settings.get("brand_tagline", ""),
        store_settings=page_settings,
        cart_count=sum(
            int(v) for v in session.get("cart", {}).values()
        )
    )


# ==========================================================
# CENTRAL TRASH / RECYCLE BIN
# ==========================================================

def _trash_record(data, collection, record, id_field="id", label=""):
    """Move a record snapshot to the shared Trash collection; never discard it."""
    if not isinstance(record, dict):
        raise ValueError("This record cannot be moved to Trash.")
    trash = data.setdefault("trash", [])
    entry = {
        "trash_id": uuid.uuid4().hex,
        "collection": str(collection),
        "original_id": str(record.get(id_field, "")),
        "id_field": id_field,
        "label": str(label or record.get("name") or record.get("username") or record.get("id") or collection)[:160],
        "deleted_at": india_now().isoformat(timespec="seconds"),
        "deleted_by": str(session.get("admin_username", "Admin"))[:40],
        "record": copy.deepcopy(record),
    }
    trash.append(entry)
    data["trash"] = trash
    return entry


def _trash_collection_allowed(name):
    return name in {"products", "orders", "customers", "staff_accounts", "categories", "staff_activity_logs"} or name in {
        "settings.invoice_fields", "settings.account_recovery_requests", "settings.customer_announcements"
    }


TRASH_CONTENT = r"""
<div class="section-head"><div><h2>Trash / Recycle Bin</h2><p>Deleted records are kept here until restored or permanently removed.</p></div><span class="badge">{{ items|length }} items</span></div>
<div class="card"><div class="table-wrap"><table><thead><tr><th>Item</th><th>Module</th><th>Deleted At</th><th>Deleted By</th><th>Actions</th></tr></thead><tbody>
{% for item in items %}<tr><td><strong>{{ item.get('label','Deleted item') }}</strong><br><small class="muted-note">{{ item.get('original_id','') }}</small></td><td>{{ item.get('collection','')|replace('_',' ')|title }}</td><td>{{ item.get('deleted_at','') }}</td><td>{{ item.get('deleted_by','Admin') }}</td><td><div class="admin-actions"><form method="post" action="{{ url_for('admin_trash_restore', trash_id=item.get('trash_id')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small">↶ Restore</button></form><form method="post" action="{{ url_for('admin_trash_permanent_delete', trash_id=item.get('trash_id')) }}" data-confirm="Permanently remove this item from the application Trash? This cannot be undone."><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete Permanently</button></form></div></td></tr>
{% else %}<tr><td colspan="5">Trash is empty.</td></tr>{% endfor %}
</tbody></table></div><p class="muted-note">Supported now: Products, Orders, Customers, Staff Accounts, Categories, Activity Logs, Invoice Fields, Recovery Requests and Announcements. Linked Google Drive media is retained to keep Restore safe; removing an item here does not permanently erase its separate Drive file. Add future modules through the shared _trash_record helper.</p></div>
"""

@app.route("/admin/trash")
@admin_required
def admin_trash():
    if session.get("admin_role") == "staff":
        return "Forbidden", 403
    try:
        data = load_data()
        items = sorted(data.get("trash", []), key=lambda x: str(x.get("deleted_at", "")), reverse=True)
        return admin_page("Trash / Recycle Bin", TRASH_CONTENT, items=items)
    except StoreError as exc:
        flash("Could not load Trash: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))

@app.route("/admin/trash/restore/<trash_id>", methods=["POST"])
@admin_required
def admin_trash_restore(trash_id):
    if session.get("admin_role") == "staff":
        return "Forbidden", 403
    try:
        data = load_data()
        items = data.setdefault("trash", [])
        item = next((x for x in items if str(x.get("trash_id")) == str(trash_id)), None)
        if not item or not _trash_collection_allowed(str(item.get("collection", ""))):
            raise ValueError("Trash item not found or unsupported.")
        collection = item["collection"]
        record = copy.deepcopy(item.get("record", {}))
        id_field = str(item.get("id_field", "id"))
        if collection.startswith("settings."):
            records = data.setdefault("settings", {}).setdefault(collection.split(".", 1)[1], [])
        else:
            records = data.setdefault(collection, [])
        record_id = str(record.get(id_field, "")) if isinstance(record, dict) else str(record)
        if collection == "categories":
            if any(str(x).casefold() == record_id.casefold() for x in records):
                raise ValueError("A category with this name already exists. Nothing was restored.")
            records.append(record_id)
            saved_product_ids = set(str(x) for x in record.get("product_ids", [])) if isinstance(record, dict) else set()
            for product in data.get("products", []):
                if str(product.get("id", "")) in saved_product_ids and str(product.get("category", "General")).casefold() == "general":
                    product["category"] = record_id
        else:
            if any(str(x.get(id_field, "")) == record_id for x in records if isinstance(x, dict)):
                raise ValueError("A record with this ID already exists. Nothing was restored.")
            if collection == "staff_accounts":
                record["auth_version"] = secrets.token_hex(12)
            records.append(record)
        data["trash"] = [x for x in items if str(x.get("trash_id")) != str(trash_id)]
        save_data(data)
        flash("Item restored successfully.")
    except (StoreError, ValueError) as exc:
        flash("Could not restore item: " + str(exc), "error")
    return redirect(url_for("admin_trash"))

@app.route("/admin/trash/permanent-delete/<trash_id>", methods=["POST"])
@admin_required
def admin_trash_permanent_delete(trash_id):
    if session.get("admin_role") == "staff":
        return "Forbidden", 403
    try:
        data = load_data()
        items = data.setdefault("trash", [])
        before = len(items)
        data["trash"] = [x for x in items if str(x.get("trash_id")) != str(trash_id)]
        if len(data["trash"]) == before:
            raise ValueError("Trash item not found.")
        save_data(data)
        flash("Item permanently removed from the application Trash.")
    except (StoreError, ValueError) as exc:
        flash("Could not permanently delete item: " + str(exc), "error")
    return redirect(url_for("admin_trash"))


# ==========================================================
# PRODUCT HELPERS
# ==========================================================

def find_product(data, product_id):
    return next(
        (
            p for p in data.get("products", [])
            if str(p.get("id")) == str(product_id)
        ),
        None
    )


def clean_product_form(form, existing=None):
    existing = existing or {}
    name = form.get("name", "").strip()
    if not name:
        raise ValueError("Product name is required.")
    try:
        price = float(form.get("price", 0))
        stock = int(form.get("stock", 0))
    except (TypeError, ValueError):
        raise ValueError("Enter a valid price and stock quantity.")
    if price <= 0 or stock < 0:
        raise ValueError("Price must be greater than zero and stock cannot be negative.")

    try:
        mrp_raw = str(form.get("mrp", existing.get("mrp", "")) or "").strip()
        mrp = float(mrp_raw) if mrp_raw else price
    except (TypeError, ValueError):
        raise ValueError("Enter a valid regular/MRP price.")
    if mrp < price:
        raise ValueError("Regular/MRP price must be equal to or higher than the selling price.")
    try:
        tax_rate = float(form.get("tax_rate", existing.get("tax_rate", 0)) or 0)
        min_order_qty = int(form.get("min_order_qty", existing.get("min_order_qty", 1)) or 1)
        max_order_qty = int(form.get("max_order_qty", existing.get("max_order_qty", 0)) or 0)
    except (TypeError, ValueError):
        raise ValueError("Enter valid tax and order quantity limits.")
    if not 0 <= tax_rate <= 100 or min_order_qty < 1 or max_order_qty < 0 or (max_order_qty and max_order_qty < min_order_qty):
        raise ValueError("Tax must be 0–100%; minimum quantity must be at least 1 and maximum must be blank/0 or at least the minimum.")

    image = form.get("image", "").strip() or existing.get("image", "")
    uploaded_image = form.get("image_data", "").strip()
    if uploaded_image:
        if not uploaded_image.startswith("data:image/") or len(uploaded_image) > 850000:
            raise ValueError("Image is invalid or too large. Choose a smaller image.")
        image = uploaded_image
    elif image and not (image.startswith("https://") or image.startswith("http://") or image.startswith("data:image/")):
        raise ValueError("Image must be a valid http(s) link or uploaded image.")

    return {
        "id": existing.get("id") or secrets.token_hex(6),
        "name": name,
        "description": form.get("description", "").strip(),
        "category": form.get("category", "General").strip() or "General",
        "price": round(price, 2),
        "mrp": round(mrp, 2),
        "stock": stock,
        "image": image,
        "warranty": form.get("warranty", "").strip(),
        "free_delivery": form.get("free_delivery", existing.get("free_delivery", "no")) == "yes",
        "delivery_note": form.get("delivery_note", "").strip(),
        "return_policy": form.get("return_policy", "").strip(),
        "highlights": form.get("highlights", "").strip(),
        "unit": form.get("unit", "Piece").strip() or "Piece",
        "sku": form.get("sku", "").strip() or existing.get("sku", ""),
        "barcode": form.get("barcode", "").strip() or existing.get("barcode", ""),
        "brand": form.get("brand", "").strip() or existing.get("brand", ""),
        "manufacturer": form.get("manufacturer", "").strip() or existing.get("manufacturer", ""),
        "country_of_origin": form.get("country_of_origin", "").strip() or existing.get("country_of_origin", ""),
        "net_quantity": form.get("net_quantity", "").strip() or existing.get("net_quantity", ""),
        "flavour_variant": form.get("flavour_variant", "").strip() or existing.get("flavour_variant", ""),
        "material": form.get("material", "").strip() or existing.get("material", ""),
        "tags": form.get("tags", "").strip() or existing.get("tags", ""),
        "manufacture_date": form.get("manufacture_date", "").strip() or existing.get("manufacture_date", ""),
        "expiry_date": form.get("expiry_date", "").strip() or existing.get("expiry_date", ""),
        "tax_rate": round(tax_rate, 2),
        "min_order_qty": min_order_qty,
        "max_order_qty": max_order_qty,
        "weight": form.get("weight", "").strip() or existing.get("weight", ""),
        "dimensions": form.get("dimensions", "").strip() or existing.get("dimensions", ""),
        "active": form.get("active", "yes") == "yes"
    }


def normalise_phone(phone):
    """Normalise phone digits for consistent account and order matching."""
    digits = re.sub(r"\D", "", str(phone or ""))
    # Treat common +91 / 91-prefixed Indian numbers as the same 10-digit phone.
    if len(digits) == 12 and digits.startswith("91"):
        digits = digits[2:]
    return digits


def hash_customer_password(password, salt=None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt.encode("utf-8"), 260000)
    return salt, digest.hex()


def verify_customer_password(password, customer):
    salt = str(customer.get("password_salt", ""))
    expected = str(customer.get("password_hash", ""))
    if not salt or not expected:
        return False
    _, actual = hash_customer_password(password, salt)
    return hmac.compare_digest(actual, expected)


def india_now():
    return datetime.now(ZoneInfo("Asia/Kolkata"))


def get_customer(data, customer_id=None, phone=None):
    for customer in data.get("customers", []):
        if customer_id and str(customer.get("customer_id", "")) == str(customer_id):
            return customer
    if phone:
        phone_key = normalise_phone(phone)
        for customer in data.get("customers", []):
            if normalise_phone(customer.get("phone", "")) == phone_key:
                return customer
    return {}


def choose_delivery_person(data, exclude_id=None):
    """Least-loaded active courier, counting only orders currently out for delivery."""
    people = [p for p in data.get("delivery_persons", [])
              if p.get("active", True) and str(p.get("id", "")) != str(exclude_id or "")]
    if not people:
        return None
    loads = {str(p.get("id")): 0 for p in people}
    for order in data.get("orders", []):
        pid = str(order.get("delivery_person_id", ""))
        if pid in loads and order.get("status") == "Out for Delivery":
            loads[pid] += 1
    return min(people, key=lambda p: (loads.get(str(p.get("id")), 0), str(p.get("name", "")).casefold()))


def assign_delivery_person(data, order):
    current_id = str(order.get("delivery_person_id", ""))
    current = next((p for p in data.get("delivery_persons", [])
                    if str(p.get("id", "")) == current_id and p.get("active", True)), None)
    person = current or choose_delivery_person(data)
    if not person:
        return False
    order.update({
        "delivery_person_id": str(person.get("id", "")),
        "delivery_person_name": str(person.get("name", "")),
        "delivery_person_phone": str(person.get("phone", "")),
        "delivery_assignment_status": "Auto-assigned",
        "delivery_assigned_at": india_now().isoformat(timespec="seconds")
    })
    return True


def available_delivery_slots(data, delivery_date, slot, capacity=None):
    capacity = int(capacity or data.get("settings", {}).get("delivery_slot_capacity", 5) or 5)
    used = sum(1 for order in data.get("orders", [])
               if order.get("delivery_date") == delivery_date
               and order.get("delivery_slot") == slot
               and order.get("status") not in ("Cancelled", "Returned", "Refunded"))
    return used < capacity


def save_customer_profile(data, profile):
    customers = data.setdefault("customers", [])
    customer_id = session.get("customer_id") or uuid.uuid4().hex
    session["customer_id"] = customer_id
    existing = get_customer(data, customer_id=customer_id, phone=profile.get("phone"))
    profile.update({
        "customer_id": customer_id,
        "updated_at": datetime.now().isoformat(timespec="seconds")
    })
    if existing:
        existing.update(profile)
    else:
        profile["created_at"] = datetime.now().isoformat(timespec="seconds")
        customers.append(profile)
    save_data(data)
    session["profile"] = profile
    return profile


def valid_coordinates(lat, lng):
    try:
        lat, lng = float(lat), float(lng)
        return -90 <= lat <= 90 and -180 <= lng <= 180
    except (TypeError, ValueError):
        return False


# ==========================================================
# HOME / STOREFRONT
# ==========================================================

HOME_CONTENT = r"""
<style>
.product-detail-link{color:inherit;text-decoration:none;display:block}
.product-card .product-image{cursor:pointer}
.product-card .product-name a:hover{color:var(--primary)}
.offer-price-line{display:flex;align-items:center;gap:7px;margin-top:3px;font-size:12px;color:var(--muted)}
.offer-percent{display:inline-flex;align-items:center;border-radius:5px;padding:3px 6px;background:#fff0f0;color:#c62828;font-weight:850}
.product-detail-layout{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:24px;align-items:start}
.product-detail-photo{width:100%;aspect-ratio:1/1;object-fit:contain;background:#f7faf8;border:1px solid var(--border);border-radius:18px}
.product-detail-panel{display:grid;gap:12px}
.product-detail-price{font-size:30px;font-weight:900;color:var(--primary)}
.product-detail-benefits{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}
.product-benefit{padding:12px;border:1px solid var(--border);border-radius:12px;background:#fff}
.similar-product-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(155px,1fr));gap:14px}
@media(max-width:700px){.product-detail-layout{grid-template-columns:1fr}.product-detail-price{font-size:25px}.product-detail-benefits{grid-template-columns:1fr 1fr}}
</style>
<section class="hero">
    {% if store_settings.get('store_banner_image') %}<img class="hero-banner-media" src="{{ store_settings.get('store_banner_image')|image_src('1200') }}" alt="{{ brand_name }} store banner" loading="eager" decoding="async">{% endif %}
    <div class="hero-content">
        <span class="hero-tag">{{ brand_tagline or "WELCOME TO OUR STORE" }}</span>
        <h1>{{ brand_name }}<br>Better shopping.</h1>
        <p>{{ store_settings.get("store_description") or "Explore our products with clear pricing, easy ordering and convenient order updates." }}</p>
        <a href="#products" class="btn btn-white">Explore Products →</a>
    </div>
    <div class="hero-emoji">🛒</div>
</section>

{% if customer_announcements %}
<div class="store-announcement-stack" aria-label="Store announcements">
 {% for a in customer_announcements %}
 <div class="store-announcement"><span class="announcement-icon">📣</span><div><strong>{{ a.get('title','Store update') }}</strong><p>{{ a.get('message','') }}</p></div><span class="announcement-tag">{{ 'Offer' if a.get('is_offer') else 'Update' }}</span></div>
 {% endfor %}
</div>
{% endif %}
{% set modules = store_settings.get('business_modules', {}) %}
{% if modules.get('services') or modules.get('printing') %}
<section id="services" style="margin:28px 0"><div class="section-head"><div><h2>Services & Printing</h2><p>Explore services offered by our store.</p></div><span class="badge">{{ services|length }} Services</span></div>
<div class="product-grid">{% for service in services %}<article class="card"><div class="product-category">{{ 'Printing' if service.get('kind') == 'printing' else 'Service' }}</div><h3>{{ service.get('name','Service') }}</h3><p>{{ service.get('description','') }}</p><strong>{{ service.get('price_label') or ('₹' ~ service.get('price',0)) }}</strong><p><a class="btn btn-small" href="{{ url_for('service_request', service_id=service.get('id')) }}">Enquire / Book</a></p></article>{% else %}<p class="muted-note">Services will be listed here soon.</p>{% endfor %}</div></section>
{% endif %}
{% if modules.get('reels') and reels %}
<section id="reels" style="margin:28px 0"><div class="section-head"><div><h2>Latest Reels</h2><p>Videos and updates from our store.</p></div></div><div class="product-grid">{% for reel in reels %}<article class="card"><h3>{{ reel.get('name','Store video') }}</h3><p>{{ reel.get('description','') }}</p>{% if reel.get('video_url') %}<a class="btn btn-small" href="{{ reel.get('video_url') }}" target="_blank" rel="noopener">Watch Video ↗</a>{% endif %}</article>{% endfor %}</div></section>
{% endif %}
{% if modules.get('custom_forms') %}<section style="margin:28px 0"><div class="section-head"><div><h2>Online Forms</h2><p>Send an enquiry or request to our team.</p></div></div><a class="btn" href="{{ url_for('public_forms') }}">Open Forms</a></section>{% endif %}
<div class="section-head" id="products">
    <div>
        <h2>Shop our products</h2>
        <p>Find what you need for your everyday shopping.</p>
    </div>
    <span class="badge">{{ products|length }} Products</span>
</div>

<div class="category-quick-picks" aria-label="Quick category filters">
 <button type="button" class="category-chip is-active" onclick="quickPickCategory('')">✨ All</button>
 {% for category in categories %}<button type="button" class="category-chip" onclick="quickPickCategory({{ category|tojson }})">{{ category }}</button>{% endfor %}
</div>
<div class="toolbar">
    <div class="search-box">
        <input id="productSearch" oninput="filterProducts()"
               placeholder="Search groceries, essentials and more...">
    </div>
    <select id="categoryFilter" class="category-select"
            onchange="filterProducts()">
        <option value="">All Categories</option>
        {% for category in categories %}
        <option value="{{ category|lower }}">{{ category }}</option>
        {% endfor %}
    </select>
    <input id="productMinPrice" type="number" min="0" step="0.01" class="category-select" placeholder="Min ₹" aria-label="Minimum price" oninput="filterProducts()" style="max-width:105px">
    <input id="productMaxPrice" type="number" min="0" step="0.01" class="category-select" placeholder="Max ₹" aria-label="Maximum price" oninput="filterProducts()" style="max-width:105px">
    <select id="productSort" class="sort-select" onchange="sortProducts()" aria-label="Sort products">
        <option value="featured">Featured</option><option value="price-low">Price: Low to High</option>
        <option value="price-high">Price: High to Low</option><option value="name">Name: A to Z</option>
    </select>
    <label class="filter-check" style="display:flex;align-items:center;gap:7px;padding:8px 12px;border:1px solid var(--border);border-radius:10px;background:#fff">
        <input type="checkbox" id="inStockOnly" onchange="filterProducts()" style="width:auto"> In stock only
    </label>
    <button type="button" class="btn btn-small btn-outline" onclick="resetProductFilters()">Reset</button>
</div>
<p id="productResultCount" class="muted-note" aria-live="polite"></p>

<div class="store-feature">
 <div class="card"><div style="font-size:25px">🛍️</div><strong>Easy shopping</strong><p>Browse products and add your everyday essentials to one simple cart.</p></div>
 <div class="card"><div style="font-size:25px">📦</div><strong>Order updates</strong><p>Track order progress and check delivery information from My Orders.</p></div>
 <div class="card"><div style="font-size:25px">💚</div><strong>Customer first</strong><p>Clear product prices, saved favourites and helpful store information.</p></div>
</div>

<div class="product-grid">
{% for p in products %}
<div class="product-card" data-detail-url="{{ url_for('product_detail', product_id=p.id) }}" tabindex="0" role="link" aria-label="View {{ p.name }} details"
     data-name="{{ p.name }}"
     data-category="{{ p.get('category','General') }}"
     data-description="{{ p.get('description','') }}"
     data-brand="{{ p.get('brand','') }}"
     data-price="{{ p.get('price',0)|float }}"
     data-stock="{{ p.get('stock',0)|int }}"
     data-position="{{ loop.index0 }}">
    <a class="product-detail-link" href="{{ url_for('product_detail', product_id=p.id) }}" aria-label="View details for {{ p.name }}">
    <div class="product-image">
        {% if p.get('image') %}
        <img src="{{ p.image|image_src('480') }}" alt="{{ p.name }}"
             data-drive-id="{{ p.image|drive_id }}" loading="lazy" decoding="async"
             onerror="if(this.dataset.driveId && !this.dataset.fallback){this.dataset.fallback='1';this.src='https://drive.google.com/uc?export=view&id='+this.dataset.driveId;}else if(this.dataset.driveId && this.dataset.fallback==='1'){this.dataset.fallback='2';this.src='https://lh3.googleusercontent.com/d/'+this.dataset.driveId+'=w480';}else{this.style.display='none';this.nextElementSibling.style.display='block';}">
        <span class="product-placeholder" style="display:none">🛍️</span>
        {% else %}
        <span class="product-placeholder">🛍️</span>
        {% endif %}
    </div>
    </a>
    <div class="product-info">
        <span class="product-category">{{ p.get('category','General') }}</span>
        <h3 class="product-name"><a class="product-detail-link" href="{{ url_for('product_detail', product_id=p.id) }}">{{ p.name }}</a></h3>
        <div class="product-description">{{ p.get('description','Everyday essential') }}</div>
        <div class="product-bottom">
            <div>
                <div class="product-price">{{ p.price|money }}</div>
                {% if p.get('mrp', p.get('price',0))|float > p.get('price',0)|float %}<div class="offer-price-line"><del>{{ p.get('mrp')|money }}</del> <span class="offer-percent">{{ (((p.get('mrp')|float - p.get('price',0)|float) / p.get('mrp')|float) * 100)|round|int }}% OFF</span></div>{% endif %}
                <div class="stock-label">
                    {% if p.get('stock',0)|int > 0 %}
                    {{ p.stock }} in stock
                    {% else %}
                    <span style="color:#c33">Out of stock</span>
                    {% endif %}
                </div>
            </div>
            <div style="display:flex;gap:6px;align-items:center">
            <form method="post" data-ajax-action="wishlist" action="{{ url_for('wishlist_toggle', product_id=p.id) }}">
                <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                <input type="hidden" name="return_to" value="/">
                <button class="wishlist-btn {{ 'is-active' if p.id|string in wishlist_ids else '' }}" title="{{ 'Remove from wishlist' if p.id|string in wishlist_ids else 'Save to wishlist' }}" aria-label="Toggle {{ p.name }} wishlist">{{ '♥' if p.id|string in wishlist_ids else '♡' }}</button>
            </form>
            {% if p.get('stock',0)|int > 0 %}
            <form method="post" data-ajax-action="cart" action="{{ url_for('add_to_cart', product_id=p.id) }}">
                <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                <button class="add-btn">＋ Add</button>
            </form>
            {% else %}
            <button class="add-btn" disabled>Unavailable</button>
            {% endif %}
            </div>
        </div>
    </div>
</div>
{% else %}
<div class="empty" style="grid-column:1/-1">
    <div class="empty-icon">🛍️</div>
    <h3>Products are coming soon</h3>
    <p>Our store is getting ready. Please check back soon.</p>
</div>
{% endfor %}
</div>
<script>
(function(){
 const grid=document.querySelector('.product-grid');if(!grid||grid.dataset.detailClickBound)return;grid.dataset.detailClickBound='1';
 grid.addEventListener('click',function(event){const card=event.target.closest('.product-card[data-detail-url]');if(!card||event.target.closest('a,button,form,input,select,textarea'))return;window.location.href=card.dataset.detailUrl;});
 grid.addEventListener('keydown',function(event){if((event.key==='Enter'||event.key===' ')&&event.target.matches('.product-card[data-detail-url]')){event.preventDefault();window.location.href=event.target.dataset.detailUrl;}});
})();
</script>
"""


@app.route("/")
def home():
    session.permanent = True
    if "customer_id" not in session:
        session["customer_id"] = uuid.uuid4().hex
    try:
        data = load_data()
    except StoreError as exc:
        logger.exception("Home database load failed")
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    products = [p for p in data["products"] if p.get("active", True)]
    categories = sorted(set(data.get("categories", [])) | {
        p.get("category", "General")
        for p in products
        if p.get("category")
    })

    customer_phone = normalise_phone(session.get("profile", {}).get("phone", ""))
    announcements = data.get("settings", {}).get("customer_announcements", [])
    customer_announcements = [a for a in announcements
        if not a.get("phone") or (customer_phone and normalise_phone(a.get("phone", "")) == customer_phone)]
    customer_announcements = list(reversed(customer_announcements[-6:]))
    return page(
        "Home",
        HOME_CONTENT,
        products=products,
        categories=categories,
        wishlist_ids={str(x) for x in session.get("wishlist", [])},
        customer_announcements=customer_announcements,
        services=[x for x in data.get("services", []) if x.get("active", True)],
        reels=[x for x in data.get("reels", []) if x.get("active", True)],
        business_modules=data.get("settings", {}).get("business_modules", {})
    )


PRODUCT_DETAIL_CONTENT = r"""
<style>
.product-detail-layout{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:24px;align-items:start}
.product-detail-photo{width:100%;aspect-ratio:1/1;object-fit:contain;background:#f7faf8;border:1px solid var(--border);border-radius:18px}
.product-detail-panel{display:grid;gap:12px}.product-detail-price{font-size:30px;font-weight:900;color:var(--primary)}
.product-detail-benefits{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}
.product-benefit{padding:12px;border:1px solid var(--border);border-radius:12px;background:#fff}
.similar-product-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(155px,1fr));gap:14px}
.offer-price-line{display:flex;align-items:center;gap:7px;margin-top:3px;font-size:12px;color:var(--muted)}
.offer-percent{display:inline-flex;align-items:center;border-radius:5px;padding:3px 6px;background:#fff0f0;color:#c62828;font-weight:850}
@media(max-width:700px){.product-detail-layout{grid-template-columns:1fr}.product-detail-price{font-size:25px}}
</style>
<div class="section-head"><div><a href="{{ url_for('home') }}#products" class="muted-note">← Back to products</a><h2 style="margin-top:8px">{{ product.get('name','Product') }}</h2><p>{{ product.get('category','General') }}{% if product.get('brand') %} · {{ product.get('brand') }}{% endif %}</p></div><span class="badge">Product details</span></div>
<div class="product-detail-layout">
 <div>{% if product.get('image') %}<img class="product-detail-photo" src="{{ product.image|image_src('900') }}" alt="{{ product.get('name','Product') }}" loading="eager" decoding="async">{% else %}<div class="product-detail-photo" style="display:grid;place-items:center;font-size:70px">🛍️</div>{% endif %}</div>
 <div class="product-detail-panel">
  <div class="product-category">{{ product.get('category','General') }}</div>
  <h1 style="font-size:clamp(24px,4vw,34px);margin:0">{{ product.get('name','Product') }}</h1>
  {% if product.get('brand') %}<div class="muted-note">Brand: {{ product.get('brand') }}</div>{% endif %}
  <div><div class="product-detail-price">{{ product.get('price',0)|money }}</div>{% if product.get('mrp',product.get('price',0))|float > product.get('price',0)|float %}<div class="offer-price-line" style="font-size:14px"><del>{{ product.get('mrp')|money }}</del><span class="offer-percent">{{ (((product.get('mrp')|float-product.get('price',0)|float)/product.get('mrp')|float)*100)|round|int }}% OFF</span><span style="color:#c62828;font-weight:800">You save {{ (product.get('mrp')|float-product.get('price',0)|float)|money }}</span></div>{% endif %}</div>
  <div class="muted-note">{% if product.get('stock',0)|int > 0 %}<span style="color:#16834b;font-weight:800">● In stock</span> · {{ product.get('stock',0) }} {{ product.get('unit','Piece') }} available{% else %}<span style="color:#c33;font-weight:800">Out of stock</span>{% endif %}</div>
  {% if product.get('unit') %}<div class="muted-note">Pack size / Unit: {{ product.get('unit') }}</div>{% endif %}
  {% if product.get('sku') %}<div class="muted-note">Product code: {{ product.get('sku') }}</div>{% endif %}
  <div class="admin-actions" style="margin-top:4px">{% if product.get('stock',0)|int > 0 %}<form method="post" data-ajax-action="cart" action="{{ url_for('add_to_cart',product_id=product.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn">＋ Add to Cart</button></form>{% else %}<button class="btn" disabled>Currently unavailable</button>{% endif %}<form method="post" data-ajax-action="wishlist" action="{{ url_for('wishlist_toggle',product_id=product.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="return_to" value="{{ url_for('product_detail',product_id=product.id) }}"><button class="btn btn-outline">♡ Wishlist</button></form></div>
  <div class="product-detail-benefits">
   {% if product.get('free_delivery') %}<div class="product-benefit"><strong>🚚 Free Delivery</strong><div class="muted-note">{{ product.get('delivery_note') or 'Free delivery on this product' }}</div></div>{% elif product.get('delivery_note') %}<div class="product-benefit"><strong>🚚 Delivery</strong><div class="muted-note">{{ product.get('delivery_note') }}</div></div>{% endif %}
   {% if product.get('warranty') %}<div class="product-benefit"><strong>🛡️ Warranty</strong><div class="muted-note">{{ product.get('warranty') }}</div></div>{% endif %}
   {% if product.get('return_policy') %}<div class="product-benefit"><strong>↩️ Return / Replacement</strong><div class="muted-note">{{ product.get('return_policy') }}</div></div>{% endif %}
  </div>
  {% if product.get('description') %}<div class="card"><h3>About this product</h3><p style="white-space:pre-line;line-height:1.7">{{ product.get('description') }}</p></div>{% endif %}
  {% if product.get('highlights') %}<div class="card"><h3>Product highlights</h3><ul style="padding-left:20px;line-height:1.8">{% for item in product.get('highlights','').splitlines() if item.strip() %}<li>{{ item }}</li>{% endfor %}</ul></div>{% endif %}
 </div>
</div>
{% if similar_products %}<section style="margin-top:34px"><div class="section-head"><div><h2>Similar products</h2><p>More products you may like from our store.</p></div></div><div class="similar-product-grid">{% for p in similar_products %}<a class="card product-detail-link" href="{{ url_for('product_detail',product_id=p.id) }}" style="padding:12px">{% if p.get('image') %}<img src="{{ p.image|image_src('320') }}" alt="{{ p.get('name','Product') }}" loading="lazy" decoding="async" style="width:100%;aspect-ratio:1/1;object-fit:contain;border-radius:10px;background:#f7faf8">{% else %}<div style="width:100%;aspect-ratio:1/1;display:grid;place-items:center;background:#f7faf8;border-radius:10px;font-size:40px">🛍️</div>{% endif %}<strong style="display:block;margin-top:9px">{{ p.get('name','Product') }}</strong><b style="color:var(--primary)">{{ p.get('price',0)|money }}</b>{% if p.get('mrp',p.get('price',0))|float > p.get('price',0)|float %}<span class="offer-percent" style="width:max-content">{{ (((p.get('mrp')|float-p.get('price',0)|float)/p.get('mrp')|float)*100)|round|int }}% OFF</span>{% endif %}</a>{% endfor %}</div></section>{% endif %}
"""


@app.route("/product/<product_id>")
def product_detail(product_id):
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        return redirect(url_for("home"))
    product = find_product(data, product_id)
    if not product or not product.get("active", True):
        flash("This product is currently unavailable.", "error")
        return redirect(url_for("home"))
    category = str(product.get("category", "General")).casefold()
    similar_products = [p for p in data.get("products", [])
        if p.get("active", True) and str(p.get("id")) != str(product_id)
        and str(p.get("category", "General")).casefold() == category]
    # Never recommend unrelated categories (e.g. shampoo beside biscuits).
    similar_products = similar_products[:4]
    return page("Product Details", PRODUCT_DETAIL_CONTENT, product=product, similar_products=similar_products)


# ==========================================================
# CUSTOMER STORE INFORMATION AND WISHLIST
# ==========================================================

STORE_INFO_CONTENT = r"""
<div class="hero" style="min-height:245px">
 {% if settings.get('store_banner_image') %}<img class="hero-banner-media" src="{{ settings.get('store_banner_image')|image_src('1200') }}" alt="{{ settings.get('store_name','Store') }} banner" loading="lazy" decoding="async">{% endif %}
 <div class="hero-content">{% if settings.get('store_logo_image') %}<img src="{{ settings.get('store_logo_image')|image_src('240') }}" alt="Store logo" style="width:76px;height:76px;object-fit:contain;background:#fff;border-radius:14px;padding:6px;margin-bottom:12px">{% endif %}<span class="hero-tag">{{ settings.get('brand_tagline') or 'ABOUT OUR STORE' }}</span>
 <h1>{{ settings.get('store_name') or settings.get('brand_name') or 'Our Store' }}</h1>
 <p>{{ settings.get('store_description') or 'Welcome to our store. We are committed to convenient shopping and helpful service.' }}</p></div><div class="hero-emoji">🏪</div>
</div>
<div class="grid-2" style="margin-top:22px">
 <div class="card"><span class="badge">About Us</span><h2>Our store</h2>
 <p style="line-height:1.8;color:var(--muted)">{{ settings.get('store_description') or 'We aim to make shopping simple, dependable and convenient.' }}</p>
 {% if settings.get('store_phone') %}<p>☎ <a href="tel:{{ settings.store_phone }}">{{ settings.store_phone }}</a></p>{% endif %}
 {% if settings.get('store_email') %}<p>✉ <a href="mailto:{{ settings.store_email }}">{{ settings.store_email }}</a></p>{% endif %}
 {% if settings.get('store_hours') %}<p>🕒 {{ settings.store_hours }}</p>{% endif %}
 {% if settings.get('customer_support') %}<p><b>Customer support:</b> {{ settings.customer_support }}</p>{% endif %}
 </div>
 <div class="card"><span class="badge">Visit us</span><h2>Store location</h2>
 {% if settings.get('store_address') %}<p style="line-height:1.7">{{ settings.get('store_address') }}</p>{% else %}<p class="muted-note">Store address will appear here once configured.</p>{% endif %}
 {% if settings.get('store_latitude') and settings.get('store_longitude') %}
 <div class="map-frame" id="aboutStoreMap" data-lat="{{ settings.store_latitude }}" data-lng="{{ settings.store_longitude }}"></div>
 <a class="btn" style="margin-top:12px" target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ settings.store_latitude }},{{ settings.store_longitude }}">Open in Google Maps ↗</a>
 {% else %}<p class="muted-note">Map location is not available yet.</p>{% endif %}
 <p class="muted-note">Delivery coverage: up to {{ settings.get('delivery_radius_km',10) }} KM from the store, subject to order confirmation.</p>
 </div>
</div>
<div class="store-feature">
 <div class="card"><div style="font-size:25px">🔎</div><strong>Find products quickly</strong><p>Search products, filter by category and sort by price or name.</p></div>
 <div class="card"><div style="font-size:25px">♥</div><strong>Save favourites</strong><p>Your wishlist remains available between visits in this browser session.</p></div>
 <div class="card"><div style="font-size:25px">🧾</div><strong>Order invoice</strong><p>Open a printable invoice from your order tracking result.</p></div>
</div>
{% if settings.get('store_latitude') and settings.get('store_longitude') %}
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css"><script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<script>(function(){const el=document.getElementById('aboutStoreMap');if(!el||!window.L)return;const lat=Number(el.dataset.lat),lng=Number(el.dataset.lng);const map=L.map(el,{scrollWheelZoom:false}).setView([lat,lng],15);L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© OpenStreetMap'}).addTo(map);L.marker([lat,lng]).addTo(map).bindPopup({{ (settings.get('store_name') or 'Store')|tojson }}).openPopup();})();</script>
{% endif %}
"""

WISHLIST_CONTENT = r"""
<div class="section-head"><div><h2>Your Wishlist ♡</h2><p>Products you saved for your next shopping visit.</p></div><div class="admin-actions"><a class="btn btn-outline" href="{{ url_for('home') }}#products">Browse Products</a>{% if products %}<form method="post" action="{{ url_for('wishlist_add_all') }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn">Add 1 of Each Available</button></form>{% endif %}</div></div>
{% if products %}<div class="product-grid">
{% for p in products %}<div class="product-card" data-wishlist-product="{{ p.id }}"><div class="product-image">{% if p.get('image') %}<img src="{{ p.image|image_src('480') }}" alt="{{ p.name }}" loading="lazy" decoding="async">{% else %}<span class="product-placeholder">🛍️</span>{% endif %}</div>
<div class="product-info"><span class="product-category">{{ p.get('category','General') }}</span><h3 class="product-name">{{ p.name }}</h3><div class="product-price">{{ p.price|money }}</div><div class="product-bottom">
{% if p.get('stock',0)|int > 0 %}<form method="post" data-ajax-action="cart" action="{{ url_for('add_to_cart',product_id=p.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="add-btn">＋ Add to Cart</button></form>{% else %}<span class="badge badge-red">Out of stock</span>{% endif %}
<form method="post" data-ajax-action="wishlist" action="{{ url_for('wishlist_toggle',product_id=p.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="return_to" value="/wishlist"><button class="wishlist-btn is-active">Remove ♥</button></form>
</div></div></div>{% endfor %}</div>
{% else %}<div class="card empty"><div class="empty-icon">♡</div><h2>No saved products yet</h2><p>Tap the heart on any product to keep it here.</p><a class="btn" href="{{ url_for('home') }}#products">Explore Products</a></div>{% endif %}
"""

@app.route("/store-info")
def store_info():
    try:
        data = load_data()
    except StoreError as exc:
        logger.warning("Store info data load failed: %s", exc)
        data = dict(DEFAULT_DATA)
    return page("Store Information", STORE_INFO_CONTENT, settings=data.get("settings", {}))


def _is_customer_ajax_request():
    return request.headers.get("X-Requested-With", "").lower() == "xmlhttprequest"


def _cart_action_json(data, message="", success=True, product_id=None, wishlist_active=None, status=200):
    """Small response for in-place customer cart/wishlist actions."""
    try:
        rows, total = cart_details(data)
    except (TypeError, ValueError, KeyError):
        rows, total = [], 0
    cart = session.get("cart", {})
    payload = {
        "success": bool(success),
        "message": str(message or ""),
        "cart_count": sum(max(0, int(v or 0)) for v in cart.values()),
        "cart_total": total,
        "cart_items": [
            {"product_id": str(row["product"].get("id", "")),
             "quantity": int(row["quantity"]),
             "subtotal": round(float(row["subtotal"]), 2)}
            for row in rows
        ],
    }
    if product_id is not None:
        payload["product_id"] = str(product_id)
        payload["product_quantity"] = max(0, int(cart.get(str(product_id), 0) or 0))
    if wishlist_active is not None:
        payload["wishlist_active"] = bool(wishlist_active)
    return jsonify(payload), status


@app.route("/wishlist")
def wishlist():
    ids = {str(x) for x in session.get("wishlist", [])}
    try:
        data = load_data()
    except StoreError as exc:
        flash("Could not load wishlist products: " + str(exc), "error")
        data = dict(DEFAULT_DATA)
    products = [p for p in data.get("products", []) if str(p.get("id")) in ids and p.get("active", True)]
    return page("Wishlist", WISHLIST_CONTENT, products=products)


@app.route("/wishlist/toggle/<product_id>", methods=["POST"])
def wishlist_toggle(product_id):
    ids = [str(x) for x in session.get("wishlist", [])]
    if product_id in ids:
        ids.remove(product_id)
        message = "Product removed from your wishlist."
        active = False
    else:
        ids.append(product_id)
        message = "Product saved to your wishlist."
        active = True
    session["wishlist"] = ids[-100:]
    if _is_customer_ajax_request():
        cart = session.get("cart", {})
        return jsonify({
            "success": True,
            "message": message,
            "cart_count": sum(max(0, int(v or 0)) for v in cart.values()),
            "product_id": str(product_id),
            "wishlist_active": active,
        })
    flash(message)
    target = request.form.get("return_to", "/")
    if not target.startswith("/") or target.startswith("//"):
        target = "/"
    return redirect(target)

@app.route("/wishlist/add-all", methods=["POST"])
def wishlist_add_all():
    try:
        data = load_data()
        wishlist = {str(x) for x in session.get("wishlist", [])}
        cart = session.get("cart", {})
        added = 0
        for product in data.get("products", []):
            pid = str(product.get("id", ""))
            if pid not in wishlist or not product.get("active", True):
                continue
            current = max(0, int(cart.get(pid, 0)))
            available = max(0, int(product.get("stock", 0)) - current)
            if available > 0:
                cart[pid] = current + 1
                added += 1
        session["cart"] = cart
        if added:
            flash(f"{added} available wishlist product(s) added to your cart.")
        else:
            flash("No wishlist products are currently available.", "error")
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Wishlist add-all failed")
        flash("Could not add wishlist items: " + str(exc), "error")
    return redirect(url_for("cart"))


# ==========================================================
# CART
# ==========================================================

def cart_details(data):
    cart = session.get("cart", {})
    rows = []
    total = 0

    for product in data["products"]:
        pid = str(product.get("id"))
        quantity = int(cart.get(pid, 0))

        if quantity <= 0:
            continue

        price = float(product.get("price", 0))
        subtotal = price * quantity

        rows.append({
            "product": product,
            "quantity": quantity,
            "subtotal": subtotal
        })
        total += subtotal

    return rows, round(total, 2)


CART_CONTENT = r"""
<div class="section-head">
    <div>
        <h2>Shopping Cart</h2>
        <p>Review your items before checkout.</p>
    </div>
    <a class="btn btn-outline" href="{{ url_for('home') }}">← Continue Shopping</a>
</div>

{% if rows %}
<div class="cart-layout">
    <div class="card">
        {% for row in rows %}
        <div class="cart-item" data-cart-product="{{ row.product.id }}">
            <div class="cart-thumb">
                {% if row.product.get('image') %}
                <img src="{{ row.product.image|image_src('160') }}" alt="" loading="lazy" decoding="async">
                {% else %}
                🛍️
                {% endif %}
            </div>
            <div style="flex:1;min-width:0">
                <strong>{{ row.product.name }}</strong>
                <div class="stock-label">{{ row.product.price|money }} each</div>
                <div class="qty-control">
                    <form method="post" data-ajax-action="cart" action="{{ url_for('cart_decrease', product_id=row.product.id) }}">
                        <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                        <button>−</button>
                    </form>
                    <strong class="cart-quantity">{{ row.quantity }}</strong>
                    <form method="post" data-ajax-action="cart" action="{{ url_for('add_to_cart', product_id=row.product.id) }}">
                        <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                        <button>＋</button>
                    </form>
                    <form method="post" data-ajax-action="cart" action="{{ url_for('remove_from_cart', product_id=row.product.id) }}">
                        <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                        <button title="Remove">×</button>
                    </form>
                </div>
            </div>
            <strong class="cart-line-subtotal">{{ row.subtotal|money }}</strong>
        </div>
        {% endfor %}
    </div>

    <div class="card">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap">
            <h3 style="margin-top:0">Order Summary</h3>
            <form method="post" data-ajax-action="cart" action="{{ url_for('clear_cart') }}" data-confirm="Remove all items from your cart?">
                <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
                <button class="btn btn-small btn-outline" type="submit">Clear Cart</button>
            </form>
        </div>
        <div class="summary-line">
            <span>Subtotal</span><strong class="cart-summary-subtotal">{{ total|money }}</strong>
        </div>
        <div class="summary-line">
            <span>Delivery</span><span>Calculated at checkout</span>
        </div>
        <div class="summary-line summary-total">
            <span>Total</span><span class="cart-summary-total">{{ total|money }}</span>
        </div>
        <a class="btn" style="width:100%;margin-top:18px"
           href="{{ url_for('checkout') }}">Proceed to Checkout →</a>
        <p style="color:var(--muted);font-size:11px;line-height:1.6">
            Your order will be confirmed after you submit your details.
        </p>
    </div>
</div>
{% else %}
<div class="card empty">
    <div class="empty-icon">🛒</div>
    <h2>Your cart is waiting</h2>
    <p>You haven't added any products yet.</p>
    <a class="btn" href="{{ url_for('home') }}">Start Shopping</a>
</div>
{% endif %}
"""


@app.route("/cart")
def cart():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    try:
        rows, total = cart_details(data)
    except (TypeError, ValueError, KeyError):
        logger.exception("Cart contents could not be calculated")
        session["cart"] = {}
        rows, total = [], 0
        flash("Your cart was refreshed because one or more saved products are no longer available.", "error")
    return page("Shopping Cart", CART_CONTENT, rows=rows, total=total)


@app.route("/cart/add/<product_id>", methods=["POST"])
def add_to_cart(product_id):
    try:
        data = load_data()
    except StoreError as exc:
        if _is_customer_ajax_request():
            return jsonify({"success": False, "error": str(exc)}), 503
        flash(str(exc), "error")
        return redirect(url_for("home"))

    product = find_product(data, product_id)
    if not product or not product.get("active", True):
        message = "Product not found or currently unavailable."
        if _is_customer_ajax_request():
            return _cart_action_json(data, message, False, product_id, status=404)
        flash(message, "error")
        return redirect(request.referrer or url_for("home"))

    cart = session.get("cart", {})
    current = int(cart.get(str(product_id), 0))
    stock = int(product.get("stock", 0))
    if current >= stock:
        message = "You cannot add more than available stock."
        success = False
    else:
        cart[str(product_id)] = current + 1
        session["cart"] = cart
        message = "Product added to your cart."
        success = True

    if _is_customer_ajax_request():
        return _cart_action_json(data, message, success, product_id, status=200 if success else 409)
    flash(message, "" if success else "error")
    return redirect(request.referrer or url_for("home"))


@app.route("/cart/decrease/<product_id>", methods=["POST"])
def cart_decrease(product_id):
    ajax = _is_customer_ajax_request()
    data = None
    if ajax:
        try:
            data = load_data()
        except StoreError as exc:
            return jsonify({"success": False, "error": str(exc)}), 503
    cart = session.get("cart", {})
    pid = str(product_id)
    if pid in cart:
        cart[pid] = int(cart[pid]) - 1
        if cart[pid] <= 0:
            cart.pop(pid, None)
    session["cart"] = cart
    if ajax:
        return _cart_action_json(data, "Cart updated.", True, pid)
    return redirect(url_for("cart"))


@app.route("/cart/remove/<product_id>", methods=["POST"])
def remove_from_cart(product_id):
    ajax = _is_customer_ajax_request()
    data = None
    if ajax:
        try:
            data = load_data()
        except StoreError as exc:
            return jsonify({"success": False, "error": str(exc)}), 503
    cart = session.get("cart", {})
    cart.pop(str(product_id), None)
    session["cart"] = cart
    if ajax:
        return _cart_action_json(data, "Item removed from cart.", True, product_id)
    flash("Item removed from cart.")
    return redirect(url_for("cart"))


@app.route("/cart/clear", methods=["POST"])
def clear_cart():
    ajax = _is_customer_ajax_request()
    data = None
    if ajax:
        try:
            data = load_data()
        except StoreError as exc:
            return jsonify({"success": False, "error": str(exc)}), 503
    session["cart"] = {}
    if ajax:
        return _cart_action_json(data, "Your cart has been cleared.")
    flash("Your cart has been cleared.")
    return redirect(url_for("cart"))

# ==========================================================
# CUSTOMER ACCOUNTS - PERSISTENT LOGIN
# ==========================================================

ACCOUNT_CONTENT = r"""
<div class="section-head"><div><h2>{{ mode_title }}</h2><p>Use your saved account to restore your profile and order history on a new phone or browser.</p></div></div>
<div class="card" style="max-width:560px;margin:auto">
<form method="post">
 <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
 {% if mode == 'register' %}<div class="field"><label>Your Name</label><input name="name" required maxlength="100" autocomplete="name"></div>{% endif %}
 <div class="field"><label>Mobile Number</label><input name="phone" type="tel" required maxlength="18" autocomplete="tel" placeholder="10-digit mobile number"></div>
 <div class="field"><label>{{ 'Create Password' if mode == 'register' else 'Password' }}</label><input name="password" type="password" required minlength="8" maxlength="128" autocomplete="{{ 'new-password' if mode == 'register' else 'current-password' }}"></div>
 {% if mode == 'register' %}<div class="field"><label>Confirm Password</label><input name="confirm_password" type="password" required minlength="8" maxlength="128" autocomplete="new-password"></div>{% endif %}
 <button type="button" class="btn btn-small btn-outline" onclick="const p=document.querySelector('[name=password]');p.type=p.type==='password'?'text':'password'">Show / Hide Password</button>
 <button class="btn" style="width:100%;margin-top:10px">{{ 'Create My Account' if mode == 'register' else 'Login Securely' }}</button>
</form>
<p class="muted-note" style="margin-top:14px">Your account and order history are stored securely. First-time mobile verification is completed by the store. Forgot your password or mobile number, or need an account change? Send a secure request to the store team below.</p>
<div class="admin-actions"><a href="{{ url_for('account_recovery') }}">Forgot password / account help</a>{% if mode == 'register' %}<a href="{{ url_for('account_login') }}">Already have an account? Login</a>{% else %}<a href="{{ url_for('account_register') }}">New customer? Create account</a>{% endif %}</div>
</div>
"""

@app.route("/account/register", methods=["GET", "POST"])
def account_register():
    if session.get("customer_logged_in"):
        return redirect(url_for("profile"))
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        phone = request.form.get("phone", "").strip()
        password = request.form.get("password", "")
        confirm = request.form.get("confirm_password", "")
        phone_key = normalise_phone(phone)
        if not name or len(name) > 100:
            flash("Enter your name (maximum 100 characters).", "error")
        elif not (10 <= len(phone_key) <= 15):
            flash("Enter a valid mobile number.", "error")
        elif len(password) < 8 or len(password) > 128:
            flash("Password must be at least 8 characters.", "error")
        elif password != confirm:
            flash("Passwords do not match.", "error")
        else:
            try:
                data = load_data()
                existing = get_customer(data, phone=phone_key)
                if existing and existing.get("password_hash"):
                    flash("An account already exists for this mobile number. Please login.", "error")
                else:
                    customer_id = str(existing.get("customer_id") or uuid.uuid4().hex)
                    salt, digest = hash_customer_password(password)
                    customer = existing if existing else {}
                    customer.update({
                        "customer_id": customer_id, "name": name, "phone": phone,
                        "password_salt": salt, "password_hash": digest,
                        "account_enabled": True,
                        "account_verified": False,
                        "account_created_at": india_now().isoformat(timespec="seconds"),
                        "last_login_at": india_now().isoformat(timespec="seconds"),
                        "updated_at": india_now().isoformat(timespec="seconds")
                    })
                    if not existing:
                        customer["created_at"] = india_now().isoformat(timespec="seconds")
                        data.setdefault("customers", []).append(customer)
                    # Do not expose historical orders until the store verifies phone ownership.
                    save_data(data)
                    flash("Account created. Please wait for the store to verify your mobile number before your first login.")
                    return redirect(url_for("account_login"))
            except StoreError as exc:
                logger.exception("Customer account registration failed")
                flash("Could not create account: " + str(exc), "error")
    return page("Create Customer Account", ACCOUNT_CONTENT, mode="register", mode_title="Create Your Account")


@app.route("/account/login", methods=["GET", "POST"])
def account_login():
    if session.get("customer_logged_in"):
        return redirect(url_for("profile"))
    if request.method == "POST":
        phone = request.form.get("phone", "").strip()
        password = request.form.get("password", "")
        try:
            data = load_data()
            customer = get_customer(data, phone=phone)
            if not customer or not customer.get("password_hash") or not verify_customer_password(password, customer):
                flash("Mobile number or password is incorrect.", "error")
            elif customer.get("account_verified") is not True:
                flash("Your account is waiting for one-time mobile verification by the store.", "error")
            elif customer.get("account_enabled") is False:
                flash("This account is temporarily disabled. Please contact the store.", "error")
            else:
                login_now = india_now()
                last_login_raw = str(customer.get("last_login_at", "") or "")
                update_login_stamp = True
                if last_login_raw:
                    try:
                        previous_login = datetime.fromisoformat(last_login_raw.replace("Z", "+00:00"))
                        if previous_login.tzinfo is None:
                            previous_login = previous_login.replace(tzinfo=ZoneInfo("Asia/Kolkata"))
                        update_login_stamp = (login_now - previous_login.astimezone(ZoneInfo("Asia/Kolkata"))) >= timedelta(hours=12)
                    except (TypeError, ValueError):
                        update_login_stamp = True
                if update_login_stamp:
                    customer["last_login_at"] = login_now.isoformat(timespec="seconds")
                    save_data(data)
                cart, wishlist = session.get("cart", {}), session.get("wishlist", [])
                session.clear()
                session["cart"], session["wishlist"] = cart, wishlist
                session["customer_id"] = str(customer.get("customer_id") or uuid.uuid4().hex)
                session["customer_logged_in"] = True
                session["must_change_password"] = bool(customer.get("must_change_password"))
                session["profile"] = {k: customer.get(k, "") for k in ("name", "phone", "email", "address", "latitude", "longitude")}
                session["csrf_token"] = secrets.token_hex(32)
                flash("Welcome back. Your saved profile and order history are ready.")
                if customer.get("must_change_password"):
                    flash("For your account security, please set a new password before continuing.")
                    return redirect(url_for("account_change_password"))
                return redirect(url_for("orders"))
        except StoreError as exc:
            logger.exception("Customer account login failed")
            flash("Could not login right now: " + str(exc), "error")
    return page("Customer Login", ACCOUNT_CONTENT, mode="login", mode_title="Customer Login")


@app.route("/account/change-password", methods=["GET", "POST"])
def account_change_password():
    if not session.get("customer_logged_in"):
        flash("Please login to change your password.", "error")
        return redirect(url_for("account_login"))
    if request.method == "POST":
        current_password = request.form.get("current_password", "")
        new_password = request.form.get("new_password", "")
        confirm_password = request.form.get("confirm_password", "")
        try:
            data = load_data()
            customer = get_customer(data, customer_id=session.get("customer_id"))
            forced_change = bool(customer and customer.get("must_change_password"))
            if not customer or (not forced_change and not verify_customer_password(current_password, customer)):
                flash("Current password is incorrect.", "error")
            elif len(new_password) < 8 or len(new_password) > 128:
                flash("New password must be at least 8 characters.", "error")
            elif new_password != confirm_password:
                flash("New passwords do not match.", "error")
            else:
                salt, digest = hash_customer_password(new_password)
                customer["password_salt"], customer["password_hash"] = salt, digest
                customer["password_changed_at"] = india_now().isoformat(timespec="seconds")
                customer["must_change_password"] = False
                session["must_change_password"] = False
                save_data(data)
                flash("Your password has been changed successfully.")
                return redirect(url_for("profile"))
        except StoreError as exc:
            logger.exception("Customer password change failed")
            flash("Could not change password: " + str(exc), "error")
    return page("Change Password", r"""
    <div class="section-head"><div><h2>Change Password</h2><p>Update the password used to access your customer account.</p></div></div>
    <div class="card" style="max-width:540px;margin:auto"><form method="post">
    <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
    {% if not session.get('must_change_password') %}<div class="field"><label>Current Password</label><input type="password" name="current_password" required autocomplete="current-password"></div>{% else %}<p class="muted-note">Your temporary password has been accepted. Choose a new private password now.</p>{% endif %}
    <div class="field"><label>New Password</label><input type="password" name="new_password" required minlength="8" maxlength="128" autocomplete="new-password"></div>
    <div class="field"><label>Confirm New Password</label><input type="password" name="confirm_password" required minlength="8" maxlength="128" autocomplete="new-password"></div>
    <button class="btn">Update Password</button></form></div>
    """)


ACCOUNT_RECOVERY_CONTENT = r"""
<div class="section-head"><div><h2>Account Help & Recovery</h2><p>Send one request to the store team. Do not share your current password.</p></div></div>
<div class="card" style="max-width:650px;margin:auto">
<form method="post"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<div class="field"><label>Your full name *</label><input name="name" required maxlength="100" autocomplete="name"></div>
<div class="field"><label>Mobile number linked to account (if known)</label><input name="phone" type="tel" maxlength="18" placeholder="Leave blank if you forgot it"></div>
<div class="field"><label>Alternate contact number or email *</label><input name="contact" required maxlength="120" placeholder="A number/email where the store can contact you"></div>
<div class="field"><label>What do you need help with? *</label><select name="request_type" required><option value="password_reset">Reset my password</option><option value="forgot_phone">I forgot which mobile number I used</option><option value="change_phone">Request a mobile number change</option><option value="change_password">Request help changing my password</option><option value="account_access">I cannot access my account</option></select></div>
<div class="field"><label>Extra details (optional)</label><textarea name="details" maxlength="600" placeholder="Add an order ID or details that help the store identify your account."></textarea></div>
<button class="btn" style="width:100%">Send Request</button></form>
<p class="muted-note">The store will verify your identity using the contact details you provide. Passwords are never sent automatically by this form.</p>
<a href="{{ url_for('account_login') }}">← Back to Login</a></div>
"""

@app.route("/account/recovery", methods=["GET", "POST"])
def account_recovery():
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        phone = request.form.get("phone", "").strip()
        contact = request.form.get("contact", "").strip()
        request_type = request.form.get("request_type", "account_access").strip()
        details = request.form.get("details", "").strip()
        allowed = {"password_reset", "forgot_phone", "change_phone", "change_password", "account_access"}
        if not name or not contact or request_type not in allowed:
            flash("Please enter your name, alternate contact and request type.", "error")
        elif phone and not re.fullmatch(r"[0-9+() -]{10,18}", phone):
            flash("Please check the mobile number, or leave it blank if forgotten.", "error")
        else:
            try:
                data = load_data()
                settings = data.setdefault("settings", {})
                requests_list = settings.setdefault("account_recovery_requests", [])
                # Basic duplicate suppression: one open request per normalized phone/contact.
                key = normalise_phone(phone) if phone else contact.casefold()
                duplicate = next((x for x in requests_list if x.get("status", "Open") == "Open" and (normalise_phone(x.get("phone", "")) if x.get("phone") else str(x.get("contact", "")).casefold()) == key), None)
                if duplicate:
                    flash("An open request already exists for these details. The store team will review it.")
                else:
                    requests_list.append({"id": uuid.uuid4().hex, "name": name, "phone": phone, "contact": contact,
                        "request_type": request_type, "details": details, "status": "Open",
                        "created_at": india_now().isoformat(timespec="seconds")})
                    settings["account_recovery_requests"] = requests_list[-500:]
                    save_data(data)
                    flash("Your request has been sent to the store team. Keep your alternate contact available.")
                    return redirect(url_for("account_login"))
            except StoreError as exc:
                logger.exception("Account recovery request failed")
                flash("Could not send request right now: " + str(exc), "error")
    return page("Account Recovery", ACCOUNT_RECOVERY_CONTENT)


@app.route("/account/logout", methods=["GET", "POST"])
def account_logout():
    cart, wishlist = session.get("cart", {}), session.get("wishlist", [])
    session.clear()
    session["cart"], session["wishlist"] = cart, wishlist
    session["csrf_token"] = secrets.token_hex(32)
    flash("You have logged out of your customer account.")
    return redirect(url_for("home"))


# ==========================================================
# CUSTOMER PROFILE
# ==========================================================

PROFILE_CONTENT = r"""
<div class="section-head"><div><h2>My Profile</h2><p>Your details are securely saved for faster checkout.</p></div></div>
{% if customer_announcements %}<div class="card" style="margin-bottom:18px"><h3>🔔 Store Updates & Offers</h3>{% for a in customer_announcements %}<div style="padding:10px 0;border-bottom:1px solid var(--border)"><strong>{{ a.get('title','') }}</strong><p style="margin:5px 0">{{ a.get('message','') }}</p><small class="muted-note">{{ a.get('created_at','') }}</small></div>{% endfor %}</div>{% endif %}
<div class="card profile-card" style="max-width:780px">
    <div class="profile-progress"><span>Delivery profile</span><span class="badge">{{ 'Account protected' if session.get('customer_logged_in') else 'Guest profile' }}</span></div>
    <form method="post">
        <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
        <div class="form-grid">
            <div class="field"><label>Full Name *</label><input name="name" value="{{ profile.get('name','') }}" placeholder="Your full name" required maxlength="100"></div>
            <div class="field"><label>Phone Number *</label><input name="phone" type="tel" value="{{ profile.get('phone','') }}" placeholder="10-digit mobile number" required pattern="[0-9+ -]{10,16}"></div>
        </div>
        <div class="field"><label>Email Address</label><input type="email" name="email" value="{{ profile.get('email','') }}" placeholder="name@example.com"></div>
        <div class="form-grid">
            <div class="field"><label>Occupation (optional)</label><input name="occupation" maxlength="80" value="{{ profile.get('occupation','') }}" placeholder="e.g. Student, Teacher, Business"></div>
            <div class="field"><label>Business / Company (optional)</label><input name="company_name" maxlength="100" value="{{ profile.get('company_name','') }}" placeholder="Company or business name"></div>
            <div class="field"><label>Customer Type (optional)</label><select name="customer_type"><option value="Individual" {% if profile.get('customer_type','Individual') == 'Individual' %}selected{% endif %}>Individual</option><option value="Business" {% if profile.get('customer_type') == 'Business' %}selected{% endif %}>Business</option></select></div>
            <div class="field"><label>Preferred Contact Method</label><select name="preferred_contact"><option value="" {% if not profile.get('preferred_contact') %}selected{% endif %}>No preference</option>{% for method in ['Phone','SMS','WhatsApp','Email'] %}<option value="{{ method }}" {% if profile.get('preferred_contact') == method %}selected{% endif %}>{{ method }}</option>{% endfor %}</select></div>
            <div class="field"><label>Preferred Delivery Time (optional)</label><select name="preferred_delivery_time"><option value="">No preference</option>{% for method in ['Morning','Afternoon','Evening'] %}<option value="{{ method }}" {% if profile.get('preferred_delivery_time') == method %}selected{% endif %}>{{ method }}</option>{% endfor %}</select></div>
        </div>
        <div class="field"><label>Complete Delivery Address *</label><textarea name="address" placeholder="House / Flat, building, street, area, landmark, city, PIN code" required>{{ profile.get('address','') }}</textarea></div>
        <div class="location-panel">
            <div><strong>📍 Delivery location</strong><p id="locationMessage">Location is mandatory for order delivery. Allow location access to save your delivery coordinates.</p></div>
            <input type="hidden" name="latitude" id="latitude" value="{{ profile.get('latitude','') }}">
            <input type="hidden" name="longitude" id="longitude" value="{{ profile.get('longitude','') }}">
            <button class="btn btn-outline" type="button" onclick="captureLocation()">Use my current location</button>
            <small id="locationStatus">{% if profile.get('latitude') and profile.get('longitude') %}Location saved ✓{% else %}Location not enabled{% endif %}</small>
        </div>
        <button class="btn" type="submit" style="width:100%;margin-top:18px">Save My Profile →</button>
    </form>
    <p class="muted-note">{% if session.get('customer_logged_in') %}Your profile and order history are linked to your customer account. You can login again from another device using your mobile number and password.{% else %}Create a customer account to restore your profile and order history after changing or reinstalling your browser/app. Guest checkout remains available.{% endif %}</p>
{% if session.get('customer_logged_in') %}<div class="admin-actions"><a class="btn btn-outline" href="{{ url_for('account_change_password') }}">Change Password</a><a class="btn btn-outline" href="{{ url_for('account_logout') }}">Logout from Account</a></div>{% endif %}
{% if not session.get('customer_logged_in') %}<a class="btn btn-outline" href="{{ url_for('account_register') }}">Create Account & Save My Orders</a>{% endif %}
</div>
<script>
function captureLocation(){
 const status=document.getElementById('locationStatus'), msg=document.getElementById('locationMessage');
 if(!navigator.geolocation){status.textContent='Location is not supported by this browser.';return;}
 status.textContent='Requesting location permission…';
 navigator.geolocation.getCurrentPosition(pos=>{
  document.getElementById('latitude').value=pos.coords.latitude;
  document.getElementById('longitude').value=pos.coords.longitude;
  status.textContent='Location enabled and captured ✓';
  msg.textContent='Your location has been captured. Save profile to store it.';
 },err=>{
  status.textContent=err.code===1?'Permission denied. Please allow location in browser settings.':'Could not get location. Please try again.';
 },{enableHighAccuracy:true,timeout:15000,maximumAge:60000});
}
</script>
<div class="section-head"><div><h2>My Orders</h2><p>Your recent and previous purchases.</p></div></div>
{% if customer_orders %}
<div class="table-wrap"><table><thead><tr><th>Order ID / Tracking</th><th>Date</th><th>Payment</th><th>Order Status</th></tr></thead><tbody>
{% for o in customer_orders %}
<tr><td><a class="btn btn-small btn-outline" href="{{ url_for('orders', order_id=o.get('id',''), phone=o.get('phone','')) }}">{{ o.get('id','') }} · Track</a></td>
<td>{{ o.get('date','') }}</td><td>{{ o.get('payment_status','Pending') }}</td><td><span class="badge">{{ o.get('status','Pending') }}</span></td></tr>
{% endfor %}</tbody></table></div>
{% else %}<div class="card"><p class="muted-note">Orders placed with this saved customer profile will appear here.</p></div>{% endif %}
"""


@app.route("/profile", methods=["GET", "POST"])
def profile():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = None

    saved = session.get("profile", {})
    if data is not None:
        saved = get_customer(data, customer_id=session.get("customer_id")) or saved

    if request.method == "POST":
        profile_data = {
            "name": request.form.get("name", "").strip(),
            "phone": request.form.get("phone", "").strip(),
            "email": request.form.get("email", "").strip(),
            "occupation": request.form.get("occupation", "").strip()[:80],
            "company_name": request.form.get("company_name", "").strip()[:100],
            "preferred_contact": request.form.get("preferred_contact", "").strip()[:30],
            "customer_type": request.form.get("customer_type", "Individual").strip()[:20],
            "preferred_delivery_time": request.form.get("preferred_delivery_time", "").strip()[:20],
            "address": request.form.get("address", "").strip(),
            "latitude": request.form.get("latitude", "").strip(),
            "longitude": request.form.get("longitude", "").strip()
        }
        if not profile_data["name"] or not profile_data["phone"] or not profile_data["address"]:
            flash("Name, phone and delivery address are required.", "error")
        elif not re.fullmatch(r"[0-9+() -]{10,18}", profile_data["phone"]):
            flash("Please enter a valid phone number.", "error")
        elif not profile_data["email"] or re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", profile_data["email"]):
            if not valid_coordinates(profile_data["latitude"], profile_data["longitude"]):
                flash("Location is mandatory for order. Please tap Use my current location and allow permission.", "error")
            elif data is None:
                flash("Profile cannot be saved because Google Drive is not reachable. Please try again.", "error")
            else:
                try:
                    save_customer_profile(data, profile_data)
                    flash("Your profile has been saved to Google Drive.")
                    return redirect(url_for("profile"))
                except StoreError as exc:
                    logger.exception("Customer profile save failed")
                    flash("Could not save profile: " + str(exc), "error")
        else:
            flash("Please enter a valid email address.", "error")

    customer_orders = []
    if data is not None:
        cid = str(session.get("customer_id", ""))
        saved_phone = str(saved.get("phone", "")).strip()
        customer_orders = [
            o for o in data.get("orders", [])
            if (cid and str(o.get("customer_id", "")) == cid)
            or (saved_phone and normalise_phone(o.get("phone", "")) == normalise_phone(saved_phone))
        ]
        customer_orders.sort(key=lambda o: str(o.get("date", "")), reverse=True)
    customer_announcements = []
    if data is not None and session.get("customer_logged_in"):
        phone_key = normalise_phone(saved.get("phone", ""))
        customer_announcements = [a for a in data.get("settings", {}).get("customer_announcements", [])
            if a.get("active", True) and (not a.get("phone") or normalise_phone(a.get("phone")) == phone_key)]
        customer_announcements = list(reversed(customer_announcements[-20:]))
    return page("My Profile", PROFILE_CONTENT, profile=saved, customer_orders=customer_orders, customer_announcements=customer_announcements)


# ==========================================================
# CHECKOUT
# ==========================================================

CHECKOUT_CONTENT = r"""
<div class="section-head"><div><h2>Checkout</h2><p>Almost there — confirm delivery details and payment.</p></div><a class="btn btn-outline" href="{{ url_for('cart') }}">← Back to Cart</a></div>
<div class="cart-layout">
 <div class="card">
  <h3 style="margin-top:0">Delivery Information</h3>
  <form method="post" id="checkoutForm">
   <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
   <div class="form-grid">
    <div class="field"><label>Full Name *</label><input name="name" value="{{ profile.get('name','') }}" required></div>
    <div class="field"><label>Phone Number *</label><input name="phone" type="tel" value="{{ profile.get('phone','') }}" required></div>
   </div>
   <div class="field"><label>Email Address</label><input type="email" name="email" value="{{ profile.get('email','')}}"></div>
   <div class="field"><label>Delivery Address *</label><textarea name="address" required>{{ profile.get('address','') }}</textarea></div>
   <div class="location-panel">
    <div><strong>📍 Delivery location (mandatory)</strong><p id="checkoutLocationText">Tap the button and allow location permission to continue.</p></div>
    <input type="hidden" name="latitude" id="checkoutLat" value="{{ profile.get('latitude','') }}">
    <input type="hidden" name="longitude" id="checkoutLng" value="{{ profile.get('longitude','') }}">
    <button class="btn btn-outline" type="button" onclick="checkoutLocation()">Enable Location</button>
    <small id="checkoutLocationStatus">{% if profile.get('latitude') and profile.get('longitude') %}Location available ✓{% else %}Location not enabled{% endif %}</small>
   </div>
   <div class="card" style="margin:18px 0;background:#f7fbf8;border:1px solid var(--border)">
    <h3 style="margin-top:0">Choose Delivery Time</h3>
    <div class="field"><label>When should we deliver?</label><select name="delivery_mode" id="deliveryMode" onchange="toggleDeliverySchedule()"><option value="ASAP">As soon as possible (ASAP)</option><option value="Scheduled">Choose a delivery time slot</option></select></div>
    <div id="deliveryScheduleFields" class="form-grid hidden">
     <div class="field"><label>Delivery Date</label><input type="date" name="delivery_date" id="deliveryDate" min="{{ delivery_date_min }}" max="{{ delivery_date_max }}"></div>
     <div class="field"><label>Available Time Slot</label><select name="delivery_slot" id="deliverySlot">{% for slot in delivery_slots %}<option value="{{ slot }}">{{ slot }}</option>{% endfor %}</select></div>
    </div>
    <p class="muted-note">ASAP orders show an estimated arrival range. Scheduled slots are capacity-limited to help avoid overbooking.</p>
   </div>
   <div class="field" style="margin-top:20px"><label>Choose Payment Method</label>
    <select name="payment_method" id="paymentMethod" onchange="toggleOnlinePayment()">
     <option value="Cash on Delivery">Cash on Delivery</option><option value="Online Payment">Online Payment (UPI)</option>
    </select>
   </div>
   <div id="onlinePaymentBox" class="upi-panel hidden">
    <strong>Pay securely using any UPI app</strong>
    <p>Amount payable: <b>{{ total|money }}</b></p>
    <a class="btn" id="upiPayButton" href="{{ upi_payment_url }}" style="width:100%" onclick="markUpiOpened()">Open UPI App · Pay {{ total|money }}</a>
    {% if upi_id %}<p><strong>UPI ID:</strong> {{ upi_id }}</p>{% endif %}
    <p id="upiHint" class="muted-note">After completing payment in your UPI app, return here and place the order. Payment will remain pending until the store verifies it.</p>
    {% if qr_image %}<div class="qr-box"><p>Or scan this QR code</p><img src="{{ qr_image }}" alt="Store UPI QR code"></div>{% endif %}
    <div class="field"><label>UPI Transaction ID / UTR (optional)</label><input name="upi_reference" placeholder="Enter UTR after payment"></div>
   </div>
   <button class="btn" style="width:100%;margin-top:15px">Place Order →</button>
   <p class="muted-note">Online payment is manually verified by the store. Do not close the page until you have submitted your order.</p>
  </form>
 </div>
 <div class="card order-summary-card">
  <h3 style="margin-top:0">Your Order</h3>
  {% for row in rows %}<div class="summary-line"><span>{{ row.product.name }} × {{ row.quantity }}</span><strong>{{ row.subtotal|money }}</strong></div>{% endfor %}
  <div class="summary-line summary-total"><span>Total to pay</span><span>{{ total|money }}</span></div>
  <a href="{{ url_for('cart') }}" class="btn btn-outline" style="width:100%">Edit Cart</a>
 </div>
</div>
<script>
function toggleDeliverySchedule(){
 const scheduled=document.getElementById('deliveryMode').value==='Scheduled';
 document.getElementById('deliveryScheduleFields').classList.toggle('hidden',!scheduled);
 document.getElementById('deliveryDate').required=scheduled;
 document.getElementById('deliverySlot').required=scheduled;
 if(scheduled){const d=document.getElementById('deliveryDate');if(!d.value)d.value=d.min;loadDeliverySlots();}
}
async function loadDeliverySlots(){
 const date=document.getElementById('deliveryDate').value,select=document.getElementById('deliverySlot');
 if(!date||!select)return;select.innerHTML='<option>Checking availability…</option>';
 try{const response=await fetch('/api/delivery-slots?date='+encodeURIComponent(date),{headers:{'Accept':'application/json'}});const data=await response.json();
  if(!response.ok||!data.success)throw new Error(data.error||'Unavailable');
  select.innerHTML='';data.slots.forEach(slot=>{const option=document.createElement('option');option.value=slot.value;option.disabled=!slot.available;option.textContent=slot.value.replace('-', ' to ')+' · '+(slot.available?slot.remaining+' places left':'Full / unavailable');select.appendChild(option);});
  if(!data.slots.some(x=>x.available)){const option=document.createElement('option');option.value='';option.textContent='No slots available for this date';option.selected=true;select.appendChild(option);}
 }catch(e){select.innerHTML='<option value="">Could not load slots — try again</option>';}
}
document.getElementById('deliveryDate').addEventListener('change',loadDeliverySlots);
function toggleOnlinePayment(){
 const online=document.getElementById('paymentMethod').value==='Online Payment';
 document.getElementById('onlinePaymentBox').classList.toggle('hidden',!online);
}
function checkoutLocation(){
 const status=document.getElementById('checkoutLocationStatus'), label=document.getElementById('checkoutLocationText');
 if(!navigator.geolocation){status.textContent='This browser does not support location.';return;}
 status.textContent='Asking for location permission…';
 navigator.geolocation.getCurrentPosition(pos=>{
  document.getElementById('checkoutLat').value=pos.coords.latitude;
  document.getElementById('checkoutLng').value=pos.coords.longitude;
  status.textContent='Location enabled ✓';label.textContent='Your delivery location has been captured.';
 },err=>{status.textContent=err.code===1?'Permission denied. Allow location in browser settings.':'Location unavailable. Try again.';},{enableHighAccuracy:true,timeout:15000,maximumAge:60000});
}
function markUpiOpened(){document.getElementById('upiHint').textContent='UPI app opened (if installed). Complete payment, return to this page and place your order. Payment is not auto-verified.';}
toggleOnlinePayment();toggleDeliverySchedule();
</script>
"""


@app.route("/api/delivery-slots")
def delivery_slot_availability():
    delivery_date = request.args.get("date", "").strip()
    try:
        chosen = datetime.strptime(delivery_date, "%Y-%m-%d").date()
        today = india_now().date()
        if chosen < today or chosen > today + timedelta(days=7):
            return jsonify({"success": False, "error": "Date is outside the booking window."}), 400
        data = load_data()
        capacity = int(data.get("settings", {}).get("delivery_slot_capacity", 5) or 5)
        slots = []
        for slot in ("09:00-11:00", "11:00-13:00", "13:00-15:00", "15:00-17:00", "17:00-19:00", "19:00-21:00"):
            used = sum(1 for order in data.get("orders", [])
                       if order.get("delivery_date") == delivery_date
                       and order.get("delivery_slot") == slot
                       and order.get("status") not in ("Cancelled", "Returned", "Refunded"))
            start_hour = int(slot.split(":", 1)[0])
            past = chosen == today and start_hour <= india_now().hour
            remaining = max(0, capacity - used)
            slots.append({"value": slot, "remaining": remaining, "available": remaining > 0 and not past})
        return jsonify({"success": True, "slots": slots})
    except ValueError:
        return jsonify({"success": False, "error": "Invalid delivery date."}), 400
    except StoreError as exc:
        logger.exception("Delivery slot availability lookup failed")
        return jsonify({"success": False, "error": "Availability is temporarily unavailable."}), 503


@app.route("/checkout", methods=["GET", "POST"])
def checkout():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        return redirect(url_for("cart"))

    rows, total = cart_details(data)
    if not rows:
        flash("Your cart is empty.", "error")
        return redirect(url_for("home"))

    profile_data = get_customer(data, customer_id=session.get("customer_id")) or session.get("profile", {})
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        phone = request.form.get("phone", "").strip()
        email = request.form.get("email", "").strip()
        address = request.form.get("address", "").strip()
        latitude = request.form.get("latitude", "").strip()
        longitude = request.form.get("longitude", "").strip()
        payment_method = request.form.get("payment_method", "Cash on Delivery")
        if payment_method not in ("Cash on Delivery", "Online Payment"):
            payment_method = "Cash on Delivery"

        if not name or not phone or not address:
            flash("Please complete name, phone and delivery address.", "error")
            return redirect(url_for("checkout"))
        if not valid_coordinates(latitude, longitude):
            flash("Location is mandatory for order. Please enable location and allow browser permission.", "error")
            return redirect(url_for("checkout"))
        if not re.fullmatch(r"[0-9+() -]{10,18}", phone):
            flash("Please enter a valid phone number.", "error")
            return redirect(url_for("checkout"))
        if email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
            flash("Please enter a valid email address.", "error")
            return redirect(url_for("checkout"))

        delivery_mode = request.form.get("delivery_mode", "ASAP")
        delivery_date = ""
        delivery_slot = ""
        delivery_label = ""
        now_local = india_now()
        if delivery_mode == "Scheduled":
            delivery_date = request.form.get("delivery_date", "").strip()
            delivery_slot = request.form.get("delivery_slot", "").strip()
            valid_slots = ("09:00-11:00", "11:00-13:00", "13:00-15:00", "15:00-17:00", "17:00-19:00", "19:00-21:00")
            try:
                chosen_date = datetime.strptime(delivery_date, "%Y-%m-%d").date()
                if chosen_date < now_local.date() or chosen_date > (now_local.date() + timedelta(days=7)):
                    raise ValueError
            except ValueError:
                flash("Choose a delivery date within the next 7 days.", "error")
                return redirect(url_for("checkout"))
            if delivery_slot not in valid_slots:
                flash("Choose a valid delivery time slot.", "error")
                return redirect(url_for("checkout"))
            slot_start = int(delivery_slot.split(":", 1)[0])
            if chosen_date == now_local.date() and slot_start <= now_local.hour:
                flash("That delivery slot has already started. Please choose a later slot.", "error")
                return redirect(url_for("checkout"))
            capacity = int(data.get("settings", {}).get("delivery_slot_capacity", 5) or 5)
            if not available_delivery_slots(data, delivery_date, delivery_slot, capacity):
                flash("This delivery slot is full. Please select another time.", "error")
                return redirect(url_for("checkout"))
            delivery_label = f"{delivery_date} · {delivery_slot.replace('-', ' to ')}"
        else:
            delivery_mode = "ASAP"
            min_eta = int(data.get("settings", {}).get("delivery_eta_min_minutes", 60) or 60)
            max_eta = int(data.get("settings", {}).get("delivery_eta_max_minutes", 120) or 120)
            delivery_label = f"Estimated within {min_eta}-{max_eta} minutes after order confirmation"

        for row in rows:
            product = find_product(data, row["product"]["id"])
            if not product or int(product.get("stock", 0)) < row["quantity"]:
                flash("Some items no longer have enough stock. Please review your cart.", "error")
                return redirect(url_for("cart"))

        order_id = "AS-" + secrets.token_hex(4).upper()
        items = []
        for row in rows:
            product = find_product(data, row["product"]["id"])
            quantity = row["quantity"]
            items.append({
                "id": str(product["id"]), "name": product["name"],
                "price": float(product["price"]), "quantity": quantity,
                "image": str(product.get("image", "") or "")
            })
            product["stock"] = int(product.get("stock", 0)) - quantity

        payment_status = "Pending" if payment_method == "Online Payment" else "Cash on Delivery"
        order = {
            "id": order_id, "date": datetime.now().isoformat(timespec="seconds"),
            "customer_id": session.get("customer_id", ""),
            "customer_name": name, "phone": phone, "email": email, "address": address,
            "customer_type": str(profile_data.get("customer_type", "Individual") or "Individual"),
            "occupation": str(profile_data.get("occupation", "") or ""),
            "company_name": str(profile_data.get("company_name", "") or ""),
            "preferred_contact": str(profile_data.get("preferred_contact", "") or ""),
            "preferred_delivery_time": str(profile_data.get("preferred_delivery_time", "") or ""),
            "latitude": float(latitude), "longitude": float(longitude),
            "items": items, "total": total, "status": "Pending",
            "status_history": [{
                "status": "Pending",
                "at": datetime.now().isoformat(timespec="seconds"),
                "note": "Order placed"
            }],
            "payment_method": payment_method, "payment_status": payment_status,
            "upi_reference": request.form.get("upi_reference", "").strip(),
            "delivery_mode": delivery_mode,
            "delivery_date": delivery_date,
            "delivery_slot": delivery_slot,
            "estimated_delivery_label": delivery_label,
            "delivery_assignment_status": "Awaiting dispatch"
        }
        data["orders"].append(order)

        customer_id = session.get("customer_id") or uuid.uuid4().hex
        session["customer_id"] = customer_id
        customer_record = get_customer(data, customer_id=customer_id, phone=phone)
        customer_record.update({
            "customer_id": customer_id,
            "name": name, "phone": phone, "email": email, "address": address,
            "customer_type": str(profile_data.get("customer_type", "Individual") or "Individual"),
            "occupation": str(profile_data.get("occupation", "") or ""),
            "company_name": str(profile_data.get("company_name", "") or ""),
            "preferred_contact": str(profile_data.get("preferred_contact", "") or ""),
            "preferred_delivery_time": str(profile_data.get("preferred_delivery_time", "") or ""),
            "latitude": float(latitude), "longitude": float(longitude),
            "last_order": order_id, "updated_at": datetime.now().isoformat(timespec="seconds")
        })
        if customer_record not in data["customers"]:
            data["customers"].append(customer_record)

        data["payments"].append({
            "order_id": order_id, "amount": total, "method": payment_method,
            "status": payment_status, "date": order["date"],
            "upi_reference": order["upi_reference"]
        })
        try:
            save_data(data)
        except StoreError as exc:
            logger.exception("Order save failed")
            flash("Order could not be saved. No order confirmation was created. " + str(exc), "error")
            return redirect(url_for("checkout"))

        session["profile"] = {
            "name": name, "phone": phone, "email": email, "address": address,
            "latitude": latitude, "longitude": longitude
        }
        session["cart"] = {}
        session["last_order_id"] = order_id
        return redirect(url_for("order_success", order_id=order_id))

    return page(
        "Checkout", CHECKOUT_CONTENT, rows=rows, total=total,
        profile=profile_data, settings=data.get("settings", {}),
        delivery_date_min=india_now().date().isoformat(),
        delivery_date_max=(india_now().date() + timedelta(days=7)).isoformat(),
        delivery_slots=["09:00-11:00", "11:00-13:00", "13:00-15:00", "15:00-17:00", "17:00-19:00", "19:00-21:00"],
        qr_image=data.get("settings", {}).get("payment_qr_image", ""),
        upi_id=data.get("settings", {}).get("upi_id", ""),
        upi_payment_url=(
            "upi://pay?pa=" + requests.utils.quote(str(data.get("settings", {}).get("upi_id", ""))) +
            "&pn=" + requests.utils.quote(str(data.get("settings", {}).get("store_name", "Store"))) +
            "&am=" + format(total, ".2f") + "&cu=INR&tn=" +
            requests.utils.quote(str(data.get("settings", {}).get("store_name", "Store")))
        )
    )


# ==========================================================
# ORDER SUCCESS AND ORDER TRACKING
# ==========================================================

SUCCESS_CONTENT = r"""
<div class="card empty">
    <div class="empty-icon">✅</div>
    <span class="badge">Order received</span>
    <h1>Thank you for shopping with {{ store_name }}!</h1>
    <p>Your order has been submitted successfully.</p>
    <h2>{{ order_id }}</h2>
    <p>Keep your order ID to check your order status.</p>
    <a class="btn" href="{{ url_for('orders') }}">Track My Order</a>
    {% if customer_phone %}<a class="btn btn-outline" target="_blank" rel="noopener" href="{{ url_for('order_invoice', order_id=order_id, phone=customer_phone) }}">🧾 View Invoice</a>{% endif %}
    <a class="btn btn-outline" href="{{ url_for('home') }}">Continue Shopping</a>
</div>
"""


@app.route("/order-success/<order_id>")
def order_success(order_id):
    if session.get("last_order_id") != order_id:
        return redirect(url_for("orders"))

    return page(
        "Order Confirmed",
        SUCCESS_CONTENT,
        order_id=order_id,
        customer_phone=session.get("profile", {}).get("phone", "")
    )


ORDERS_CONTENT = r"""
<div class="section-head">
    <div>
        <h2>My Orders</h2>
        <p>Track delivery, view order updates and quickly buy again.</p>
    </div>
</div>

{% if customer_orders %}
<div class="card" style="margin-bottom:18px">
 <div class="section-head" style="margin-bottom:10px"><div><h3>Order History</h3><p class="muted-note">{% if session.get('customer_logged_in') %}Orders linked to your saved customer account across devices.{% else %}Orders linked to this browser profile. Login to restore them across devices.{% endif %}</p></div></div>
 <div class="toolbar" style="margin:8px 0 14px"><select id="myOrderFilter" class="sort-select" onchange="filterMyOrders()" aria-label="Filter order status"><option value="all">All statuses</option><option value="pending">Pending</option><option value="confirmed">Confirmed</option><option value="processing">Processing</option><option value="out for delivery">Out for delivery</option><option value="delivered">Delivered</option><option value="cancelled">Cancelled</option></select><select id="myOrderYear" class="sort-select" onchange="filterMyOrders()" aria-label="Filter order year"><option value="all">All years</option>{% for y in customer_order_years %}<option value="{{ y }}">{{ y }}</option>{% endfor %}</select><select id="myOrderMonth" class="sort-select" onchange="filterMyOrders()" aria-label="Filter order month"><option value="all">All months</option>{% for m in range(1,13) %}<option value="{{ m }}">{{ customer_month_names[m-1] }}</option>{% endfor %}</select><span class="muted-note" id="myOrderCount">{{ customer_orders|length }} order(s)</span></div>
 <div class="my-order-list">
 {% for o in customer_orders %}
 <article class="my-order-card" data-order-status="{{ o.get('status','Pending')|lower }}" data-order-year="{{ o.get('_filter_year','') }}" data-order-month="{{ o.get('_filter_month','') }}">
  <div class="my-order-top"><div><strong>{{ o.get('id','Order') }}</strong><div class="muted-note">{{ o.get('date','') }}</div></div><span class="badge">{{ o.get('status','Pending') }}</span></div>
  <div class="my-order-items">{% for item in o.get('items',[])[:3] %}<div class="my-order-item">{% if item.get('display_image') %}<img src="{{ item.get('display_image')|image_src('160') }}" alt="{{ item.get('name','Item') }}" loading="lazy" decoding="async">{% else %}<span class="my-order-item-placeholder">🛍️</span>{% endif %}<div class="item-copy"><strong>{{ item.get('name','Item') }}</strong><div class="muted-note">Quantity: {{ item.get('quantity',1) }}</div></div></div>{% endfor %}{% if o.get('items',[])|length > 3 %}<span>+ {{ o.get('items',[])|length - 3 }} more item(s)</span>{% endif %}</div>
  <div class="my-order-bottom"><span class="muted-note">Payment status: {{ o.get('payment_status','Pending') }}</span><span class="muted-note">Order details available</span></div>
  <div class="muted-note">Expected: {{ o.get('estimated_delivery_label','Awaiting estimate') }}{% if o.get('delivery_person_name') and o.get('status') == 'Out for Delivery' %}<br>Partner: {{ o.get('delivery_person_name') }}{% endif %}</div>
  <div class="admin-actions" style="margin-top:10px">
   <a class="btn btn-small btn-outline" href="{{ url_for('orders', order_id=o.get('id',''), phone=o.get('phone','')) }}">Track / Details</a>
   <form method="post" action="{{ url_for('reorder_order', order_id=o.get('id','')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small">↻ Buy Again</button></form>
  </div>
 </article>
 {% endfor %}
 </div>
</div>
{% else %}
<div class="card" style="margin-bottom:18px"><h3>No orders yet</h3><p class="muted-note">Once you place an order using this browser and customer profile, it will appear here automatically.</p><a class="btn" href="{{ url_for('home') }}#products">Start Shopping →</a></div>
{% endif %}

<div class="section-head"><div><h3>Find an Order Manually</h3><p>Use your order ID and checkout phone number if you are on a different device.</p></div></div>
<div class="card" style="max-width:600px">
    <form method="post">
        <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
        <div class="field">
            <label>Order ID</label>
            <input name="order_id" value="{{ order_id }}"
                   placeholder="Example: AS-12345678" required>
        </div>
        <div class="field">
            <label>Phone Number</label>
            <input name="phone" value="{{ phone }}"
                   placeholder="Phone number used at checkout" required>
        </div>
        <button class="btn">Find My Order</button>
    </form>
</div>

{% if searched %}
<div class="section-head"><h2>Order Result</h2></div>
{% if order %}
<div class="card">
    <div style="display:flex;justify-content:space-between;gap:10px;flex-wrap:wrap">
        <strong>{{ order.id }}</strong>
        <span class="badge">{{ order.status }}</span>
    </div>
    <p style="color:var(--muted);font-size:12px">{{ order.date }}</p>
    {% for item in order.get('items', []) %}
    <div class="summary-line" style="gap:12px;align-items:center">
        <span style="display:flex;align-items:center;gap:10px;min-width:0">{% if item.get('display_image') %}<img class="tracking-item-image" src="{{ item.get('display_image')|image_src('160') }}" alt="{{ item.get('name','Product') }}" loading="lazy" decoding="async">{% endif %}<span>{{ item.get('name','Product') }} × {{ item.get('quantity',1) }}</span></span>
        <strong>{{ (item.price * item.quantity)|money }}</strong>
    </div>
    {% endfor %}
    <div class="summary-line summary-total">
        <span>Order Total</span><strong>{{ order.total|money }}</strong>
    </div>
    <p>Payment: {{ order.get('payment_method','—') }} — {{ order.get('payment_status','—') }}</p>
    <a class="btn btn-outline" target="_blank" rel="noopener" href="{{ url_for('order_invoice', order_id=order.id, phone=phone) }}">🧾 View / Print Invoice</a>
    <div class="order-detail">
      <strong>Delivery details</strong><br>
      {{ order.get('customer_name','') }} · {{ order.get('phone','') }}<br>
      <strong>Expected delivery:</strong> {{ order.get('estimated_delivery_label','To be confirmed by store') }}<br>
      {% if order.get('status') == 'Out for Delivery' and order.get('delivery_person_name') %}<strong>Delivery partner:</strong> {{ order.get('delivery_person_name') }}{% if order.get('delivery_person_phone') %} · <a href="tel:{{ order.delivery_person_phone }}">{{ order.delivery_person_phone }}</a>{% endif %}<br>{% endif %}
      {{ order.get('address','Address not available') }}<br>
      {% if order.get('latitude') and order.get('longitude') %}
      <a target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ order.latitude }},{{ order.longitude }}">View delivery location in Google Maps ↗</a>
      {% endif %}
    </div>
    <div class="status-timeline">
      {% for step in tracking_steps %}
      <div class="status-step {% if step == order.get('status','Pending') %}active{% endif %}">{{ step }}</div>
      {% endfor %}
    </div>
    {% if order.get('status_history') %}
    <div class="order-detail"><strong>Order activity</strong>
      {% for event in order.get('status_history',[])|reverse %}
      <div style="padding:7px 0;border-bottom:1px solid var(--border)"><b>{{ event.get('status','Update') }}</b> · {{ event.get('at','') }}<br>{{ event.get('note','') }}</div>
      {% endfor %}
    </div>
    {% endif %}
    {% if order.get('return_reason') %}<div class="order-detail"><strong>Return / Support:</strong> {{ order.get('return_status', order.get('status')) }}<br>{{ order.get('return_reason') }}{% if order.get('return_image_url') %}<br><a target="_blank" rel="noopener" href="{{ order.return_image_url }}"><img src="{{ order.return_image_url|image_src('240') }}" alt="Your uploaded return evidence" style="width:110px;height:85px;object-fit:cover;border-radius:8px;margin-top:8px"> View uploaded photo</a>{% endif %}</div>{% endif %}
    {% if order.get('status') in ['Pending','Confirmed'] %}
    <form method="post" class="order-detail">
      <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
      <input type="hidden" name="action" value="cancel">
      <input type="hidden" name="order_id" value="{{ order.id }}">
      <input type="hidden" name="phone" value="{{ phone }}">
      <label><strong>Cancel this order</strong></label>
      <button class="btn btn-small btn-danger" onclick="return confirm('Request cancellation for this order?')">Request Cancellation</button>
    </form>
    {% elif order.get('status') == 'Delivered' %}
    <form method="post" class="order-detail">
      <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
      <input type="hidden" name="action" value="return">
      <input type="hidden" name="order_id" value="{{ order.id }}">
      <input type="hidden" name="phone" value="{{ phone }}">
      <label><strong>Return / Refund / Damage Request</strong></label>
      <select name="request_type" required>
        <option value="Return Requested">Return an item</option>
        <option value="Refund Requested">Request a refund</option>
        <option value="Damaged">Item arrived damaged</option>
        <option value="Replacement Requested">Request replacement</option>
      </select>
      <textarea name="reason" placeholder="Tell us the reason and affected item(s)" required></textarea>
      <label>Upload damage / item photo (optional)</label>
      <input type="file" id="returnPhotoFile" accept="image/jpeg,image/png,image/webp">
      <input type="hidden" name="return_image_data" id="returnImageData">
      <div id="returnPhotoPreview" class="image-preview">Optional photo evidence</div>
      <button class="btn btn-small">Submit Request</button>
    </form>
    {% endif %}
    {% if store_location %}
    <h3>Store-to-delivery route</h3>
    <p class="muted-note">Map and travel-time estimate are based on the saved store pin and delivery pin. This is not live courier GPS tracking.</p>
    <div id="deliveryMap" class="map-frame"
         data-store-lat="{{ store_lat }}" data-store-lng="{{ store_lng }}"
         data-customer-lat="{{ customer_lat }}" data-customer-lng="{{ customer_lng }}"></div>
    <div class="order-detail"><strong>Estimated road journey:</strong> <span id="deliveryEta">Calculating route estimate…</span></div>
    <a target="_blank" rel="noopener" href="https://www.openstreetmap.org/directions?engine=fossgis_osrm_car&route={{ customer_lat }}%2C{{ customer_lng }}%3B{{ store_lat }}%2C{{ store_lng }}">Open route directions ↗</a>
    <link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css">
    <script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
    <script>
    (function(){
      const el=document.getElementById('deliveryMap'); if(!el || !window.L)return;
      const s=[Number(el.dataset.storeLat),Number(el.dataset.storeLng)];
      const c=[Number(el.dataset.customerLat),Number(el.dataset.customerLng)];
      const map=L.map(el).setView([(s[0]+c[0])/2,(s[1]+c[1])/2],13);
      L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© OpenStreetMap'}).addTo(map);
      L.marker(s).addTo(map).bindPopup('Store location');
      L.marker(c).addTo(map).bindPopup('Customer delivery location');
      const bounds=L.latLngBounds([s,c]);map.fitBounds(bounds.pad(0.18));
      const eta=document.getElementById('deliveryEta');
      fetch('https://router.project-osrm.org/route/v1/driving/'+s[1]+','+s[0]+';'+c[1]+','+c[0]+'?overview=full&geometries=geojson')
       .then(r=>r.json()).then(data=>{
        if(!data.routes||!data.routes[0])throw new Error('No route');
        const route=data.routes[0];L.geoJSON(route.geometry,{style:{color:'#176b45',weight:5,opacity:.8}}).addTo(map);
        const mins=Math.max(1,Math.round(route.duration/60)),km=(route.distance/1000).toFixed(1);
        eta.textContent=mins+' min approx. · '+km+' km by road';
       }).catch(()=>{eta.textContent='Route service unavailable right now. Use the map pins for directions.';});
    })();
    </script>
    {% endif %}
</div>
{% else %}
<div class="flash error">No matching order found. Check the order ID and phone number.</div>
{% endif %}
{% endif %}
<script>
(function(){
 const input=document.getElementById('returnPhotoFile');if(!input)return;
 input.addEventListener('change',function(){
  const file=this.files&&this.files[0];if(!file)return;
  if(!['image/jpeg','image/png','image/webp'].includes(file.type)){alert('Choose JPG, PNG or WebP.');this.value='';return;}
  const preview=document.getElementById('returnPhotoPreview');preview.textContent='Preparing photo…';
  const reader=new FileReader();reader.onload=e=>{const image=new Image();image.onload=()=>{
   const canvas=document.createElement('canvas'),scale=Math.min(1,1200/Math.max(image.width,image.height));
   canvas.width=Math.max(1,Math.round(image.width*scale));canvas.height=Math.max(1,Math.round(image.height*scale));
   canvas.getContext('2d').drawImage(image,0,0,canvas.width,canvas.height);
   const data=canvas.toDataURL('image/jpeg',0.72);
   if(data.length>820000){preview.textContent='Photo is too large after compression. Choose a smaller photo.';return;}
   document.getElementById('returnImageData').value=data;const img=document.createElement('img');img.src=data;img.alt='Return evidence preview';preview.replaceChildren(img);
  };image.onerror=()=>preview.textContent='Could not open selected image.';image.src=e.target.result;};reader.onerror=()=>preview.textContent='Could not read selected image.';reader.readAsDataURL(file);
 });
})();
{% if order and order.get('status') not in ['Delivered','Cancelled','Returned','Refunded'] %}
setTimeout(()=>{if(!document.hidden&&!document.querySelector('input:focus,textarea:focus,select:focus'))window.location.reload();},60000);
{% endif %}
function filterMyOrders(){
 const status=document.getElementById('myOrderFilter')?.value||'all';
 const year=document.getElementById('myOrderYear')?.value||'all';
 const month=document.getElementById('myOrderMonth')?.value||'all';
 let shown=0;
 document.querySelectorAll('.my-order-card').forEach(card=>{
  const ok=(status==='all'||(card.dataset.orderStatus||'')===status)&&
   (year==='all'||card.dataset.orderYear===year)&&
   (month==='all'||card.dataset.orderMonth===month);
  card.style.display=ok?'':'none';if(ok)shown++;
 });
 const count=document.getElementById('myOrderCount');if(count)count.textContent=shown+' order(s)';
}
</script>
"""


@app.route("/orders", methods=["GET", "POST"])
def orders():
    order_id = request.args.get("order_id", "").strip()
    phone = request.args.get("phone", "").strip()
    order = None
    searched = False
    data = None
    if request.method == "POST":
        order_id = request.form.get("order_id", "").strip()
        phone = request.form.get("phone", "").strip()
        action = request.form.get("action", "").strip()
        searched = bool(order_id or phone)
        if order_id and phone:
            try:
                data = load_data()
                order = next(
                    (o for o in data["orders"]
                     if str(o.get("id", "")).lower() == order_id.lower()
                     and normalise_phone(o.get("phone", "")) == normalise_phone(phone)), None
                )
                if order and action == "cancel":
                    if order.get("status") not in ("Pending", "Confirmed"):
                        flash("This order can no longer be cancelled online.", "error")
                    else:
                        order["status"] = "Cancelled"
                        order["cancel_reason"] = "Customer requested cancellation"
                        order["updated_at"] = datetime.now().isoformat(timespec="seconds")
                        order.setdefault("status_history", []).append({
                            "status": "Cancelled", "at": order["updated_at"],
                            "note": "Customer requested cancellation"
                        })
                        save_data(data)
                        flash("Cancellation request saved.")
                elif order and action == "return":
                    if order.get("status") != "Delivered":
                        flash("Return requests are available after delivery.", "error")
                    else:
                        reason = request.form.get("reason", "").strip()
                        if not reason:
                            flash("Please enter a return reason.", "error")
                        else:
                            request_type = request.form.get("request_type", "Return Requested")
                            allowed_request_types = ("Return Requested", "Refund Requested", "Damaged", "Replacement Requested")
                            if request_type not in allowed_request_types:
                                request_type = "Return Requested"
                            order["status"] = request_type
                            order["return_status"] = request_type
                            order["return_reason"] = reason[:1000]
                            return_image_data = request.form.get("return_image_data", "").strip()
                            if return_image_data:
                                if len(return_image_data) > 850000 or not return_image_data.startswith("data:image/"):
                                    flash("Return photo is invalid or too large. Please choose a smaller image.", "error")
                                    return redirect(url_for("orders", order_id=order_id, phone=phone))
                                try:
                                    order["return_image_url"] = upload_drive_image(
                                        return_image_data, "returns", order_id,
                                        "return_evidence_" + order_id + ".jpg"
                                    )
                                except (ValueError, StoreError) as upload_error:
                                    logger.exception("Return evidence upload failed")
                                    flash("Return request was not saved because photo upload failed: " + str(upload_error), "error")
                                    return redirect(url_for("orders", order_id=order_id, phone=phone))
                            order["updated_at"] = datetime.now().isoformat(timespec="seconds")
                            order.setdefault("status_history", []).append({
                                "status": request_type, "at": order["updated_at"],
                                "note": reason[:300]
                            })
                            save_data(data)
                            flash("Your request has been submitted. The store will review it.")
                if action:
                    data = load_data()
                    order = next((o for o in data["orders"]
                                  if str(o.get("id", "")).lower() == order_id.lower()
                                  and normalise_phone(o.get("phone", "")) == normalise_phone(phone)), None)
            except StoreError as exc:
                logger.exception("Customer order lookup/action failed")
                flash("Could not load or update this order: " + str(exc), "error")
    if request.method == "GET" and order_id and phone:
        searched = True
        try:
            data = load_data()
            order = next((o for o in data.get("orders", [])
                          if str(o.get("id", "")).lower() == order_id.lower()
                          and normalise_phone(o.get("phone", "")) == normalise_phone(phone)), None)
        except StoreError as exc:
            logger.exception("Customer order link lookup failed")
            flash("Could not load this order: " + str(exc), "error")
    if data is None:
        try:
            data = load_data()
        except StoreError:
            data = dict(DEFAULT_DATA)
    settings = data.get("settings", {})
    slat, slng = settings.get("store_latitude", ""), settings.get("store_longitude", "")
    store_location = False
    map_bbox = ""
    map_center = ""
    customer_lat = customer_lng = store_lat = store_lng = ""
    if order and valid_coordinates(order.get("latitude"), order.get("longitude")) and valid_coordinates(slat, slng):
        lat1, lng1 = float(order["latitude"]), float(order["longitude"])
        lat2, lng2 = float(slat), float(slng)
        customer_lat, customer_lng = lat1, lng1
        store_lat, store_lng = lat2, lng2
        pad = max(abs(lat1-lat2), abs(lng1-lng2), 0.006) * 1.5
        map_bbox = f"{min(lng1,lng2)-pad},{min(lat1,lat2)-pad},{max(lng1,lng2)+pad},{max(lat1,lat2)+pad}"
        map_center = f"{(lat1+lat2)/2},{(lng1+lng2)/2}"
        store_location = True
    product_images = {str(p.get("id", "")): str(p.get("image", "") or "") for p in data.get("products", [])}
    def attach_order_item_images(target_order):
        if not isinstance(target_order, dict):
            return
        for line in target_order.get("items", []):
            if isinstance(line, dict):
                line["display_image"] = line.get("image") or product_images.get(str(line.get("id", "")), "")
    attach_order_item_images(order)
    customer_id = str(session.get("customer_id", ""))
    saved_phone = str(session.get("profile", {}).get("phone", "")).strip()
    customer_orders = [
        o for o in data.get("orders", [])
        if (customer_id and str(o.get("customer_id", "")) == customer_id)
        or (saved_phone and str(o.get("phone", "")).strip() == saved_phone)
    ]
    customer_orders.sort(key=lambda o: str(o.get("date", "")), reverse=True)
    customer_order_years = set()
    for customer_order in customer_orders:
        attach_order_item_images(customer_order)
        parsed_customer_date = _parse_order_datetime(customer_order.get("date") or customer_order.get("created_at"))
        customer_order["_filter_year"] = parsed_customer_date.year if parsed_customer_date else ""
        customer_order["_filter_month"] = parsed_customer_date.month if parsed_customer_date else ""
        if parsed_customer_date:
            customer_order_years.add(parsed_customer_date.year)
    customer_order_years = sorted(customer_order_years, reverse=True)
    customer_month_names = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
    tracking_steps = ["Pending", "Confirmed", "Processing", "Ready for Pickup",
                      "Out for Delivery", "Delivered"]
    return page("My Orders", ORDERS_CONTENT, order_id=order_id,
                phone=phone, order=order, searched=searched,
                customer_orders=customer_orders, customer_order_years=customer_order_years,
                customer_month_names=customer_month_names,
                tracking_steps=tracking_steps, store_location=store_location,
                map_bbox=map_bbox, map_center=map_center,
                customer_lat=customer_lat, customer_lng=customer_lng,
                store_lat=store_lat, store_lng=store_lng)


@app.route("/orders/reorder/<order_id>", methods=["POST"])
def reorder_order(order_id):
    """Add available items from a customer's own previous order back to cart."""
    try:
        data = load_data()
        customer_id = str(session.get("customer_id", ""))
        saved_phone = str(session.get("profile", {}).get("phone", "")).strip()
        order = next((o for o in data.get("orders", [])
                      if str(o.get("id", "")).lower() == str(order_id).lower()), None)
        owns_order = bool(order and (
            (customer_id and str(order.get("customer_id", "")) == customer_id)
            or (saved_phone and normalise_phone(order.get("phone", "")) == normalise_phone(saved_phone))
        ))
        if not owns_order:
            flash("This order is not linked to your customer profile.", "error")
            return redirect(url_for("orders"))

        cart = session.get("cart", {})
        added = 0
        unavailable = []
        for old_item in order.get("items", []):
            product = find_product(data, str(old_item.get("id", "")))
            if not product or not product.get("active", True):
                unavailable.append(str(old_item.get("name", "An item")))
                continue
            pid = str(product.get("id"))
            current = max(0, int(cart.get(pid, 0)))
            requested = max(1, int(old_item.get("quantity", 1)))
            available = max(0, int(product.get("stock", 0)) - current)
            quantity = min(requested, available)
            if quantity:
                cart[pid] = current + quantity
                added += quantity
            if quantity < requested:
                unavailable.append(str(product.get("name", "An item")))
        session["cart"] = cart
        if added:
            flash(f"{added} item(s) added to your cart. Review stock and prices before checkout.")
        else:
            flash("No items from this order are currently available.", "error")
        if unavailable:
            flash("Some items were unavailable or had limited stock: " + ", ".join(unavailable[:5]), "error")
        return redirect(url_for("cart"))
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Customer reorder failed")
        flash("Could not repeat this order: " + str(exc), "error")
        return redirect(url_for("orders"))


# ==========================================================
# CUSTOMER PRINTABLE ORDER INVOICE
# ==========================================================

INVOICE_CONTENT = r"""
<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Invoice {{ order.id }} | {{ settings.get("store_name", "Store") }}</title>
<style>
*{box-sizing:border-box}html,body{max-width:100%;overflow-x:hidden}body{font-family:Arial,sans-serif;background:#f4f7f4;color:#202a24;margin:0;padding:clamp(8px,2.5vw,24px)}
.invoice-paper{width:min(100%,820px);margin:clamp(8px,2vw,20px) auto;background:#fff;padding:clamp(14px,4vw,38px);border:1px solid #e2e9e3;border-radius:14px;overflow:hidden}
.top{display:flex;justify-content:space-between;gap:20px;flex-wrap:wrap;border-bottom:2px solid #176b45;padding-bottom:18px}.top>div{min-width:0;max-width:100%}.muted{color:#66736a;font-size:13px;line-height:1.6;overflow-wrap:anywhere}
.invoice-table{width:100%;border-collapse:collapse;margin:20px 0;table-layout:auto}.invoice-table th,.invoice-table td{padding:10px 7px;border-bottom:1px solid #e8ece8;text-align:left;font-size:13px;vertical-align:middle;overflow-wrap:anywhere}.invoice-table th:last-child,.invoice-table td:last-child{text-align:right}
.invoice-item{display:flex;align-items:center;gap:10px;min-width:0}.invoice-item img{width:56px;height:56px;flex:0 0 56px;object-fit:contain;object-position:center;border:1px solid #e8ece8;border-radius:9px;background:#fff;padding:3px}.invoice-item-name{min-width:0;overflow-wrap:anywhere}.invoice-brand-wrap{width:112px;height:70px;display:flex;align-items:center;justify-content:flex-start;overflow:hidden;margin:0 0 8px}.invoice-brand-logo{display:block;max-width:104px;max-height:64px;width:auto;height:auto;object-fit:contain;object-position:left center;padding:3px;background:#fff;border:1px solid #edf1ed;border-radius:8px}
.total{text-align:right;font-size:20px;font-weight:bold}.print{background:#176b45;color:white;border:0;border-radius:9px;padding:12px 18px;font-weight:bold;cursor:pointer}
@media(max-width:560px){.top{gap:12px}.invoice-brand-wrap{width:94px;height:60px}.invoice-brand-logo{max-width:90px;max-height:56px}.invoice-item img{width:44px;height:44px;flex-basis:44px}.invoice-table th,.invoice-table td{padding:8px 4px;font-size:11px}.invoice-table{margin:14px 0}}
@page{size:auto;margin:0}
@media print{html,body{background:#fff!important;padding:0!important;margin:0!important;overflow:visible!important}.invoice-paper{width:100%;max-width:none;margin:0;border:0;border-radius:0;padding:12mm;box-shadow:none}.invoice-brand-logo{max-width:96px;max-height:60px}.invoice-brand-wrap{width:104px;height:66px}.invoice-item img{width:46px;height:46px;flex-basis:46px;-webkit-print-color-adjust:exact;print-color-adjust:exact}.print{display:none!important}a[href]::after{content:none!important}a{color:inherit;text-decoration:none}}
</style></head><body><main class="invoice-paper">
<div class="top"><div>{% if settings.get('store_logo_image') %}<div class="invoice-brand-wrap"><img class="invoice-brand-logo" src="{{ settings.get('store_logo_image')|image_src('240') }}" alt="Store logo" loading="eager" decoding="async"></div>{% endif %}<h1 style="margin:0;color:#176b45">{{ settings.get("store_name", "Store") }}</h1><p class="muted">{{ settings.get('store_address','') }}</p><div class="invoice-store-contact">{% if settings.get('store_phone') %}Phone: {{ settings.store_phone }}{% endif %}{% if settings.get('store_email') %}<br>Email: {{ settings.store_email }}{% endif %}{% if settings.get('store_hours') %}<br>{{ settings.store_hours }}{% endif %}{% if order.get('invoice_details',{}).get('gstin') or settings.get('invoice_gstin') %}<br><strong>GSTIN:</strong> {{ order.get('invoice_details',{}).get('gstin') or settings.get('invoice_gstin') }}{% endif %}</div>{% set bank = order.get('invoice_details',{}) %}{% if bank.get('bank_name') or settings.get('invoice_bank_name') or bank.get('bank_account') or settings.get('invoice_bank_account') %}<div class="muted" style="margin-top:10px"><strong>Bank Details</strong><br>{{ bank.get('bank_name') or settings.get('invoice_bank_name','') }}{% if bank.get('bank_account') or settings.get('invoice_bank_account') %}<br>A/C: {{ bank.get('bank_account') or settings.get('invoice_bank_account') }}{% endif %}{% if bank.get('bank_ifsc') or settings.get('invoice_bank_ifsc') %}<br>IFSC: {{ bank.get('bank_ifsc') or settings.get('invoice_bank_ifsc') }}{% endif %}{% if bank.get('bank_branch') or settings.get('invoice_bank_branch') %}<br>Branch: {{ bank.get('bank_branch') or settings.get('invoice_bank_branch') }}{% endif %}</div>{% endif %}</div><div><h2 style="margin:0">INVOICE</h2><p class="muted">Invoice No.: <b>{{ invoice_number }}</b><br>Invoice Date: {{ invoice_date }}<br>Order ID: {{ order.id }}<br>Status: {{ order.get('status','Pending') }}</p></div></div>
<h3>Bill To</h3><p class="muted"><b>{{ order.get('customer_name','Customer') }}</b><br>{{ order.get('phone','') }}<br>{{ order.get('email','') }}<br>{{ order.get('address','') }}</p>
<table class="invoice-table"><thead><tr><th>Product</th><th>Qty</th><th>Unit Price</th><th>Amount</th></tr></thead><tbody>{% for item in order.get('items',[]) %}<tr><td><div class="invoice-item">{% set item_image = item.get('display_image') or item.get('image') %}{% if item_image %}<img src="{{ item_image|image_src('240') }}" alt="{{ item.get('name','Product') }}" loading="eager" decoding="async">{% endif %}<span class="invoice-item-name">{{ item.get('name','Product') }}</span></div></td><td>{{ item.get('quantity',0) }}</td><td>{{ item.get('price',0)|money }}</td><td>{{ ((item.get('price',0)|float) * (item.get('quantity',0)|int))|money }}</td></tr>{% endfor %}</tbody></table>
<p class="muted">Payment method: {{ order.get('payment_method','—') }}<br>Payment status: {{ order.get('payment_status','—') }}</p>
{% if invoice_adjustments %}<div style="margin:18px 0"><h3>Additional Invoice Details</h3><table class="invoice-table"><tbody>{% for f in invoice_adjustments %}<tr><td>{{ f.label }}</td><td>{% if f.type == 'amount' %}{{ f.value|float|money }}{% elif f.type == 'percentage' %}{{ f.value }}%{% else %}{{ f.value }}{% endif %}</td>{% if f.calculation != 'display' %}<td>{{ '+' if f.calculation.startswith('add_') else '−' }} {{ f.amount|money }}</td>{% endif %}</tr>{% endfor %}</tbody></table></div>{% endif %}
<p class="total">Grand Total: {{ invoice_total|money }}</p><p class="muted" style="text-align:center;margin-top:40px">Thank you for shopping with {{ settings.get("store_name", "our store") }}.</p><div style="text-align:center"><button class="print" onclick="window.print()">Print / Save as PDF</button></div></main></body></html>
"""

@app.route("/invoice/<order_id>")
def order_invoice(order_id):
    phone = request.args.get("phone", "").strip()
    if not phone:
        return "Order ID and phone verification are required.", 400
    try:
        data = load_data()
    except StoreError as exc:
        logger.exception("Invoice lookup failed")
        return "Invoice is temporarily unavailable. Please try again.", 503
    order = next((o for o in data.get("orders", [])
                  if str(o.get("id", "")).lower() == str(order_id).lower()
                  and normalise_phone(o.get("phone", "")) == normalise_phone(phone)), None)
    if not order:
        return "No matching order found. Check the order ID and phone number.", 404
    product_images = {str(product.get("id", "")): str(product.get("image", "") or "") for product in data.get("products", [])}
    for line in order.get("items", []):
        if isinstance(line, dict):
            line["display_image"] = line.get("image") or product_images.get(str(line.get("id", "")), "")
    settings = data.get("settings", {})
    invoice_adjustments, invoice_total = calculate_invoice_adjustments(order, settings)
    field_values = order.get("invoice_fields", {}) if isinstance(order.get("invoice_fields", {}), dict) else {}
    invoice_number = str(order.get("id", ""))
    invoice_date = str(order.get("date", ""))[:10]
    for field in settings.get("invoice_fields", []):
        label = re.sub(r"[^a-z0-9]+", "", str(field.get("label", "")).casefold())
        value = str(field_values.get(str(field.get("id", "")), "")).strip()
        if not value:
            continue
        if label in {"invoicenumber", "invoiceno", "billnumber"}:
            invoice_number = value
        elif label in {"invoicedate", "billdate"}:
            invoice_date = value
    invoice_number = str(order.get("invoice_number") or invoice_number)
    invoice_date = str(order.get("invoice_date") or invoice_date)
    return render_template_string(INVOICE_CONTENT, order=order, settings=settings,
                                  invoice_adjustments=invoice_adjustments, invoice_total=invoice_total,
                                  invoice_number=invoice_number, invoice_date=invoice_date)


# ==========================================================
# FLEXIBLE INVOICE FIELD BUILDER
# ==========================================================

INVOICE_FIELDS_CONTENT = r"""
<div class="section-head"><div><h2>Invoice Builder</h2><p>Add your own invoice fields. Existing invoices remain unchanged until you configure fields.</p></div><a class="btn btn-outline" href="{{ url_for('admin_orders') }}">← Orders</a></div>
<div class="card" style="max-width:900px;margin-bottom:18px"><h3>Add a custom invoice field</h3>
<form method="post" class="form-grid"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<div class="field"><label>Field label</label><input name="label" required maxlength="60" placeholder="e.g. GSTIN, Invoice Date, CGST"></div>
<div class="field"><label>Field type</label><select name="field_type"><option value="text">Text</option><option value="date">Date</option><option value="number">Number</option><option value="percentage">Percentage (%)</option><option value="amount">Amount (₹)</option></select></div>
<div class="field"><label>Calculation</label><select name="calculation"><option value="display">Display only</option><option value="add_percent">Add % on order subtotal</option><option value="subtract_percent">Discount % on order subtotal</option><option value="add_amount">Add fixed amount</option><option value="subtract_amount">Subtract fixed amount</option></select><small class="muted-note">Use calculations only for numeric, percentage or amount fields. Text/date fields are informational.</small></div>
<div class="field" style="align-self:end"><button class="btn">＋ Add Field</button></div></form></div>
<div class="card"><h3>Invoice fields</h3><div class="table-wrap"><table><thead><tr><th>Label</th><th>Type</th><th>Calculation</th><th>Action</th></tr></thead><tbody>
{% for f in fields %}<tr><td><strong>{{ f.get('label','') }}</strong></td><td>{{ f.get('type','text') }}</td><td>{{ f.get('calculation','display')|replace('_',' ')|title }}</td><td><form method="post" action="{{ url_for('admin_delete_invoice_field', field_id=f.get('id')) }}" data-confirm="Delete this invoice field? Existing saved invoice values will be retained but no longer displayed."><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete</button></form></td></tr>
{% else %}<tr><td colspan="4">No custom fields configured. Your current invoice format remains the default.</td></tr>{% endfor %}</tbody></table></div></div>
"""

INVOICE_VALUES_CONTENT = r"""
<style>
.invoice-edit-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}.invoice-edit-items{width:100%;border-collapse:collapse}.invoice-edit-items th,.invoice-edit-items td{padding:8px;border-bottom:1px solid var(--border);vertical-align:middle}.invoice-edit-items input{min-width:65px;width:100%;padding:8px;border:1px solid var(--border);border-radius:8px}.invoice-edit-items .item-name-input{min-width:150px}.invoice-edit-total{font-size:19px;font-weight:800;text-align:right;margin-top:14px}.invoice-edit-section{margin:18px 0}.invoice-edit-section h3{margin-bottom:10px}@media(max-width:700px){.invoice-edit-grid{grid-template-columns:1fr}.invoice-edit-items{min-width:650px}}
</style>
<div class="section-head"><div><h2>Edit Complete Invoice · {{ order.get('id') }}</h2><p>Update customer details, bill number/date, products, quantities, prices and payment information. Stock is adjusted safely when product quantities change.</p></div><div class="admin-actions"><a class="btn btn-outline" target="_blank" rel="noopener" href="{{ url_for('order_invoice', order_id=order.get('id'), phone=order.get('phone','')) }}">Preview Bill ↗</a><a class="btn btn-outline" href="{{ url_for('admin_orders') }}">← Orders</a></div></div>
<form method="post" id="completeInvoiceEditor"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<div class="card invoice-edit-section"><h3>Customer & Invoice Information</h3><div class="invoice-edit-grid">
<div class="field"><label>Customer Name</label><input name="customer_name" maxlength="100" required value="{{ order.get('customer_name','') }}"></div>
<div class="field"><label>Mobile Number</label><input name="phone" required pattern="[0-9+() -]{10,18}" value="{{ order.get('phone','') }}"></div>
<div class="field"><label>Email</label><input name="email" type="email" value="{{ order.get('email','') }}"></div>
<div class="field"><label>Invoice Number</label><input name="invoice_number" maxlength="80" value="{{ order.get('invoice_number',order.get('id','')) }}"></div>
<div class="field"><label>Invoice Date</label><input name="invoice_date" type="date" value="{{ order.get('invoice_date',order.get('date','')[:10]) }}"></div>
<div class="field"><label>Payment Method</label><select name="payment_method"><option value="Cash on Delivery" {% if order.get('payment_method')=='Cash on Delivery' %}selected{% endif %}>Cash on Delivery</option><option value="Online Payment" {% if order.get('payment_method')=='Online Payment' %}selected{% endif %}>Online Payment</option><option value="UPI" {% if order.get('payment_method')=='UPI' %}selected{% endif %}>UPI</option><option value="Cash" {% if order.get('payment_method')=='Cash' %}selected{% endif %}>Cash</option></select></div>
<div class="field"><label>Payment Status</label><select name="payment_status">{% for st in ['Pending','Paid','Failed','Refunded','Cash on Delivery'] %}<option value="{{ st }}" {% if order.get('payment_status','Pending')==st %}selected{% endif %}>{{ st }}</option>{% endfor %}</select></div>
<div class="field"><label>Order Status</label><select name="status">{% for st in statuses %}<option value="{{ st }}" {% if order.get('status','Pending')==st %}selected{% endif %}>{{ st }}</option>{% endfor %}</select><small class="muted-note">Delivery status changes are added to order history and delivery earnings.</small></div>
<div class="field"><label>Delivery Slot / Note</label><input name="delivery_slot" maxlength="100" value="{{ order.get('delivery_slot','') }}"></div>
</div><h3 style="margin-top:12px">Invoice Tax & Bank Details · This Bill Only</h3><div class="invoice-edit-grid">
<div class="field"><label>GSTIN Override</label><input name="invoice_gstin" maxlength="20" value="{{ order.get('invoice_details',{}).get('gstin', settings.get('invoice_gstin','')) }}"></div>
<div class="field"><label>Bank Name</label><input name="invoice_bank_name" maxlength="100" value="{{ order.get('invoice_details',{}).get('bank_name', settings.get('invoice_bank_name','')) }}"></div>
<div class="field"><label>Bank Account Number</label><input name="invoice_bank_account" maxlength="40" value="{{ order.get('invoice_details',{}).get('bank_account', settings.get('invoice_bank_account','')) }}"></div>
<div class="field"><label>IFSC Code</label><input name="invoice_bank_ifsc" maxlength="20" value="{{ order.get('invoice_details',{}).get('bank_ifsc', settings.get('invoice_bank_ifsc','')) }}"></div>
<div class="field"><label>Bank Branch</label><input name="invoice_bank_branch" maxlength="100" value="{{ order.get('invoice_details',{}).get('bank_branch', settings.get('invoice_bank_branch','')) }}"></div>
</div><div class="field"><label>Billing / Delivery Address</label><textarea name="address" rows="3" maxlength="500">{{ order.get('address','') }}</textarea></div></div>
<div class="card invoice-edit-section"><div class="section-head"><div><h3>Products & Bill Amount</h3><p class="muted-note">Edit product name, quantity and unit price. Removing a product restores its reserved stock. Adding a manual line does not change stock.</p></div><button class="btn btn-small btn-outline" type="button" id="addInvoiceLine">＋ Add Line</button></div>
<div class="table-wrap"><table class="invoice-edit-items"><thead><tr><th>Product / Description</th><th>Qty</th><th>Unit Price (₹)</th><th>Line Total</th><th>Remove</th></tr></thead><tbody id="invoiceEditItems">
{% for item in order.get('items',[]) %}<tr><td><input class="item-name-input" name="item_name" required maxlength="140" value="{{ item.get('name','') }}"><input type="hidden" name="item_id" value="{{ item.get('id','') }}"><input type="hidden" name="item_image" value="{{ item.get('image','') }}"></td><td><input class="invoice-line-qty" name="item_quantity" type="number" min="1" max="10000" step="1" required value="{{ item.get('quantity',1) }}"></td><td><input class="invoice-line-price" name="item_price" type="number" min="0" max="100000000" step="0.01" required value="{{ item.get('price',0) }}"></td><td class="invoice-line-total">₹0.00</td><td><button class="btn btn-small btn-danger invoice-remove-line" type="button">×</button></td></tr>{% endfor %}
</tbody></table></div><div class="invoice-edit-total">Items Total: <span id="invoiceItemsTotal">₹0.00</span></div><p class="muted-note">Grand Total is recalculated from the edited item quantities and prices. Configured Invoice Builder adjustments are applied when the bill is displayed.</p></div>
{% if fields %}<div class="card invoice-edit-section"><h3>Additional Invoice Fields</h3><div class="invoice-edit-grid">{% for f in fields %}<div class="field"><label>{{ f.get('label') }}{% if f.get('calculation') != 'display' %} · {{ f.get('calculation')|replace('_',' ')|title }}{% endif %}</label><input name="field_{{ f.get('id') }}" value="{{ values.get(f.get('id',''),'') }}" type="{{ 'date' if f.get('type') == 'date' else 'number' if f.get('type') in ['number','percentage','amount'] else 'text' }}" {% if f.get('type') in ['number','percentage','amount'] %}step="0.01" min="0"{% endif %} maxlength="160"></div>{% endfor %}</div></div>{% endif %}
<div class="admin-actions" style="justify-content:flex-end;margin:18px 0"><a class="btn btn-outline" href="{{ url_for('admin_orders') }}">Cancel</a><button class="btn" id="saveCompleteInvoice">Save Complete Invoice</button></div>
</form>
<script>
(function(){const body=document.getElementById('invoiceEditItems'),total=document.getElementById('invoiceItemsTotal');if(!body||!total)return;const money=n=>'₹'+Number(n||0).toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2});
function recalc(){let sum=0;body.querySelectorAll('tr').forEach(row=>{const q=Math.max(0,Number(row.querySelector('.invoice-line-qty')?.value||0)),p=Math.max(0,Number(row.querySelector('.invoice-line-price')?.value||0)),v=q*p;sum+=v;row.querySelector('.invoice-line-total').textContent=money(v);});total.textContent=money(sum);}
body.addEventListener('input',e=>{if(e.target.matches('.invoice-line-qty,.invoice-line-price'))recalc();});body.addEventListener('click',e=>{const b=e.target.closest('.invoice-remove-line');if(b){b.closest('tr').remove();recalc();}});
document.getElementById('addInvoiceLine').addEventListener('click',()=>{const row=document.createElement('tr');row.innerHTML='<td><input class="item-name-input" name="item_name" required maxlength="140" placeholder="Product / service description"><input type="hidden" name="item_id" value=""><input type="hidden" name="item_image" value=""></td><td><input class="invoice-line-qty" name="item_quantity" type="number" min="1" max="10000" step="1" required value="1"></td><td><input class="invoice-line-price" name="item_price" type="number" min="0" max="100000000" step="0.01" required value="0"></td><td class="invoice-line-total">₹0.00</td><td><button class="btn btn-small btn-danger invoice-remove-line" type="button">×</button></td>';body.appendChild(row);recalc();row.querySelector('.item-name-input').focus();});recalc();
})();
</script>
"""

@app.route("/admin/invoice-fields", methods=["GET", "POST"])
@admin_required
def admin_invoice_fields():
    try:
        data = load_data()
        settings = data.setdefault("settings", {})
        fields = settings.setdefault("invoice_fields", [])
        if request.method == "POST":
            label = request.form.get("label", "").strip()
            field_type = request.form.get("field_type", "text")
            calculation = request.form.get("calculation", "display")
            if not label or len(label) > 60:
                flash("Enter a field label up to 60 characters.", "error")
            elif field_type not in {"text", "date", "number", "percentage", "amount"}:
                flash("Invalid invoice field type.", "error")
            elif calculation not in {"display", "add_percent", "subtract_percent", "add_amount", "subtract_amount"}:
                flash("Invalid calculation option.", "error")
            elif field_type in {"text", "date"} and calculation != "display":
                flash("Text and date fields must use Display only calculation.", "error")
            else:
                fields.append({"id": uuid.uuid4().hex, "label": label, "type": field_type, "calculation": calculation})
                settings["invoice_fields"] = fields[-40:]
                save_data(data)
                flash("Invoice field added.")
                return redirect(url_for("admin_invoice_fields"))
        return admin_page("Invoice Builder", INVOICE_FIELDS_CONTENT, fields=fields)
    except StoreError as exc:
        logger.exception("Invoice field configuration failed")
        flash("Could not save invoice fields: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))

@app.route("/admin/invoice-fields/delete/<field_id>", methods=["POST"])
@admin_required
def admin_delete_invoice_field(field_id):
    try:
        data = load_data()
        fields = data.setdefault("settings", {}).setdefault("invoice_fields", [])
        target = next((f for f in fields if str(f.get("id")) == str(field_id)), None)
        if target:
            _trash_record(data, "settings.invoice_fields", target, "id", target.get("label", "Invoice field"))
            data["settings"]["invoice_fields"] = [f for f in fields if str(f.get("id")) != str(field_id)]
            save_data(data)
            flash("Invoice field moved to Trash. Existing invoice values remain stored.")
        else:
            flash("Invoice field not found.", "error")
    except StoreError as exc:
        logger.exception("Invoice field deletion failed")
        flash("Could not delete invoice field: " + str(exc), "error")
    return redirect(url_for("admin_invoice_fields"))

@app.route("/admin/orders/invoice/<order_id>", methods=["GET", "POST"])
@admin_required
def admin_edit_invoice_values(order_id):
    try:
        data = load_data()
        order = next((o for o in data.get("orders", []) if str(o.get("id")) == str(order_id)), None)
        if not order:
            flash("Order not found.", "error")
            return redirect(url_for("admin_orders"))
        settings = data.setdefault("settings", {})
        fields = settings.get("invoice_fields", []) if isinstance(settings.get("invoice_fields", []), list) else []
        if request.method == "POST":
            customer_name = request.form.get("customer_name", "").strip()
            phone = request.form.get("phone", "").strip()
            email = request.form.get("email", "").strip()
            occupation = request.form.get("occupation", "").strip()[:80]
            company_name = request.form.get("company_name", "").strip()[:100]
            preferred_contact = request.form.get("preferred_contact", "").strip()[:30]
            address = request.form.get("address", "").strip()
            invoice_number = request.form.get("invoice_number", "").strip()
            invoice_date = request.form.get("invoice_date", "").strip()
            payment_method = request.form.get("payment_method", "").strip()
            payment_status = request.form.get("payment_status", "").strip()
            order_status = request.form.get("status", order.get("status", "Pending")).strip()
            if not customer_name or not re.fullmatch(r"[0-9+() -]{10,18}", phone):
                raise ValueError("Enter a customer name and a valid mobile number.")
            if email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
                raise ValueError("Enter a valid customer email address.")
            if not invoice_number or len(invoice_number) > 80:
                raise ValueError("Enter a valid invoice number (up to 80 characters).")
            if invoice_date:
                try:
                    datetime.strptime(invoice_date, "%Y-%m-%d")
                except ValueError:
                    raise ValueError("Enter a valid invoice date.")
            if payment_method not in {"Cash on Delivery", "Online Payment", "UPI", "Cash"}:
                raise ValueError("Select a valid payment method.")
            if payment_status not in {"Pending", "Paid", "Failed", "Refunded", "Cash on Delivery"}:
                raise ValueError("Select a valid payment status.")
            if order_status not in ORDER_STATUSES:
                raise ValueError("Select a valid order status.")

            names = request.form.getlist("item_name")
            ids = request.form.getlist("item_id")
            images = request.form.getlist("item_image")
            quantities = request.form.getlist("item_quantity")
            prices = request.form.getlist("item_price")
            if not names or not (len(names) == len(ids) == len(images) == len(quantities) == len(prices)):
                raise ValueError("At least one complete invoice line is required.")
            old_items = order.get("items", []) if isinstance(order.get("items", []), list) else []
            new_items = []
            new_total = 0.0
            stock_deltas = {}
            for old_item in old_items:
                if isinstance(old_item, dict) and old_item.get("id"):
                    stock_deltas[str(old_item.get("id"))] = stock_deltas.get(str(old_item.get("id")), 0) + max(0, int(old_item.get("quantity", 0) or 0))

            for index, (name, item_id, image, raw_qty, raw_price) in enumerate(zip(names, ids, images, quantities, prices)):
                name = name.strip()
                if not name or len(name) > 140:
                    raise ValueError("Every invoice line needs a product/description (maximum 140 characters).")
                try:
                    qty = int(raw_qty)
                    price = float(raw_price)
                except (TypeError, ValueError):
                    raise ValueError("Enter valid quantity and unit price for every invoice line.")
                if qty < 1 or qty > 10000 or price < 0 or price > 100000000:
                    raise ValueError("Quantity or price is outside the allowed range.")
                item_id = str(item_id or "").strip()
                if item_id:
                    stock_deltas[item_id] = stock_deltas.get(item_id, 0) - qty
                line = {"id": item_id, "name": name, "quantity": qty, "price": round(price, 2)}
                if image:
                    line["image"] = image
                elif item_id:
                    linked_product = find_product(data, item_id)
                    if linked_product and linked_product.get("image"):
                        line["image"] = str(linked_product.get("image"))
                new_items.append(line)
                new_total += qty * price

            # Reconcile stock atomically with the invoice save. Existing product quantities
            # are restored/reduced by their net delta; manual invoice lines have no stock ID.
            for pid, delta in stock_deltas.items():
                product = find_product(data, pid)
                if not product or not delta:
                    continue
                current_stock = max(0, int(product.get("stock", 0) or 0))
                if delta < 0 and current_stock < abs(delta):
                    raise ValueError("Not enough stock for " + str(product.get("name", "a product")) + ". Available stock: " + str(current_stock) + ".")
            for pid, delta in stock_deltas.items():
                product = find_product(data, pid)
                if product and delta:
                    product["stock"] = max(0, int(product.get("stock", 0) or 0) + delta)

            previous_status = str(order.get("status", "Pending"))
            changed_at = india_now().isoformat(timespec="seconds")
            if order_status == "Out for Delivery" and not order.get("delivery_person_id"):
                if not assign_delivery_person(data, order):
                    raise ValueError("No active delivery partner is available. Add or activate a delivery partner first.")
            order["status"] = order_status
            if order_status != previous_status:
                history_note = "Updated from complete invoice editor"
                if order_status == "Out for Delivery" and order.get("delivery_person_name"):
                    history_note += " · Assigned to " + str(order.get("delivery_person_name"))
                order.setdefault("status_history", []).append({"status": order_status, "at": changed_at, "note": history_note})
            if order_status == "Delivered" and previous_status != "Delivered" and order.get("delivery_person_id"):
                ledger = data.setdefault("delivery_ledger", [])
                if not any(str(row.get("order_id")) == str(order_id) for row in ledger):
                    partner = next((person for person in data.get("delivery_persons", []) if str(person.get("id")) == str(order.get("delivery_person_id"))), {})
                    try:
                        per_delivery = max(0.0, float(partner.get("per_delivery_rate", 0) or 0))
                    except (TypeError, ValueError):
                        per_delivery = 0.0
                    delivered_at = india_now()
                    ledger.append({"id": uuid.uuid4().hex, "order_id": str(order_id), "person_id": str(order.get("delivery_person_id")), "person_name": str(order.get("delivery_person_name", "")), "amount": per_delivery, "year": delivered_at.year, "month": delivered_at.month, "delivered_at": delivered_at.isoformat(timespec="seconds")})
            if order_status == "Refunded":
                payment_status = "Refunded"
            if order_status == "Cancelled":
                order.setdefault("cancel_reason", "Cancelled by store")
            order.update({
                "customer_name": customer_name, "phone": phone, "email": email,
                "address": address, "invoice_number": invoice_number,
                "invoice_date": invoice_date or str(order.get("date", ""))[:10],
                "invoice_details": {
                    "gstin": request.form.get("invoice_gstin", "").strip().upper(),
                    "bank_name": request.form.get("invoice_bank_name", "").strip(),
                    "bank_account": request.form.get("invoice_bank_account", "").strip(),
                    "bank_ifsc": request.form.get("invoice_bank_ifsc", "").strip().upper(),
                    "bank_branch": request.form.get("invoice_bank_branch", "").strip(),
                },
                "payment_method": payment_method, "payment_status": payment_status,
                "delivery_slot": request.form.get("delivery_slot", "").strip()[:100],
                "items": new_items, "total": round(new_total, 2),
                "invoice_updated_at": india_now().isoformat(timespec="seconds")
            })
            values = dict(order.get("invoice_fields", {})) if isinstance(order.get("invoice_fields", {}), dict) else {}
            for field in fields:
                fid = str(field.get("id", ""))
                value = request.form.get("field_" + fid, "").strip()
                if field.get("type") in {"number", "percentage", "amount"} and value:
                    try:
                        number = float(value)
                        if number < 0 or number > 1000000000:
                            raise ValueError
                        value = str(number)
                    except ValueError:
                        raise ValueError("Enter a valid non-negative number for " + str(field.get("label", "field")) + ".")
                values[fid] = value[:160]
            order["invoice_fields"] = values
            order["updated_at"] = india_now().isoformat(timespec="seconds")
            for payment in data.get("payments", []):
                if str(payment.get("order_id", "")) == str(order_id):
                    payment["amount"] = round(new_total, 2)
                    payment["method"] = payment_method
                    payment["status"] = payment_status
            save_data(data)
            flash("Complete invoice updated. Product stock and payment records were reconciled.")
            return redirect(url_for("admin_edit_invoice_values", order_id=order_id))

        return admin_page("Edit Complete Invoice", INVOICE_VALUES_CONTENT, order=order, settings=settings,
                          fields=fields, values=order.get("invoice_fields", {}), statuses=ORDER_STATUSES)
    except (StoreError, ValueError) as exc:
        logger.exception("Complete invoice edit failed")
        flash("Could not update invoice: " + str(exc), "error")
        return redirect(url_for("admin_edit_invoice_values", order_id=order_id))


def calculate_invoice_adjustments(order, settings):
    fields = settings.get("invoice_fields", []) if isinstance(settings, dict) else []
    values = order.get("invoice_fields", {}) if isinstance(order, dict) else {}
    base = max(0.0, float(order.get("total", 0) or 0))
    adjustments = []
    grand_total = base
    for field in fields:
        fid = str(field.get("id", ""))
        raw = values.get(fid, "")
        if raw in (None, ""):
            continue
        kind = field.get("type", "text")
        calc = field.get("calculation", "display")
        amount = 0.0
        if kind in {"number", "percentage", "amount"}:
            try:
                number = float(raw)
            except (TypeError, ValueError):
                number = 0.0
            if calc in {"add_percent", "subtract_percent"}:
                amount = round(base * number / 100.0, 2)
            elif calc in {"add_amount", "subtract_amount"}:
                amount = round(number, 2)
            if calc.startswith("add_"):
                grand_total += amount
            elif calc.startswith("subtract_"):
                grand_total -= amount
        adjustments.append({"label": field.get("label", ""), "value": raw, "type": kind, "calculation": calc, "amount": amount})
    return adjustments, round(max(0.0, grand_total), 2)


# ==========================================================
# ADMIN LOGIN
# ==========================================================

LOGIN_CONTENT = r"""
<div class="login-wrap">
    <div class="card">
        <div class="login-brand">
            <div class="brand-mark" style="margin:auto">{{ brand_name[:2]|upper }}</div>
            <h2>{{ store_name }}</h2>
            <p style="color:var(--muted)">Administration Portal</p>
        </div>
        <form method="post">
            <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
            <div class="field">
                <label>Admin Username</label>
                <input name="username" autocomplete="username" required>
            </div>
            <div class="field">
                <label>Password</label>
                <input type="password" name="password"
                       autocomplete="current-password" required>
            </div>
            <button class="btn" style="width:100%">Sign In →</button>
        </form>
    </div>
</div>
"""


@app.route("/satan", methods=["GET", "POST"])
@app.route("/satanx", methods=["GET", "POST"])  # legacy admin URL kept working
def admin_login():
    if session.get("admin_logged_in"):
        return redirect(url_for("admin_dashboard"))

    if request.method == "POST":
        username = request.form.get("username", "")
        password = request.form.get("password", "")

        user_ok = hmac.compare_digest(username, ADMIN_USERNAME)
        pass_ok = _verify_owner_password(password)

        if user_ok and pass_ok:
            session.clear()
            session["admin_logged_in"] = True
            session["admin_role"] = "owner"
            session["csrf_token"] = secrets.token_hex(32)
            return redirect(url_for("admin_dashboard"))

        # Staff accounts are stored as salted PBKDF2 hashes in the existing
        # Google Apps Script JSON database; plain-text passwords are never saved.
        try:
            db = load_data()
            staff = next((a for a in db.get("staff_accounts", [])
                          if str(a.get("username", "")).casefold() == username.casefold()
                          and a.get("active", True)), None)
            if staff and verify_customer_password(password, staff):
                session.clear()
                session["admin_logged_in"] = True
                session["admin_role"] = "staff"
                session["admin_staff_id"] = str(staff.get("id", ""))
                session["admin_staff_auth_version"] = str(staff.get("auth_version", ""))
                session["admin_permissions"] = list(staff.get("permissions", []))
                session["admin_username"] = str(staff.get("username", username))
                session["admin_session_log_id"] = uuid.uuid4().hex
                session["admin_login_at"] = india_now().isoformat(timespec="seconds")
                session["csrf_token"] = secrets.token_hex(32)
                try:
                    db.setdefault("staff_activity_logs", []).append({
                        "id": uuid.uuid4().hex, "session_id": session["admin_session_log_id"],
                        "staff_id": str(staff.get("id", "")), "username": str(staff.get("username", username)),
                        "action": "Staff login", "detail": "Successful sign-in",
                        "at": session["admin_login_at"], "last_seen_at": session["admin_login_at"],
                        **_staff_device_summary(request.headers.get("User-Agent", ""))
                    })
                    db["staff_activity_logs"] = db["staff_activity_logs"][-2000:]
                    save_data(db)
                except StoreError:
                    logger.exception("Staff login audit record could not be saved")
                return redirect(url_for(_staff_landing_endpoint()))
        except StoreError:
            logger.exception("Staff login database check failed")
        flash("Incorrect username or password, or account is inactive.", "error")

    return page("Admin Login", LOGIN_CONTENT, admin=True)


@app.route("/admin/logout")
def admin_logout():
    if session.get("admin_role") == "staff":
        try:
            data = load_data()
            now = india_now()
            sid = str(session.get("admin_session_log_id", ""))
            login_at = str(session.get("admin_login_at", ""))
            duration = None
            try:
                start = datetime.fromisoformat(login_at)
                if start.tzinfo is None:
                    start = start.replace(tzinfo=ZoneInfo("Asia/Kolkata"))
                duration = max(0, int((now - start).total_seconds()))
            except (TypeError, ValueError):
                pass
            for log in reversed(data.get("staff_activity_logs", [])):
                if str(log.get("session_id", "")) == sid and log.get("action") == "Staff login":
                    log["logout_at"] = now.isoformat(timespec="seconds")
                    log["last_seen_at"] = log["logout_at"]
                    if duration is not None:
                        log["duration_seconds"] = duration
                    break
            data.setdefault("staff_activity_logs", []).append({
                "id": uuid.uuid4().hex, "session_id": sid,
                "staff_id": str(session.get("admin_staff_id", "")),
                "username": str(session.get("admin_username", "Staff")),
                "action": "Staff logout", "detail": "Explicit sign-out",
                "at": now.isoformat(timespec="seconds"), "last_seen_at": now.isoformat(timespec="seconds"),
                "duration_seconds": duration,
                **_staff_device_summary(request.headers.get("User-Agent", ""))
            })
            data["staff_activity_logs"] = data["staff_activity_logs"][-2000:]
            save_data(data)
        except StoreError:
            logger.exception("Staff logout audit record could not be saved")
    session.clear()
    flash("You have been logged out.")
    return redirect(url_for("admin_login"))


# ==========================================================
# ADMIN SIDEBAR AND DASHBOARD
# ==========================================================

ADMIN_SHELL = r"""
<div class="admin-layout">
    <aside class="sidebar">
        <div style="font-weight:850;padding:10px 12px 16px">
            {{ store_name }} ADMIN PANEL
        </div>
        <div class="sidebar-links">
            {% if admin_can("dashboard") %}<a href="{{ url_for('admin_dashboard') }}">▦ Dashboard</a>{% endif %}
            {% if admin_can("products") %}<a href="{{ url_for('admin_products') }}">▣ Products</a>{% endif %}
            {% if admin_can("categories") %}<a href="{{ url_for('admin_categories') }}">▧ Categories</a>{% endif %}
            {% if admin_can("orders") %}<a href="{{ url_for('admin_orders') }}">▤ Orders</a>{% endif %}
            {% if admin_can("delivery_team") %}<a href="{{ url_for('admin_delivery_team') }}">🚚 Delivery Team</a>{% endif %}
            {% if admin_can("returns") %}<a href="{{ url_for('admin_returns') }}">↩ Returns / Refunds</a>{% endif %}
            {% if admin_can("inventory") %}<a href="{{ url_for('admin_inventory') }}">▥ Inventory</a>{% endif %}
            {% if admin_can("payments") %}<a href="{{ url_for('admin_payments') }}">₹ Payments</a>{% endif %}
            {% if admin_can("reports") %}<a href="{{ url_for('admin_reports') }}">▧ Reports</a>{% endif %}
            {% if admin_can("settings") %}<a href="{{ url_for('admin_settings') }}">⚙ Store Settings</a>{% endif %}
            {% if admin_can("invoice") %}<a href="{{ url_for('admin_invoice_fields') }}">🧾 Invoice Builder</a>{% endif %}
            {% if admin_can("customers") %}<a href="{{ url_for('admin_customers') }}">♙ Customer Accounts</a>{% endif %}
            {% if admin_can("customer_care") %}<a href="{{ url_for('admin_customer_care') }}">✉ Customer Care & Offers</a>{% endif %}
            {% if session.get("admin_role") != "staff" %}<a href="{{ url_for('admin_trash') }}">🗑 Trash / Recycle Bin</a>{% endif %}
        </div>
        <div class="side-title">Store</div>
        <div class="sidebar-links">
            <a href="{{ url_for('home') }}">↗ View Store</a>
            <a href="{{ url_for('admin_logout') }}">⇥ Logout</a>
        </div>
    </aside>
    <section class="admin-main">
        {{ admin_body|safe }}
    </section>
</div>
"""


def admin_page(title, content, **context):
    inner = _render_cached_template(content, **context)
    return page(
        title,
        ADMIN_SHELL,
        admin=True,
        admin_body=Markup(inner)
    )


def _parse_order_datetime(value):
    """Parse the date formats already used by saved orders."""
    raw = str(value or "").strip()
    if not raw:
        return None
    try:
        parsed = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        if parsed.tzinfo is not None:
            parsed = parsed.astimezone(ZoneInfo("Asia/Kolkata")).replace(tzinfo=None)
        return parsed
    except (TypeError, ValueError):
        pass
    for fmt in ("%d-%m-%Y %H:%M", "%d-%m-%Y", "%Y/%m/%d", "%d/%m/%Y", "%Y-%m-%d"):
        try:
            return datetime.strptime(raw[:16], fmt)
        except ValueError:
            continue
    return None

def _period_filter_context(records, date_getter=None):
    """Build safe year/month filters and return records matching the current query."""
    now = india_now()
    raw_year = request.args.get("year", str(now.year)).strip()
    raw_month = request.args.get("month", "0").strip()
    try:
        year = int(raw_year) if raw_year else now.year
        month = int(raw_month) if raw_month else 0
    except (TypeError, ValueError):
        year, month = now.year, 0
    if year != 0 and year not in range(2000, 2101):
        year = now.year
    if month not in range(0, 13):
        month = 0
    getter = date_getter or (lambda item: item.get("date") or item.get("created_at"))
    dated = []
    years = set()
    for item in records or []:
        dt = _parse_order_datetime(getter(item)) if isinstance(item, dict) else None
        if dt:
            years.add(dt.year)
            dated.append((item, dt))
    years.add(now.year)
    filtered = [item for item, dt in dated if (year == 0 or dt.year == year) and (month == 0 or dt.month == month)]
    return filtered, sorted(years, reverse=True), year, month


DASHBOARD_CONTENT = r"""
<div class="section-head">
    <div>
        <h2>Dashboard Overview</h2>
        <p>Welcome to your store management dashboard.</p>
    </div>
    <span class="badge">Live Store Data</span>
</div>

<div class="grid-3">
    <div class="stat-card">
        <div class="stat-icon">🛍️</div>
        <div class="stat-label">Total Products</div>
        <div class="stat-value" data-dashboard-stat="products">{{ product_count }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-icon">📦</div>
        <div class="stat-label">Total Orders</div>
        <div class="stat-value" data-dashboard-stat="orders">{{ order_count }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-icon">💰</div>
        <div class="stat-label">Total Order Value</div>
        <div class="stat-value" data-dashboard-stat="sales">{{ sales|money }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-icon">🚚</div>
        <div class="stat-label">Pending Orders</div>
        <div class="stat-value" data-dashboard-stat="pending">{{ pending_count }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-icon">⚠️</div>
        <div class="stat-label">Low Stock Products</div>
        <div class="stat-value" data-dashboard-stat="low_stock">{{ low_stock }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-icon">✅</div>
        <div class="stat-label">Delivered Orders</div>
        <div class="stat-value" data-dashboard-stat="delivered">{{ delivered_count }}</div>
    </div>
</div>

<div class="card" style="margin:18px 0 24px">
 <div class="section-head"><div><h2>Sales Intelligence</h2><p>{{ chart_period_label }} · Filter by financial view without changing saved orders.</p></div><span class="badge">{{ chart_period_label }}</span></div>
 <div class="toolbar" style="align-items:end;margin:10px 0 18px">
  <div class="field" style="margin:0;min-width:130px;flex:1"><label for="salesYear">Year</label><select id="salesYear" class="category-select">{% for y in chart_year_options %}<option value="{{ y }}" {% if y == chart_year %}selected{% endif %}>{{ y }}</option>{% endfor %}</select></div>
  <div class="field" style="margin:0;min-width:130px;flex:1"><label for="salesMonth">Month</label><select id="salesMonth" class="category-select"><option value="0" {% if not chart_month %}selected{% endif %}>All months</option>{% for m in range(1,13) %}<option value="{{ m }}" {% if chart_month == m %}selected{% endif %}>{{ month_names[m-1] }}</option>{% endfor %}</select></div>
  <button class="btn btn-outline" id="resetSalesFilters" type="button">Reset</button>
  <span id="chartRefreshStatus" class="muted-note" aria-live="polite">Showing saved store data</span>
 </div>
 {% if admin_can("exports") %}<div class="admin-actions" style="margin:-5px 0 14px;flex-wrap:wrap"><a class="btn" id="dashboardExportWorkbook" href="{{ url_for('admin_export_workbook', year=chart_year, month=chart_month) }}">↓ Export All Data (Excel Workbook)</a></div>
 <form method="get" action="{{ url_for('admin_monthly_bills') }}" class="toolbar" style="margin:0 0 14px;align-items:end"><input type="hidden" id="billYear" name="year" value="{{ chart_year }}"><input type="hidden" id="billMonth" name="month" value="{{ chart_month or 0 }}"><div class="field" style="margin:0;flex:1;min-width:190px"><label>Optional customer phone for bill ZIP</label><input name="phone" type="tel" placeholder="Leave blank for all customers"></div><button class="btn btn-outline" type="submit">🧾 Download Bills ZIP</button></form>{% endif %}
 <style>
 .asq-chart-panel{position:relative;overflow:hidden;padding:15px;border:1px solid rgba(32,128,83,.13);border-radius:16px;background:radial-gradient(circle at 8% 0%,rgba(50,190,126,.10),transparent 48%),linear-gradient(145deg,#fff,#f8fcf9);box-shadow:0 10px 26px rgba(22,105,66,.07),inset 0 1px 0 rgba(255,255,255,.9);transition:transform .22s ease,box-shadow .22s ease}
 .asq-chart-panel:hover{transform:translateY(-2px);box-shadow:0 14px 32px rgba(22,105,66,.12),0 0 18px rgba(38,170,111,.08)}
 .asq-chart-panel h3{margin:0 0 12px;color:#234b35}
 #monthlySalesChart,#monthlySalesLine,#orderStatusPie{filter:drop-shadow(0 6px 12px rgba(24,130,80,.13))}
 @media(prefers-reduced-motion:reduce){.asq-chart-panel{transition:none}.asq-chart-panel:hover{transform:none}}
 </style>
 <div class="grid-2" style="gap:18px">
  <div class="asq-chart-panel"><h3 style="font-size:14px">Monthly sales trend</h3><div style="height:260px;position:relative"><canvas id="monthlySalesChart" aria-label="Monthly sales bar chart"></canvas></div></div>
  <div class="asq-chart-panel"><h3 style="font-size:14px">Sales movement</h3><div style="height:260px;position:relative"><canvas id="monthlySalesLine" aria-label="Sales movement line chart"></canvas></div></div>
  <div class="asq-chart-panel"><h3 style="font-size:14px">Order status mix</h3><div style="height:260px;position:relative"><canvas id="orderStatusPie" aria-label="Order status pie chart"></canvas></div></div>
 </div>
 <div class="muted-note" style="margin-top:8px">Charts use saved order totals and statuses. Cancelled orders are excluded from sales totals. Select a month to view its day-wise movement.</div>
</div>
<script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.4/dist/chart.umd.min.js"></script>
<script>
(function(){
 if(!window.Chart)return;
 const yearEl=document.getElementById('salesYear'),monthEl=document.getElementById('salesMonth');
 const statusEl=document.getElementById('chartRefreshStatus'),periodBadge=document.querySelector('.card .section-head .badge');
 const exportLink=document.getElementById('dashboardExportWorkbook');
 const billYear=document.getElementById('billYear'),billMonth=document.getElementById('billMonth');
 const money=v=>'₹'+Number(v||0).toLocaleString('en-IN',{maximumFractionDigits:2});
 const palette=['#159765','#e5a23b','#4d8bd6','#8b78d8','#e16d72','#82918a','#42a6a6','#d27bb4'];
 const glow={id:'softGlow',beforeDatasetDraw(chart){const c=chart.ctx;c.save();c.shadowBlur=16;c.shadowColor='rgba(27,145,91,.24)';},afterDatasetDraw(chart){chart.ctx.restore();}};
 const centerText={id:'centerText',afterDraw(chart){if(chart.config.type!=='doughnut')return;const {ctx,chartArea}=chart;if(!chartArea)return;const total=(chart.data.datasets[0].data||[]).reduce((a,b)=>a+Number(b||0),0);ctx.save();ctx.textAlign='center';ctx.fillStyle='#718078';ctx.font='600 11px Inter,Arial';ctx.fillText('TOTAL ORDERS',(chartArea.left+chartArea.right)/2,(chartArea.top+chartArea.bottom)/2-5);ctx.fillStyle='#173d2b';ctx.font='800 25px Inter,Arial';ctx.fillText(String(total),(chartArea.left+chartArea.right)/2,(chartArea.top+chartArea.bottom)/2+23);ctx.restore();}};
 const base={responsive:true,maintainAspectRatio:false,animation:{duration:520,easing:'easeOutQuart'},interaction:{mode:'index',intersect:false},plugins:{legend:{labels:{usePointStyle:true,boxWidth:8,padding:14}},tooltip:{backgroundColor:'#14271e',padding:12,cornerRadius:10,displayColors:true,callbacks:{label:c=>c.dataset.label+': '+money(c.raw)}}},scales:{x:{grid:{display:false},ticks:{color:'#778078'}},y:{beginAtZero:true,grid:{color:'rgba(120,145,130,.12)'},ticks:{color:'#778078',callback:money}}}};
 const labels={{ chart_labels|tojson }},values={{ chart_values|tojson }},statusLabels={{ status_labels|tojson }},statusValues={{ status_values|tojson }};
 const bar=new Chart(document.getElementById('monthlySalesChart'),{type:'bar',plugins:[glow],data:{labels,datasets:[{label:'Sales',data:values,backgroundColor:'rgba(31,145,91,.78)',borderColor:'#168653',borderWidth:1,borderRadius:10,maxBarThickness:38,hoverBackgroundColor:'#23b77b'}]},options:base});
 const line=new Chart(document.getElementById('monthlySalesLine'),{type:'line',plugins:[glow],data:{labels,datasets:[{label:'Sales trend',data:values,tension:.4,fill:true,backgroundColor:'rgba(31,145,91,.12)',borderColor:'#168653',pointBackgroundColor:'#fff',pointBorderColor:'#168653',pointBorderWidth:2,pointRadius:3,pointHoverRadius:7,borderWidth:3}]},options:base});
 const pie=new Chart(document.getElementById('orderStatusPie'),{type:'doughnut',plugins:[glow,centerText],data:{labels:statusLabels,datasets:[{label:'Orders',data:statusValues,backgroundColor:palette,borderColor:'#fff',borderWidth:3,hoverOffset:12,spacing:3,borderRadius:5}]},options:{responsive:true,maintainAspectRatio:false,cutout:'70%',animation:{animateRotate:true,duration:650},plugins:{legend:{position:'bottom',labels:{usePointStyle:true,padding:15,boxWidth:8}},tooltip:{backgroundColor:'#14271e',padding:12,cornerRadius:10,callbacks:{label:c=>c.label+': '+c.raw+' order(s)'}}}}});
 let active=false;
 async function refreshCharts(){
   if(active)return; active=true; if(statusEl)statusEl.textContent='Updating charts…';
   const year=yearEl.value,month=monthEl.value;
   try{
     const response=await fetch('{{ url_for("admin_dashboard_chart_data") }}?year='+encodeURIComponent(year)+'&month='+encodeURIComponent(month),{headers:{'Accept':'application/json'},cache:'no-store',credentials:'same-origin'});
     if(!response.ok)throw new Error('Could not refresh dashboard data');
     const data=await response.json();
     bar.data.labels=data.labels;bar.data.datasets[0].data=data.values;bar.update('active');
     line.data.labels=data.labels;line.data.datasets[0].data=data.values;line.update('active');
     pie.data.labels=data.status_labels;pie.data.datasets[0].data=data.status_values;pie.update('active');
     const statMap={products:data.product_count,orders:data.order_count,sales:money(data.sales),pending:data.pending_count,low_stock:data.low_stock,delivered:data.delivered_count};
     Object.entries(statMap).forEach(([key,value])=>{const el=document.querySelector('[data-dashboard-stat="'+key+'"]');if(el)el.textContent=value;});
     if(periodBadge)periodBadge.textContent=data.period_label;
     const periodText=document.querySelector('.card .section-head p');if(periodText)periodText.textContent=data.period_label+' · Filter by financial view without changing saved orders.';
     if(exportLink)exportLink.href=data.export_url;
     if(billYear)billYear.value=year;if(billMonth)billMonth.value=month;
     if(statusEl)statusEl.textContent='Updated just now';
   }catch(err){if(statusEl)statusEl.textContent='Could not refresh · '+(err.message||'Try again');}
   finally{active=false;}
 }
 yearEl.addEventListener('change',refreshCharts);monthEl.addEventListener('change',refreshCharts);
 document.getElementById('resetSalesFilters').addEventListener('click',()=>{yearEl.value='{{ chart_year }}';monthEl.value='{{ chart_month }}';refreshCharts();});
 // Quiet background refresh keeps charts current without moving the page or changing scroll position.
 window.setInterval(()=>{if(!document.hidden)refreshCharts();},90000);
})();
</script>

<div class="section-head">
    <div><h2>Quick Actions</h2><p>Common store tasks in one place.</p></div>
</div>
<div class="grid-3" style="margin-bottom:24px">
 {% if admin_can("products") %}<a class="card" href="{{ url_for('admin_add_product') }}"><strong>＋ Add Product</strong><p class="muted-note">Create a product and choose a saved category.</p></a>{% endif %}
 {% if admin_can("categories") %}<a class="card" href="{{ url_for('admin_categories') }}"><strong>▧ Manage Categories</strong><p class="muted-note">Create, rename and organize {{ category_count }} categories.</p></a>{% endif %}
 {% if admin_can("inventory") %}<a class="card" href="{{ url_for('admin_inventory') }}"><strong>▥ Inventory</strong><p class="muted-note">Review stock levels and inventory activity.</p></a>{% endif %}
</div>
<div class="section-head">
    <div><h2>Recent Orders</h2><p>Latest customer orders</p></div>
    <a href="{{ url_for('admin_orders') }}" class="btn btn-outline">View All</a>
</div>

<div class="table-wrap">
<table>
<thead><tr><th>Order ID</th><th>Customer</th><th>Date</th><th>Total</th><th>Status</th></tr></thead>
<tbody>
{% for o in recent_orders %}
<tr>
<td>{{ o.id }}</td>
<td>{{ o.customer_name }}</td>
<td>{{ o.date }}</td>
<td>{{ o.total|money }}</td>
<td><span class="badge">{{ o.status }}</span></td>
</tr>
{% else %}
<tr><td colspan="5">No orders yet.</td></tr>
{% endfor %}
</tbody>
</table>
</div>
"""


@app.route("/admin/dashboard/chart-data")
@admin_required
def admin_dashboard_chart_data():
    try:
        data = load_data(force_refresh=True)
        now_local = india_now()
        try:
            year = int(request.args.get("year", now_local.year))
        except (TypeError, ValueError):
            year = now_local.year
        try:
            month = int(request.args.get("month", str(now_local.month)) or now_local.month)
        except (TypeError, ValueError):
            month = now_local.month
        parsed = []
        years = {now_local.year}
        for order in data.get("orders", []):
            dt = _parse_order_datetime(order.get("date") or order.get("created_at"))
            if dt:
                parsed.append((order, dt)); years.add(dt.year)
        if year not in years: year = now_local.year
        if month not in range(0, 13): month = 0
        names = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
        filtered = [(o, dt) for o, dt in parsed if dt.year == year and (not month or dt.month == month)]
        if month:
            labels = [str(day) for day in range(1, __import__("calendar").monthrange(year, month)[1] + 1)]
            values = [0.0] * len(labels)
            for order, dt in filtered:
                if str(order.get("status", "")).casefold() == "cancelled": continue
                try: values[dt.day - 1] += max(0.0, float(order.get("total", 0) or 0))
                except (TypeError, ValueError): pass
            period = f"{names[month-1]} {year} · Day-wise"
        else:
            labels = [name[:3] for name in names]; values = [0.0] * 12
            for order, dt in filtered:
                if str(order.get("status", "")).casefold() == "cancelled": continue
                try: values[dt.month - 1] += max(0.0, float(order.get("total", 0) or 0))
                except (TypeError, ValueError): pass
            period = f"Calendar year {year}"
        status = {}
        for order, _dt in filtered:
            label = str(order.get("status", "Pending") or "Pending")
            status[label] = status.get(label, 0) + 1
        active_orders = [(o, dt) for o, dt in filtered if str(o.get("status", "")).casefold() != "cancelled"]
        return jsonify({"labels": labels, "values": values, "status_labels": list(status),
                        "status_values": list(status.values()), "period_label": period,
                        "product_count": len(data.get("products", [])),
                        "order_count": len(filtered),
                        "sales": round(sum(max(0.0, float(o.get("total", 0) or 0)) for o, _dt in active_orders), 2),
                        "pending_count": sum(1 for o, _dt in filtered if o.get("status") == "Pending"),
                        "delivered_count": sum(1 for o, _dt in filtered if o.get("status") == "Delivered"),
                        "low_stock": sum(1 for product in data.get("products", []) if int(product.get("stock", 0) or 0) <= get_low_stock_threshold(data)),
                        "export_url": url_for("admin_export_workbook", year=year, month=month)})
    except StoreError as exc:
        return jsonify({"error": str(exc)}), 503


@app.route("/admin")
@admin_required
def admin_dashboard():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    orders_list = data["orders"]
    now_local = india_now()
    try:
        selected_year = int(request.args.get("year", now_local.year))
    except (TypeError, ValueError):
        selected_year = now_local.year
    available_years = {now_local.year}
    parsed_orders = []
    for order in orders_list:
        parsed = _parse_order_datetime(order.get("date") or order.get("created_at"))
        if parsed:
            available_years.add(parsed.year)
            parsed_orders.append((order, parsed))
    if selected_year not in available_years:
        selected_year = now_local.year
    try:
        selected_month = int(request.args.get("month", str(now_local.month)) or now_local.month)
    except (TypeError, ValueError):
        selected_month = now_local.month
    if selected_month not in range(0, 13):
        selected_month = 0
    month_names = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
    filtered_orders = [(o, dt) for o, dt in parsed_orders if dt.year == selected_year and (not selected_month or dt.month == selected_month)]
    if selected_month:
        chart_labels = [str(day) for day in range(1, __import__("calendar").monthrange(selected_year, selected_month)[1] + 1)]
        chart_values = [0.0] * len(chart_labels)
        for order, parsed in filtered_orders:
            if str(order.get("status", "")).casefold() == "cancelled":
                continue
            try:
                chart_values[parsed.day - 1] += max(0.0, float(order.get("total", 0) or 0))
            except (TypeError, ValueError):
                pass
        chart_period_label = f"{month_names[selected_month-1]} {selected_year} · Day-wise"
    else:
        chart_labels = [name[:3] for name in month_names]
        chart_values = [0.0] * 12
        for order, parsed in filtered_orders:
            if str(order.get("status", "")).casefold() == "cancelled":
                continue
            try:
                chart_values[parsed.month - 1] += max(0.0, float(order.get("total", 0) or 0))
            except (TypeError, ValueError):
                pass
        chart_period_label = f"Calendar year {selected_year}"
    status_counts = {}
    for order, _parsed in filtered_orders:
        label = str(order.get("status", "Pending") or "Pending")
        status_counts[label] = status_counts.get(label, 0) + 1
    return admin_page(
        "Dashboard",
        DASHBOARD_CONTENT,
        product_count=len(data["products"]),
        order_count=len(filtered_orders),
        sales=sum(max(0.0, float(o.get("total", 0) or 0)) for o, _dt in filtered_orders if str(o.get("status", "")).casefold() != "cancelled"),
        pending_count=sum(1 for o, _dt in filtered_orders if o.get("status") == "Pending"),
        delivered_count=sum(1 for o, _dt in filtered_orders if o.get("status") == "Delivered"),
        low_stock=sum(
            1 for p in data["products"]
            if int(p.get("stock", 0)) <= get_low_stock_threshold(data)
        ),
        category_count=len(data.get("categories", [])),
        chart_year=selected_year, chart_month=selected_month, chart_year_options=sorted(available_years, reverse=True),
        month_names=month_names, chart_period_label=chart_period_label,
        chart_labels=chart_labels, chart_values=chart_values,
        status_labels=list(status_counts.keys()), status_values=list(status_counts.values()),
        recent_orders=list(reversed(orders_list[-8:]))
    )


# ==========================================================
# ADMIN PRODUCT MANAGEMENT
# ==========================================================

PRODUCT_FORM = r"""
<div class="section-head"><div><h2>{{ 'Edit Product' if product else 'Add New Product' }}</h2><p>Complete the essential product details. Image link or upload — either works.</p></div><a class="btn btn-outline" href="{{ url_for('admin_products') }}">← Products</a></div>
<div class="settings-edit-launch"><div><strong>{{ 'Product editor' if product else 'Create a new product' }}</strong><p>Open the guided editor, preview the product card and save when ready.</p></div><button class="btn" type="button" id="openProductEditor">✎ {{ 'Edit Product Details' if product else '＋ Open Product Editor' }}</button></div>
<dialog id="productEditorDialog" class="asq-settings-dialog"><div class="asq-dialog-head" style="display:flex;justify-content:space-between;align-items:center;gap:12px"><strong>{{ 'Edit Product' if product else 'Add New Product' }}</strong><button type="button" class="btn btn-small btn-outline" id="closeProductEditor">Close ✕</button></div>
<div class="card">
<form method="post" id="productForm">
 <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
 <div class="form-grid">
  <div class="field"><label>Product Name *</label><input name="name" value="{{ product.get('name','') if product else '' }}" required maxlength="120"></div>
  <div class="field"><label>Category *</label><select name="category" required><option value="" disabled {% if not product %}selected{% endif %}>Select a saved category</option>{% for category in categories %}<option value="{{ category }}" {% if product and product.get('category','General') == category %}selected{% elif not product and category == 'General' %}selected{% endif %}>{{ category }}</option>{% endfor %}</select><small class="muted-note">Categories are managed by you. <a href="{{ url_for('admin_categories') }}" style="color:var(--primary);font-weight:800">＋ Create / manage categories</a></small></div>
  <div class="field"><label>Selling Price (₹) *</label><input type="number" name="price" min="0.01" step="0.01" value="{{ product.get('price',0) if product else '' }}" required><small class="muted-note">The price customers actually pay.</small></div>
  <div class="field"><label>Regular / MRP Price (₹)</label><input type="number" name="mrp" min="0.01" step="0.01" value="{{ product.get('mrp', product.get('price',0)) if product else '' }}" placeholder="Same as selling price"><small class="muted-note">Enter a higher genuine regular price to show the discount.</small></div>
  <div class="field"><label>Available Stock *</label><input type="number" name="stock" min="0" step="1" value="{{ product.get('stock',0) if product else '0' }}" required></div>
  <div class="field"><label>Unit / Pack Size</label><input name="unit" value="{{ product.get('unit','Piece') if product else 'Piece' }}" placeholder="Piece, kg, 500 g, litre"></div>
  <div class="field"><label>Brand</label><input name="brand" value="{{ product.get('brand','') if product else '' }}"></div>
  <div class="field"><label>SKU / Product Code</label><input name="sku" value="{{ product.get('sku','') if product else '' }}"></div>
  <div class="field"><label>Barcode / EAN (optional)</label><input name="barcode" value="{{ product.get('barcode','') if product else '' }}" maxlength="40"></div>
  <div class="field"><label>Manufacturer</label><input name="manufacturer" value="{{ product.get('manufacturer','') if product else '' }}"></div>
  <div class="field"><label>Country of Origin</label><input name="country_of_origin" value="{{ product.get('country_of_origin','') if product else '' }}"></div>
  <div class="field"><label>Net Quantity / Pack Size</label><input name="net_quantity" value="{{ product.get('net_quantity','') if product else '' }}" placeholder="e.g. 500 g, 1 L, 6 pcs"></div>
  <div class="field"><label>Flavour / Variant / Colour</label><input name="flavour_variant" value="{{ product.get('flavour_variant','') if product else '' }}"></div>
  <div class="field"><label>Material / Type</label><input name="material" value="{{ product.get('material','') if product else '' }}"></div>
  <div class="field"><label>Tax Rate (%)</label><input name="tax_rate" type="number" min="0" max="100" step="0.01" value="{{ product.get('tax_rate',0) if product else '0' }}"></div>
  <div class="field"><label>Minimum Order Quantity</label><input name="min_order_qty" type="number" min="1" step="1" value="{{ product.get('min_order_qty',1) if product else '1' }}"></div>
  <div class="field"><label>Maximum Order Quantity (0 = no limit)</label><input name="max_order_qty" type="number" min="0" step="1" value="{{ product.get('max_order_qty',0) if product else '0' }}"></div>
  <div class="field"><label>Weight</label><input name="weight" value="{{ product.get('weight','') if product else '' }}" placeholder="e.g. 250 g"></div>
  <div class="field"><label>Dimensions</label><input name="dimensions" value="{{ product.get('dimensions','') if product else '' }}" placeholder="L × W × H (optional)"></div>
  <div class="field"><label>Manufacture Date</label><input name="manufacture_date" type="date" value="{{ product.get('manufacture_date','') if product else '' }}"></div>
  <div class="field"><label>Expiry / Best Before</label><input name="expiry_date" type="date" value="{{ product.get('expiry_date','') if product else '' }}"></div>
  <div class="field"><label>Search Tags (comma separated)</label><input name="tags" value="{{ product.get('tags','') if product else '' }}" placeholder="organic, sugar-free, daily-use"></div>
  <div class="field"><label>Visibility</label><select name="active"><option value="yes" {% if not product or product.get('active',true) %}selected{% endif %}>Visible in store</option><option value="no" {% if product and not product.get('active',true) %}selected{% endif %}>Hidden</option></select></div>
 </div>
 <div class="field"><label>Product Image URL</label><input name="image" value="{{ product.get('image','') if product and not (product.get('image') or '').startswith('data:image/') else '' }}" placeholder="https://example.com/product.jpg"><small class="muted-note">OR choose an image from your device below. Uploaded images are resized before saving.</small></div>
 <div class="field"><label>Choose Product Image</label><input type="file" id="imageFile" accept="image/*"><input type="hidden" name="image_data" id="imageData"><div id="imagePreview" class="image-preview">{% if product and product.get('image') %}<img src="{{ product.image|image_src('480') }}" alt="Current product image" loading="lazy" decoding="async">{% else %}Image preview will appear here{% endif %}</div></div>
 <div class="field"><label>Description</label><textarea name="description" placeholder="Short product details, size, flavour or other useful information">{{ product.get('description','') if product else '' }}</textarea></div>
 <div class="form-grid">
  <div class="field"><label>Warranty / Guarantee</label><input name="warranty" value="{{ product.get('warranty','') if product else '' }}" placeholder="e.g. 1 year manufacturer warranty"></div>
  <div class="field"><label>Free Delivery</label><select name="free_delivery"><option value="no" {% if not product or not product.get('free_delivery',false) %}selected{% endif %}>No</option><option value="yes" {% if product and product.get('free_delivery',false) %}selected{% endif %}>Yes — show Free Delivery</option></select></div>
  <div class="field"><label>Delivery Information</label><input name="delivery_note" value="{{ product.get('delivery_note','') if product else '' }}" placeholder="e.g. Delivery in 1–2 days"></div>
  <div class="field"><label>Return / Replacement Policy</label><input name="return_policy" value="{{ product.get('return_policy','') if product else '' }}" placeholder="e.g. 7-day replacement (if applicable)"></div>
 </div>
 <div class="field"><label>Product Highlights</label><textarea name="highlights" placeholder="One highlight per line, e.g. Fresh stock&#10;Quality checked&#10;Easy to use">{{ product.get('highlights','') if product else '' }}</textarea><small class="muted-note">These details appear on the customer product page.</small></div>
 <div class="card" id="productLiveCard" style="display:grid;grid-template-columns:92px 1fr;gap:14px;align-items:center;background:linear-gradient(135deg,rgba(30,145,91,.08),rgba(255,255,255,.96));border:1px solid rgba(30,145,91,.20);margin:14px 0"><div id="productLiveImage" style="width:92px;height:92px;border-radius:14px;background:rgba(30,145,91,.10);display:grid;place-items:center;font-size:32px;overflow:hidden">{% if product and product.get('image') %}<img src="{{ product.image|image_src('240') }}" alt="Product preview" style="width:100%;height:100%;object-fit:cover">{% else %}🛍️{% endif %}</div><div><span class="badge">Live product preview</span><strong id="productLiveName" style="display:block;margin:7px 0">{{ product.get('name','Your product name') if product else 'Your product name' }}</strong><div id="productLiveCategory" class="muted-note">{{ product.get('category','Category') if product else 'Category' }}</div><div style="display:flex;gap:12px;flex-wrap:wrap;margin-top:5px"><b id="productLivePrice">₹{{ product.get('price',0) if product else '0.00' }}</b><span id="productLiveStock" class="muted-note">Stock: {{ product.get('stock',0) if product else 0 }}</span></div></div></div>
 <div class="admin-actions"><button class="btn" type="submit">{{ 'Save Changes' if product else '＋ Add Product' }}</button><button class="btn btn-outline" type="button" id="cancelProductEditor">Cancel</button></div>
</form>
</div></dialog>
<script>
(function(){const dialog=document.getElementById('productEditorDialog');const open=document.getElementById('openProductEditor');const close=()=>dialog&&dialog.close();if(open&&dialog)open.addEventListener('click',()=>dialog.showModal());['closeProductEditor','cancelProductEditor'].forEach(id=>document.getElementById(id)?.addEventListener('click',close));if(dialog)dialog.addEventListener('click',e=>{if(e.target===dialog)close();});})();
document.getElementById('imageFile').addEventListener('change',function(){
 const file=this.files&&this.files[0];if(!file)return;
 const preview=document.getElementById('imagePreview');
 if(!file.type.startsWith('image/')){alert('Please choose an image file.');this.value='';return;}
 if(file.size>25*1024*1024){alert('Please choose an image smaller than 25 MB.');this.value='';return;}
 preview.textContent='Preparing a lightweight image…';
 const reader=new FileReader();
 reader.onerror=()=>{preview.textContent='Could not read this image. Please try another file.';};
 reader.onload=e=>{
  const img=new Image();
  img.onerror=()=>{preview.textContent='This image could not be opened.';};
  img.onload=()=>{
   let data='';
   const max=800;
   const scale=Math.min(1,max/Math.max(img.width,img.height));
   const canvas=document.createElement('canvas');
   canvas.width=Math.max(1,Math.round(img.width*scale));
   canvas.height=Math.max(1,Math.round(img.height*scale));
   const context=canvas.getContext('2d');
   context.drawImage(img,0,0,canvas.width,canvas.height);
   for(const quality of [0.68,0.56,0.44]){
    data=canvas.toDataURL('image/webp',quality);
    if(data.length<=600000)break;
   }
   if(!data||data.length>600000){document.getElementById('imageData').value='';preview.textContent='Image is too large. Please choose a smaller image.';return;}
   document.getElementById('imageData').value=data;
   preview.innerHTML='<img src="'+data+'" alt="Compressed image preview">';
   const liveImage=document.getElementById('productLiveImage');if(liveImage){const live=document.createElement('img');live.src=data;live.alt='Product preview';live.style.cssText='width:100%;height:100%;object-fit:cover';liveImage.replaceChildren(live);}
  };
  img.src=e.target.result;
 };
 reader.readAsDataURL(file);
});

(function(){const form=document.getElementById('productForm');if(!form)return;const get=n=>form.elements[n];const update=()=>{const name=get('name')?.value.trim()||'Your product name';const cat=get('category')?.value||'Category';const price=Number(get('price')?.value||0);const stock=get('stock')?.value||'0';document.getElementById('productLiveName').textContent=name;document.getElementById('productLiveCategory').textContent=cat;document.getElementById('productLivePrice').textContent='₹'+price.toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2});document.getElementById('productLiveStock').textContent='Stock: '+stock;};['name','category','price','stock'].forEach(n=>get(n)?.addEventListener('input',update));get('category')?.addEventListener('change',update);const imageUrl=get('image');imageUrl?.addEventListener('input',()=>{const value=imageUrl.value.trim();if(!value||!/^https?:\/\//i.test(value))return;const liveImage=document.getElementById('productLiveImage');const live=document.createElement('img');live.src=value;live.alt='Product preview';live.style.cssText='width:100%;height:100%;object-fit:cover';live.onerror=()=>{liveImage.textContent='🛍️';};liveImage.replaceChildren(live);});update();})();
document.getElementById('productForm').addEventListener('submit',function(){
 const button=this.querySelector('button[type="submit"],button:not([type])');
 const preview=document.getElementById('imagePreview');
 if(button){button.disabled=true;button.textContent=document.getElementById('imageData').value?'Uploading image & saving…':'Saving product…';}
 if(preview&&document.getElementById('imageData').value){const note=document.createElement('div');note.className='muted-note';note.textContent='Please keep this page open while the image is uploaded and the product is saved.';preview.appendChild(note);}
});
</script>
"""

PRODUCT_LIST = r"""
<div class="section-head">
    <div>
        <h2>Product Management</h2>
        <p>Add, edit and manage your store products.</p>
    </div>
    <div class="admin-actions"><a class="btn btn-outline" href="{{ url_for('admin_export', export_type='products') }}">↓ Export CSV</a><a class="btn" href="{{ url_for('admin_add_product') }}">＋ Add Product</a></div>
</div>
<div class="toolbar">
 <input id="adminProductSearch" class="category-select" style="flex:1" placeholder="Search product, SKU, brand or category…" oninput="filterAdminProducts()">
 <select id="adminProductCategory" class="category-select" onchange="filterAdminProducts()"><option value="">All categories</option>{% for category in categories %}<option value="{{ category|lower }}">{{ category }}</option>{% endfor %}</select>
 <select id="adminProductStock" class="sort-select" onchange="filterAdminProducts()"><option value="">All stock</option><option value="low">Low stock</option><option value="out">Out of stock</option><option value="available">In stock</option></select>
 <input id="adminProductMinPrice" class="category-select" type="number" min="0" step="0.01" placeholder="Min ₹" oninput="filterAdminProducts()" style="max-width:110px">
 <input id="adminProductMaxPrice" class="category-select" type="number" min="0" step="0.01" placeholder="Max ₹" oninput="filterAdminProducts()" style="max-width:110px">
 <select id="adminProductVisibility" class="sort-select" onchange="filterAdminProducts()"><option value="">All visibility</option><option value="visible">Visible</option><option value="hidden">Hidden</option></select>
</div>
<div class="table-wrap">
<table>
<thead>
<tr><th>Image</th><th>Product</th><th>Category</th><th>Price</th><th>Stock</th><th>Actions</th></tr>
</thead>
<tbody>
{% for p in products %}
<tr class="admin-product-row" data-product-id="{{ p.id }}" data-search="{{ (p.get('name','') ~ ' ' ~ p.get('sku','') ~ ' ' ~ p.get('barcode','') ~ ' ' ~ p.get('brand','') ~ ' ' ~ p.get('manufacturer','') ~ ' ' ~ p.get('tags','') ~ ' ' ~ p.get('category',''))|lower }}" data-price="{{ p.get('price',0)|float }}" data-category="{{ p.get('category','General')|lower }}" data-stock="{{ p.get('stock',0)|int }}" data-threshold="{{ low_stock_threshold|int }}" data-visible="{{ 'visible' if p.get('active',true) else 'hidden' }}">
<td>
{% if p.get('image') %}
<img class="admin-product-thumb" src="{{ p.image|image_src('160') }}" alt="{{ p.name }}"
     data-drive-id="{{ p.image|drive_id }}" loading="lazy" decoding="async"
     onerror="if(this.dataset.driveId && !this.dataset.fallback){this.dataset.fallback='1';this.src='https://drive.google.com/uc?export=view&id='+this.dataset.driveId;}else if(this.dataset.driveId && this.dataset.fallback==='1'){this.dataset.fallback='2';this.src='https://lh3.googleusercontent.com/d/'+this.dataset.driveId+'=w160';}else{this.outerHTML='<span class=\'admin-product-thumb-placeholder\'>🛍️</span>';}">
{% else %}
<span class="admin-product-thumb-placeholder">🛍️</span>
{% endif %}
</td>
<td><strong>{{ p.name }}</strong><br><span style="color:var(--muted);font-size:11px">{{ p.id }}</span></td>
<td>{{ p.get('category','General') }}</td>
<td>{{ p.price|money }}<br><span class="muted-note">{{ 'Visible' if p.get('active',true) else 'Hidden' }}</span></td>
<td>
<span class="badge admin-stock-label {{ 'badge-red' if p.get('stock',0)|int <= low_stock_threshold|int else '' }}">{{ p.get('stock',0) }}{% if p.get('stock',0)|int <= low_stock_threshold|int %} left{% endif %}</span>
<form method="post" action="{{ url_for('admin_update_stock', product_id=p.id) }}" class="admin-actions quick-stock-form" style="margin-top:7px;align-items:center">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<input type="number" name="stock" min="0" max="1000000" value="{{ p.get('stock',0) }}" aria-label="New stock for {{ p.name }}" style="width:82px;padding:7px;border:1px solid var(--border);border-radius:8px">
<button class="btn btn-small btn-outline">Save stock</button>
</form>
</td>
<td>
<div class="admin-actions">
<a class="btn btn-small btn-outline" href="{{ url_for('admin_edit_product', product_id=p.id) }}">Edit</a>
<form method="post" action="{{ url_for('admin_duplicate_product', product_id=p.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">Duplicate</button></form>
<form method="post" action="{{ url_for('admin_toggle_product', product_id=p.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">{{ 'Hide' if p.get('active',true) else 'Publish' }}</button></form>
<form method="post" action="{{ url_for('admin_delete_product', product_id=p.id) }}"
      style="display:inline" data-confirm="Delete this product?">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<button class="btn btn-small btn-danger">Delete</button>
</form>
</div>
</td>
</tr>
{% else %}
<tr><td colspan="6">No products added yet. Use Add Product to create your first product.</td></tr>
{% endfor %}
</tbody>
</table>
</div>
<script>
function filterAdminProducts(){
 const q=(document.getElementById('adminProductSearch').value||'').trim().toLowerCase();
 const cat=(document.getElementById('adminProductCategory').value||'').toLowerCase();
 const stock=document.getElementById('adminProductStock').value;
 const minRaw=document.getElementById('adminProductMinPrice')?.value||'',maxRaw=document.getElementById('adminProductMaxPrice')?.value||'';
 const min=minRaw===''?0:Number(minRaw),max=maxRaw===''?Infinity:Number(maxRaw);
 const visibility=document.getElementById('adminProductVisibility')?.value||'';
 document.querySelectorAll('.admin-product-row').forEach(row=>{
  const n=Number(row.dataset.stock||0),t=Number(row.dataset.threshold||5),price=Number(row.dataset.price||0);
  const okText=(row.dataset.search||'').includes(q),okCat=!cat||row.dataset.category===cat;
  const okStock=!stock||(stock==='low'&&n>0&&n<=t)||(stock==='out'&&n<=0)||(stock==='available'&&n>0);
  const okPrice=price>=min&&price<=max,okVisibility=!visibility||row.dataset.visible===visibility;
  row.style.display=okText&&okCat&&okStock&&okPrice&&okVisibility?'':'none';
 });
}
(function(){
 const forms=document.querySelectorAll('.quick-stock-form');if(!forms.length)return;
 forms.forEach(form=>form.addEventListener('submit',async e=>{
  e.preventDefault();const button=form.querySelector('button[type="submit"],button:not([type])');
  const row=form.closest('.admin-product-row'),input=form.querySelector('input[name="stock"]');
  if(!row||!input)return;const old=Number(row.dataset.stock||0),next=Number(input.value);
  if(!Number.isInteger(next)||next<0||next>1000000){alert('Enter a valid stock quantity.');return;}
  if(button){button.disabled=true;button.dataset.oldText=button.textContent;button.textContent='Saving…';}
  try{const response=await fetch(form.action,{method:'POST',body:new URLSearchParams(new FormData(form)),credentials:'same-origin',headers:{'X-Requested-With':'XMLHttpRequest','Accept':'application/json'}});const result=await response.json();
   if(!response.ok||!result.success)throw new Error(result.error||'Stock could not be saved.');
   row.dataset.stock=String(result.stock);const label=row.querySelector('.admin-stock-label');if(label){label.textContent=result.stock+(result.stock<=Number(row.dataset.threshold||5)?' left':'');label.classList.toggle('badge-red',result.stock<=Number(row.dataset.threshold||5));}
   input.value=result.stock;if(button){button.textContent='Saved ✓';}filterAdminProducts();
  }catch(err){input.value=old;if(button)button.textContent='Retry';alert(err.message||'Stock update failed.');}
  finally{if(button){button.disabled=false;if(button.textContent==='Saving…')button.textContent=button.dataset.oldText||'Save stock';}}
 }));
})();
</script>
"""


@app.route("/admin/products")
@admin_required
def admin_products():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    return admin_page(
        "Products",
        PRODUCT_LIST,
        products=data["products"],
        categories=data.get("categories", ["General"]),
        low_stock_threshold=get_low_stock_threshold(data)
    )


@app.route("/admin/products/add", methods=["GET", "POST"])
@admin_required
def admin_add_product():
    try:
        data = load_data()
    except StoreError as exc:
        logger.exception("Product category data load failed")
        flash("Could not load store data: " + str(exc), "error")
        return redirect(url_for("admin_products"))

    if request.method == "POST":
        try:
            product = clean_product_form(request.form)
            product_category = product["category"].strip()
            matched = next((c for c in data["categories"] if c.casefold() == product_category.casefold()), None)
            if not matched:
                raise ValueError("Please select a category saved in Category Management.")
            product["category"] = matched
            if (product.get("image") or "").startswith("data:image/"):
                product["image"] = upload_drive_image(
                    product["image"], "products", product["id"],
                    "product_image.webp"
                )
                product["image_drive_saved"] = True
            data["products"].append(product)
            save_data(data)
            flash("Product added successfully.")
            return redirect(url_for("admin_products"))

        except (ValueError, StoreError) as exc:
            logger.exception("Product creation failed")
            flash("Could not add product: " + str(exc), "error")

        except Exception:
            logger.exception("Unexpected product creation error")
            flash("Unexpected error while adding product. Check server logs.", "error")

    return admin_page(
        "Add Product",
        PRODUCT_FORM,
        product=None,
        categories=data.get("categories", ["General"])
    )


@app.route("/admin/products/edit/<product_id>", methods=["GET", "POST"])
@admin_required
def admin_edit_product(product_id):
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        return redirect(url_for("admin_products"))

    product = find_product(data, product_id)

    if not product:
        flash("Product not found.", "error")
        return redirect(url_for("admin_products"))

    if request.method == "POST":
        try:
            updated = clean_product_form(request.form, product)
            product_category = updated["category"].strip()
            matched = next((c for c in data["categories"] if c.casefold() == product_category.casefold()), None)
            if not matched:
                raise ValueError("Please select a category saved in Category Management.")
            updated["category"] = matched
            if (updated.get("image") or "").startswith("data:image/"):
                updated["image"] = upload_drive_image(
                    updated["image"], "products", updated["id"],
                    "product_image.webp"
                )
                updated["image_drive_saved"] = True
            index = data["products"].index(product)
            data["products"][index] = updated
            save_data(data)

            flash("Product updated successfully.")
            return redirect(url_for("admin_products"))

        except (ValueError, StoreError) as exc:
            logger.exception("Product update failed")
            flash("Could not update product: " + str(exc), "error")

        except Exception:
            logger.exception("Unexpected product update error")
            flash("Unexpected error while updating product.", "error")

    return admin_page(
        "Edit Product",
        PRODUCT_FORM,
        product=product,
        categories=data.get("categories", ["General"])
    )


@app.route("/admin/products/stock/<product_id>", methods=["POST"])
@admin_required
def admin_update_stock(product_id):
    ajax = request.headers.get("X-Requested-With", "").lower() == "xmlhttprequest"
    try:
        data = load_data()
        product = find_product(data, product_id)
        if not product:
            if ajax:
                return jsonify({"success": False, "error": "Product not found."}), 404
            flash("Product not found.", "error")
        else:
            raw_stock = request.form.get("stock", "").strip()
            if not raw_stock.isdigit() or int(raw_stock) > 1000000:
                message = "Enter a valid stock quantity between 0 and 1,000,000."
                if ajax:
                    return jsonify({"success": False, "error": message}), 400
                flash(message, "error")
            else:
                new_stock = int(raw_stock)
                product["stock"] = new_stock
                save_data(data)
                if ajax:
                    return jsonify({"success": True, "stock": new_stock, "product_id": str(product_id),
                                    "message": "Stock saved successfully."})
                flash("Stock updated successfully.")
    except StoreError as exc:
        logger.exception("Quick stock update failed")
        if ajax:
            return jsonify({"success": False, "error": "Stock could not be saved. Please retry."}), 503
        flash("Could not update stock: " + str(exc), "error")
    return redirect(url_for("admin_inventory") if request.form.get("return_to") == "inventory" else url_for("admin_products"))


@app.route("/admin/products/duplicate/<product_id>", methods=["POST"])
@admin_required
def admin_duplicate_product(product_id):
    try:
        data = load_data()
        source_product = find_product(data, product_id)
        if not source_product:
            flash("Product not found.", "error")
        else:
            duplicate = copy.deepcopy(source_product)
            duplicate["id"] = uuid.uuid4().hex[:12].upper()
            duplicate["name"] = (str(source_product.get("name", "Product")) + " (Copy)")[:120]
            duplicate["sku"] = ""
            duplicate["stock"] = 0
            duplicate["active"] = False
            data["products"].append(duplicate)
            save_data(data)
            flash("Draft copy created as hidden with zero stock. Review price, SKU, image and stock before publishing.")
    except StoreError as exc:
        logger.exception("Product duplication failed")
        flash("Could not duplicate product: " + str(exc), "error")
    return redirect(url_for("admin_products"))


@app.route("/admin/products/toggle/<product_id>", methods=["POST"])
@admin_required
def admin_toggle_product(product_id):
    try:
        data = load_data()
        product = find_product(data, product_id)
        if not product:
            flash("Product not found.", "error")
        else:
            product["active"] = not bool(product.get("active", True))
            save_data(data)
            flash("Product is now " + ("visible in the store." if product["active"] else "hidden from the store."))
    except StoreError as exc:
        logger.exception("Product visibility update failed")
        flash("Could not change product visibility: " + str(exc), "error")
    return redirect(url_for("admin_products"))


@app.route("/admin/products/delete/<product_id>", methods=["POST"])
@admin_required
def admin_delete_product(product_id):
    try:
        data = load_data()
        old_count = len(data["products"])

        product = next((p for p in data["products"] if str(p.get("id")) == str(product_id)), None)
        if not product:
            flash("Product not found.", "error")
        else:
            _trash_record(data, "products", product, "id", product.get("name", "Product"))
            data["products"] = [p for p in data["products"] if str(p.get("id")) != str(product_id)]
            save_data(data, delete_product_id=product_id)
            flash("Product moved to Trash. You can restore it any time.")

    except StoreError as exc:
        logger.exception("Product delete failed")
        flash("Could not delete product: " + str(exc), "error")

    return redirect(url_for("admin_products"))


# ==========================================================
# ADMIN ORDER MANAGEMENT
# ==========================================================

ORDER_CONTENT = r"""
<div class="section-head">
    <div><h2>Order Management</h2><p>Search orders, filter by status and update them quickly.</p></div>
    <a class="btn btn-outline" href="{{ url_for('admin_export', export_type='orders') }}">↓ Export Orders CSV</a>
</div>
<form class="toolbar period-filter-bar" method="get" action="{{ url_for('admin_orders') }}" data-auto-period-filter>
 <label class="filter-field"><span>Year</span><select name="year" class="sort-select" data-auto-period-change aria-label="Filter by year">{% for y in years %}<option value="{{ y }}" {% if selected_year == y %}selected{% endif %}>{{ y }}</option>{% endfor %}<option value="0" {% if selected_year == 0 %}selected{% endif %}>All years</option></select></label>
 <label class="filter-field"><span>Month</span><select name="month" class="sort-select" data-auto-period-change aria-label="Filter by month"><option value="0" {% if selected_month == 0 %}selected{% endif %}>All months</option>{% for m in range(1,13) %}<option value="{{ m }}" {% if selected_month == m %}selected{% endif %}>{{ ['January','February','March','April','May','June','July','August','September','October','November','December'][m-1] }}</option>{% endfor %}</select></label>
 <a class="btn btn-small btn-outline" href="{{ url_for('admin_orders') }}" data-period-reset>↺ Reset</a>
 <input id="adminOrderSearch" class="category-select" style="flex:1;min-width:190px" placeholder="Search order, customer, phone…" oninput="filterAdminOrders()">
 <select id="adminOrderStatus" class="sort-select" onchange="filterAdminOrders()"><option value="">All statuses</option>{% for s in statuses %}<option value="{{ s|lower }}">{{ s }}</option>{% endfor %}</select>
 <select id="adminOrderPayment" class="sort-select" onchange="filterAdminOrders()"><option value="">All payments</option>{% for s in payment_statuses %}<option value="{{ s|lower }}">{{ s }}</option>{% endfor %}</select>
</form>
<div class="muted-note" style="margin:-5px 0 12px">Showing {{ orders|length }} orders for {{ 'all years' if selected_year == 0 else selected_year }}{% if selected_month %} · {{ ['January','February','March','April','May','June','July','August','September','October','November','December'][selected_month-1] }}{% else %} · all months{% endif %}</div>
<div class="table-wrap">
<table>
<thead>
<tr><th>Order</th><th>Customer & Contact</th><th>Items</th><th>Delivery Address / Location</th><th>Delivery ETA / Partner</th><th>Total</th><th>Order Status</th><th>Payment</th></tr>
</thead>
<tbody>
{% for o in orders %}
<tr class="admin-order-row" data-search="{{ (o.get('id','') ~ ' ' ~ o.get('customer_name','') ~ ' ' ~ o.get('phone','') ~ ' ' ~ o.get('email','') ~ ' ' ~ o.get('address',''))|lower }}" data-status="{{ o.get('status','Pending')|lower }}" data-payment="{{ o.get('payment_status','Pending')|lower }}">
<td><strong>{{ o.id }}</strong><br><span style="font-size:11px;color:var(--muted)">{{ o.date }}</span></td>
<td><strong>{{ o.get('customer_name','—') }}</strong><br>{{ o.get('phone','—') }}<br>{{ o.get('email','—') }}
{% if o.get('occupation') or o.get('company_name') or o.get('customer_type') %}<div class="muted-note">{{ o.get('customer_type','Customer') }}{% if o.get('occupation') %} · {{ o.get('occupation') }}{% endif %}{% if o.get('company_name') %} · {{ o.get('company_name') }}{% endif %}</div>{% endif %}
<div class="admin-actions">
{% if o.get('phone') %}<a class="btn btn-small btn-outline" href="tel:{{ o.phone }}">Call</a>{% endif %}
{% if o.get('email') %}<a class="btn btn-small btn-outline" href="mailto:{{ o.email }}">Email</a>{% endif %}
</div></td>
<td>
{% for item in o.get('items', []) %}
<div>{{ item.name }} × {{ item.quantity }}</div>
{% endfor %}
</td>
<td><div>{{ o.get('address','Address not saved') }}</div>
{% if o.get('latitude') and o.get('longitude') %}
<a target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ o.latitude }},{{ o.longitude }}">View customer pin ↗</a>
{% else %}<span class="muted-note">No location coordinates</span>{% endif %}
</td>
<td><strong>{{ o.get('estimated_delivery_label','Not set') }}</strong><br><span class="muted-note">{% if o.get('delivery_person_name') %}{{ o.delivery_person_name }} · {{ o.get('delivery_person_phone','') }}{% else %}{{ o.get('delivery_assignment_status','Awaiting dispatch') }}{% endif %}</span></td>
<td>{{ o.total|money }}</td>
<td>
<form method="post" data-ajax-action="admin-order-update" action="{{ url_for('admin_update_order', order_id=o.id) }}">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<select class="status-select" name="status">
{% for s in statuses %}
<option value="{{ s }}" {% if o.status == s %}selected{% endif %}>{{ s }}</option>
{% endfor %}
</select>
<select name="delivery_person_id" class="status-select" aria-label="Assign delivery partner"><option value="">Auto / keep current partner</option>{% for person in delivery_people %}{% if person.get('active',true) %}<option value="{{ person.get('id') }}" {% if o.get('delivery_person_id') == person.get('id') %}selected{% endif %}>{{ person.get('name') }}</option>{% endif %}{% endfor %}</select>
<button class="btn btn-small" type="submit">Save Status</button><span class="muted-note order-save-state" aria-live="polite"></span>
</form>
</td>
<td><span class="order-payment-label">{{ o.payment_status }}</span><div class="admin-actions" style="margin-top:7px">{% if o.get('phone') %}<a class="btn btn-small btn-outline" target="_blank" rel="noopener" href="{{ url_for('order_invoice', order_id=o.id, phone=o.phone) }}">View Bill</a>{% endif %}<a class="btn btn-small btn-outline" href="{{ url_for('admin_edit_invoice_values', order_id=o.id) }}">Edit Invoice</a><form method="post" action="{{ url_for('admin_delete_order', order_id=o.id) }}" data-confirm="Permanently delete order {{ o.id }}? Export records first if you may need them later."><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete Order</button></form></div></td>
</tr>
{% else %}
<tr><td colspan="8">No orders have been placed.</td></tr>
{% endfor %}
</tbody>
</table>
</div>
<script>
function filterAdminOrders(){
 const q=(document.getElementById('adminOrderSearch').value||'').trim().toLowerCase();
 const s=(document.getElementById('adminOrderStatus').value||'').toLowerCase();
 const p=(document.getElementById('adminOrderPayment').value||'').toLowerCase();
 document.querySelectorAll('.admin-order-row').forEach(row=>{
  row.style.display=(row.dataset.search||'').includes(q)&&(!s||row.dataset.status===s)&&(!p||row.dataset.payment===p)?'':'none';
 });
}
</script>
"""


ORDER_STATUSES = [
    "Pending", "Confirmed", "Processing", "Ready for Pickup",
    "Shipped", "Out for Delivery", "Delivered", "Cancelled",
    "Return Requested", "Returned", "Refund Requested", "Refunded",
    "Damaged", "Replacement Requested", "Replaced"
]


@app.route("/admin/orders")
@admin_required
def admin_orders():
    try:
        data = load_data()
        orders_list, years, selected_year, selected_month = _period_filter_context(data.get("orders", []))
    except StoreError as exc:
        logger.exception("Admin orders database load failed")
        flash("Orders could not be loaded from the Google Drive database: " + str(exc), "error")
        data = dict(DEFAULT_DATA)
        orders_list = []
        years, selected_year, selected_month = [india_now().year], india_now().year, 0

    return admin_page(
        "Orders",
        ORDER_CONTENT,
        orders=list(reversed(orders_list)),
        statuses=ORDER_STATUSES,
        payment_statuses=["Pending", "Paid", "Failed", "Refunded", "Cash on Delivery"],
        years=years if "years" in locals() else [india_now().year],
        selected_year=selected_year if "selected_year" in locals() else india_now().year,
        selected_month=selected_month if "selected_month" in locals() else 0,
        delivery_people=data.get("delivery_persons", [])
    )


@app.route("/admin/orders/delete/<order_id>", methods=["POST"])
@admin_required
def admin_delete_order(order_id):
    try:
        data = load_data()
        orders = data.setdefault("orders", [])
        before = len(orders)
        target = next((o for o in orders if str(o.get("id", "")) == str(order_id)), None)
        if not target:
            flash("Order not found.", "error")
        else:
            _trash_record(data, "orders", target, "id", "Order " + str(order_id))
            data["orders"] = [o for o in orders if str(o.get("id", "")) != str(order_id)]
            save_data(data)
            flash("Order moved to Trash. Its full invoice and item details are retained.")
    except StoreError as exc:
        logger.exception("Admin order deletion failed")
        flash("Could not delete order: " + str(exc), "error")
    return redirect(url_for("admin_orders"))


@app.route("/admin/orders/update/<order_id>", methods=["POST"])
@admin_required
def admin_update_order(order_id):
    ajax = request.headers.get("X-Requested-With", "").lower() == "xmlhttprequest"
    status = request.form.get("status", "")

    if status not in ORDER_STATUSES:
        message = "Invalid order status."
        if ajax: return jsonify({"success": False, "error": message}), 400
        flash(message, "error")
        return redirect(url_for("admin_orders"))

    try:
        data = load_data()
        order = next(
            (o for o in data["orders"] if str(o.get("id")) == order_id),
            None
        )

        if not order:
            if ajax: return jsonify({"success": False, "error": "Order not found."}), 404
            flash("Order not found.", "error")
        else:
            selected_partner_id = request.form.get("delivery_person_id", "").strip()
            if selected_partner_id:
                partner = next((p for p in data.get("delivery_persons", []) if str(p.get("id")) == selected_partner_id and p.get("active", True)), None)
                if not partner:
                    message = "Selected delivery partner is unavailable or inactive."
                    if ajax: return jsonify({"success": False, "error": message}), 400
                    flash(message, "error")
                    return redirect(url_for("admin_orders"))
                order.update({"delivery_person_id":str(partner.get("id")),"delivery_person_name":partner.get("name",""),"delivery_person_phone":partner.get("phone",""),"delivery_assignment_status":"Manually assigned","delivery_assigned_at":india_now().isoformat(timespec="seconds")})
            if status == "Out for Delivery" and not order.get("delivery_person_id") and not assign_delivery_person(data, order):
                message = "No active delivery partner is available. Add/activate a delivery partner in Delivery Team first."
                if ajax: return jsonify({"success": False, "error": message}), 400
                flash(message, "error")
                return redirect(url_for("admin_orders"))
            previous_status = str(order.get("status", ""))
            order["status"] = status
            changed_at = datetime.now().isoformat(timespec="seconds")
            order["updated_at"] = changed_at
            history_note = "Updated by store"
            if status == "Out for Delivery" and order.get("delivery_person_name"):
                history_note += " · Auto-assigned to " + order["delivery_person_name"]
            order.setdefault("status_history", []).append({
                "status": status, "at": changed_at, "note": history_note
            })
            if status == "Delivered" and previous_status != "Delivered" and order.get("delivery_person_id"):
                ledger = data.setdefault("delivery_ledger", [])
                if not any(str(row.get("order_id")) == str(order_id) for row in ledger):
                    partner = next((p for p in data.get("delivery_persons", []) if str(p.get("id")) == str(order.get("delivery_person_id"))), {})
                    delivered_at = india_now()
                    try: per_delivery = max(0.0, float(partner.get("per_delivery_rate", 0) or 0))
                    except (TypeError, ValueError): per_delivery = 0.0
                    ledger.append({"id":uuid.uuid4().hex,"order_id":str(order_id),"person_id":str(order.get("delivery_person_id")),"person_name":str(order.get("delivery_person_name", "")),"amount":per_delivery,"year":delivered_at.year,"month":delivered_at.month,"delivered_at":delivered_at.isoformat(timespec="seconds")})
            if status == "Refunded":
                order["payment_status"] = "Refunded"
                payment = next((p for p in data.get("payments", [])
                                if str(p.get("order_id")) == order_id), None)
                if payment:
                    payment["status"] = "Refunded"
            elif status == "Cancelled":
                order.setdefault("cancel_reason", "Cancelled by store")
            save_data(data)
            message = "Order status updated successfully."
            if ajax:
                return jsonify({"success": True, "message": message, "order_id": str(order_id),
                                "status": order.get("status", status), "payment_status": order.get("payment_status", "Pending"),
                                "delivery_person_name": order.get("delivery_person_name", ""),
                                "delivery_person_phone": order.get("delivery_person_phone", ""),
                                "delivery_person_id": order.get("delivery_person_id", ""),
                                "delivery_assignment_status": order.get("delivery_assignment_status", "Awaiting dispatch")})
            flash(message)

    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Order update failed")
        message = "Could not update order: " + str(exc)
        if ajax: return jsonify({"success": False, "error": message}), 503
        flash(message, "error")

    return redirect(url_for("admin_orders"))


# ==========================================================
# CATEGORY MANAGEMENT
# ==========================================================

CATEGORY_CONTENT = r"""
<div class="section-head"><div><h2>Category Manager</h2><p>Create your store categories once, then select them from the Product dropdown. Existing products stay linked when you rename a category.</p></div><span class="badge">{{ categories|length }} Categories</span></div>
<div class="card" style="border:1px solid #dcebe0;background:linear-gradient(135deg,#ffffff,#f2faf4)">
<form method="post" action="{{ url_for('admin_categories') }}">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<div class="field"><label>New Category Name</label><input name="category" maxlength="60" placeholder="e.g. Dairy, Snacks, Beverages" required></div>
<button class="btn">＋ Save Category</button>
<p class="muted-note">Tip: Use clear names such as Biscuits, Dairy, Snacks, Beverages and Personal Care.</p>
</form>
</div>
<div class="section-head"><h2>Saved Categories</h2><p class="muted-note">Rename or remove categories below.</p></div>
<div class="table-wrap"><table><thead><tr><th>Category</th><th>Products</th><th>Action</th></tr></thead><tbody>
{% for category in categories %}
<tr><td>{{ category }}</td><td>{{ counts.get(category,0) }}</td><td>
{% if category != 'General' %}
<form method="post" action="{{ url_for('admin_rename_category', category_name=category) }}" class="admin-actions">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<input name="new_name" placeholder="New category name" maxlength="60" required style="max-width:170px;padding:8px;border:1px solid var(--border);border-radius:8px">
<button class="btn btn-small btn-outline">Rename</button>
</form>
<form method="post" action="{{ url_for('admin_delete_category', category_name=category) }}" data-confirm="Delete this category? Products using it will be moved to General.">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete</button>
</form>
{% else %}<span class="muted-note">Default category</span>{% endif %}
</td></tr>
{% else %}<tr><td colspan="3">No categories available.</td></tr>{% endfor %}
</tbody></table></div>
"""

@app.route("/admin/categories", methods=["GET", "POST"])
@admin_required
def admin_categories():
    try:
        data = load_data()
        if request.method == "POST":
            name = request.form.get("category", "").strip()
            if not name or len(name) > 60:
                flash("Enter a category name up to 60 characters.", "error")
            elif any(c.lower() == name.lower() for c in data["categories"]):
                flash("This category already exists.", "error")
            else:
                data["categories"].append(name)
                save_data(data)
                flash("Category added successfully.")
                return redirect(url_for("admin_categories"))
        counts = {c: sum(1 for p in data["products"] if p.get("category", "General") == c)
                  for c in data["categories"]}
        return admin_page("Categories", CATEGORY_CONTENT,
                          categories=data["categories"], counts=counts)
    except StoreError as exc:
        logger.exception("Category management failed")
        flash("Could not manage categories: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))

@app.route("/admin/categories/rename/<path:category_name>", methods=["POST"])
@admin_required
def admin_rename_category(category_name):
    new_name = request.form.get("new_name", "").strip()
    try:
        data = load_data()
        if category_name == "General":
            flash("The default General category cannot be renamed.", "error")
        elif category_name not in data["categories"]:
            flash("Category not found.", "error")
        elif not new_name or len(new_name) > 60:
            flash("Enter a category name up to 60 characters.", "error")
        elif any(c.lower() == new_name.lower() and c != category_name for c in data["categories"]):
            flash("A category with this name already exists.", "error")
        else:
            data["categories"] = [new_name if c == category_name else c for c in data["categories"]]
            for product in data["products"]:
                if product.get("category", "General") == category_name:
                    product["category"] = new_name
            save_data(data)
            flash("Category renamed and linked products updated.")
    except StoreError as exc:
        logger.exception("Category rename failed")
        flash("Could not rename category: " + str(exc), "error")
    return redirect(url_for("admin_categories"))


@app.route("/admin/categories/delete/<path:category_name>", methods=["POST"])
@admin_required
def admin_delete_category(category_name):
    try:
        data = load_data()
        if category_name == "General":
            flash("The default General category cannot be deleted.", "error")
        elif category_name not in data["categories"]:
            flash("Category not found.", "error")
        else:
            category_products = [str(p.get("id", "")) for p in data["products"] if p.get("category", "General") == category_name]
            _trash_record(data, "categories", {"name": category_name, "product_ids": category_products}, "name", category_name)
            data["categories"] = [c for c in data["categories"] if c != category_name]
            for product in data["products"]:
                if product.get("category", "General") == category_name:
                    product["category"] = "General"
            save_data(data)
            flash("Category deleted. Existing products moved to General.")
    except StoreError as exc:
        logger.exception("Category deletion failed")
        flash("Could not delete category: " + str(exc), "error")
    return redirect(url_for("admin_categories"))


# ==========================================================
# DELIVERY TEAM - AUTO ASSIGNMENT
# ==========================================================

DELIVERY_TEAM_CONTENT = r"""
<div class="section-head"><div><h2>Delivery Team</h2><p>Manage delivery partners, assignments, salary and completed delivery earnings.</p></div><span class="badge">{{ people|length }} Partners</span></div>
<div class="settings-edit-launch" style="margin-bottom:18px"><div><strong>Delivery partner management</strong><p>Add a new team member or edit every profile and payment field in one popup.</p></div><button class="btn" type="button" id="openDeliveryAdd">＋ Add Delivery Partner</button></div>
<dialog id="deliveryPartnerDialog" class="asq-settings-dialog">
 <div class="asq-dialog-head"><strong id="deliveryDialogTitle">Add Delivery Partner</strong><button type="button" class="asq-dialog-close" id="closeDeliveryDialog" aria-label="Close">×</button></div>
 <div class="card" style="max-width:100%;margin:0"><form method="post" id="deliveryPartnerForm" action="{{ url_for('admin_delivery_team') }}" class="form-grid">
  <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
  <div class="field"><label>Full Name</label><input id="deliveryName" name="name" required maxlength="80" placeholder="Delivery partner name"></div>
  <div class="field"><label>Mobile Number</label><input id="deliveryPhone" name="phone" required maxlength="18" pattern="[0-9+() -]{10,18}" placeholder="Mobile number"></div>
  <div class="field"><label>Vehicle / Zone / Note</label><input id="deliveryVehicle" name="vehicle" maxlength="80" placeholder="Bike / Scooter / Zone"></div>
  <div class="field"><label>Monthly Salary (₹)</label><input id="deliverySalary" name="monthly_salary" type="number" min="0" step="0.01" value="0"></div>
  <div class="field"><label>Per Completed Delivery (₹)</label><input id="deliveryRate" name="per_delivery_rate" type="number" min="0" step="0.01" value="0"></div>
  <div class="field" style="grid-column:1/-1"><small class="muted-note">Changes are saved to the store database. Existing completed delivery and payment history is retained.</small></div>
  <div class="field" style="grid-column:1/-1;display:flex;gap:10px;flex-wrap:wrap"><button class="btn" id="deliverySaveButton">＋ Add Partner</button><button type="button" class="btn btn-outline" id="cancelDeliveryDialog">Cancel</button></div>
 </form></div>
</dialog>
<div class="table-wrap"><table><thead><tr><th>Partner</th><th>Contact</th><th>Active Load</th><th>Status</th><th>Action</th></tr></thead><tbody>
{% for p in people %}<tr><td><strong>{{ p.get('name','') }}</strong><br><span class="muted-note">{{ p.get('vehicle','') }}</span></td><td><a href="tel:{{ p.get('phone','') }}">{{ p.get('phone','') }}</a></td><td>{{ loads.get(p.get('id',''),0) }} active delivery(s)</td><td>{{ 'Active' if p.get('active',true) else 'Inactive' }}</td><td>
<div class="admin-actions" style="flex-wrap:wrap"><button class="btn btn-small btn-outline delivery-edit" type="button" data-name="{{ p.get('name','')|e }}" data-phone="{{ p.get('phone','')|e }}" data-vehicle="{{ p.get('vehicle','')|e }}" data-salary="{{ p.get('monthly_salary',0) }}" data-rate="{{ p.get('per_delivery_rate',0) }}" data-action="{{ url_for('admin_save_delivery_person', person_id=p.get('id','')) }}">✎ Edit</button>
<form method="post" action="{{ url_for('admin_toggle_delivery_person', person_id=p.get('id','')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">{{ 'Deactivate' if p.get('active',true) else 'Activate' }}</button></form></div></td></tr>
{% else %}<tr><td colspan="5">No delivery partners added yet. Add at least one active partner to enable automatic dispatch assignment.</td></tr>{% endfor %}
</tbody></table></div>
<div class="section-head" style="margin-top:22px"><div><h2>Delivery Earnings & Salary</h2><p>Completed deliveries are recorded automatically when an order is marked Delivered.</p></div></div>
<div class="toolbar"><label class="field" style="margin:0"><span>Year</span><select id="deliveryYear" class="sort-select" onchange="location.href='?year='+this.value+'&month='+document.getElementById('deliveryMonth').value">{% for y in payroll_years %}<option value="{{ y }}" {% if y==payroll_year %}selected{% endif %}>{{ y }}</option>{% endfor %}</select></label><label class="field" style="margin:0"><span>Month</span><select id="deliveryMonth" class="sort-select" onchange="location.href='?year='+document.getElementById('deliveryYear').value+'&month='+this.value">{% for m in range(1,13) %}<option value="{{ m }}" {% if m==payroll_month %}selected{% endif %}>{{ month_names[m-1] }}</option>{% endfor %}</select></label></div>
<div class="table-wrap"><table><thead><tr><th>Partner</th><th>Completed Deliveries</th><th>Delivery Earnings</th><th>Monthly Salary</th><th>Paid</th><th>Balance Due</th><th>Record Payment</th></tr></thead><tbody>
{% for p in people %}<tr><td><strong>{{ p.get('name','') }}</strong><br><span class="muted-note">{{ p.get('phone','') }}</span></td><td>{{ payroll.get(p.get('id',''),{}).get('count',0) }}</td><td>{{ payroll.get(p.get('id',''),{}).get('earned',0)|money }}</td><td>{{ p.get('monthly_salary',0)|money }}</td><td>{{ payroll.get(p.get('id',''),{}).get('paid',0)|money }}</td><td><strong>{{ payroll.get(p.get('id',''),{}).get('due',p.get('monthly_salary',0))|money }}</strong></td><td><button type="button" class="btn btn-small btn-outline delivery-payment-open" data-person-id="{{ p.get('id','') }}" data-person-name="{{ p.get('name','')|e }}" data-due="{{ payroll.get(p.get('id',''),{}).get('due',p.get('monthly_salary',0)) }}">＋ Record Payment</button></td></tr>{% endfor %}
</tbody></table></div>
<dialog id="deliveryPaymentDialog" class="asq-settings-dialog" style="max-width:560px"><div class="asq-dialog-head"><strong>Record Salary / Delivery Payment</strong><button type="button" class="asq-dialog-close" id="closeDeliveryPayment" aria-label="Close">×</button></div><div class="card" style="max-width:100%;margin:0"><form method="post" action="{{ url_for('admin_record_delivery_payment') }}" id="deliveryPaymentForm"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="person_id" id="deliveryPaymentPersonId"><input type="hidden" name="year" value="{{ payroll_year }}"><input type="hidden" name="month" value="{{ payroll_month }}"><div class="field"><label>Delivery Partner</label><input id="deliveryPaymentPersonName" readonly></div><div class="field"><label>Payment Period</label><input value="{{ month_names[payroll_month-1] }} {{ payroll_year }}" readonly></div><div class="field"><label>Outstanding Balance (₹)</label><input id="deliveryPaymentDue" readonly></div><div class="field"><label>Amount Being Paid (₹)</label><input name="amount" id="deliveryPaymentAmount" type="number" min="0.01" step="0.01" required placeholder="Enter amount paid"></div><div class="field"><label>Payment Note (optional)</label><input name="note" maxlength="160" placeholder="e.g. Cash / UPI reference / part payment"></div><p class="muted-note">Enter the amount actually paid. You can record a part payment now and the remaining balance later.</p><div class="admin-actions"><button class="btn">Save Payment</button><button type="button" class="btn btn-outline" id="cancelDeliveryPayment">Cancel</button></div></form></div></dialog>
<div class="card" style="margin-top:18px"><strong>How automatic assignment works</strong><p class="muted-note">The system assigns the active delivery partner with the fewest orders currently marked Out for Delivery. Delivered and cancelled orders do not count toward active load. No live GPS tracking is enabled.</p></div>
<script>
(function(){const d=document.getElementById('deliveryPartnerDialog'),form=document.getElementById('deliveryPartnerForm');if(!d||!form)return;
const fields={name:document.getElementById('deliveryName'),phone:document.getElementById('deliveryPhone'),vehicle:document.getElementById('deliveryVehicle'),salary:document.getElementById('deliverySalary'),rate:document.getElementById('deliveryRate')};
const title=document.getElementById('deliveryDialogTitle'),save=document.getElementById('deliverySaveButton');
function openAdd(){form.action="{{ url_for('admin_delivery_team') }}";form.reset();fields.salary.value='0';fields.rate.value='0';title.textContent='Add Delivery Partner';save.textContent='＋ Add Partner';d.showModal();}
document.getElementById('openDeliveryAdd').addEventListener('click',openAdd);
document.querySelectorAll('.delivery-edit').forEach(btn=>btn.addEventListener('click',()=>{form.action=btn.dataset.action;fields.name.value=btn.dataset.name||'';fields.phone.value=btn.dataset.phone||'';fields.vehicle.value=btn.dataset.vehicle||'';fields.salary.value=btn.dataset.salary||'0';fields.rate.value=btn.dataset.rate||'0';title.textContent='Edit Delivery Partner';save.textContent='Save Changes';d.showModal();}));
const close=()=>{if(d.open)d.close();};document.getElementById('closeDeliveryDialog').addEventListener('click',close);document.getElementById('cancelDeliveryDialog').addEventListener('click',close);d.addEventListener('click',e=>{if(e.target===d)close();});
const payDialog=document.getElementById('deliveryPaymentDialog');if(payDialog){const payClose=()=>{if(payDialog.open)payDialog.close();};document.querySelectorAll('.delivery-payment-open').forEach(btn=>btn.addEventListener('click',()=>{document.getElementById('deliveryPaymentPersonId').value=btn.dataset.personId||'';document.getElementById('deliveryPaymentPersonName').value=btn.dataset.personName||'';const due=Math.max(0,Number(btn.dataset.due||0));document.getElementById('deliveryPaymentDue').value=due.toFixed(2);document.getElementById('deliveryPaymentAmount').value=due>0?due.toFixed(2):'';payDialog.showModal();}));document.getElementById('closeDeliveryPayment').addEventListener('click',payClose);document.getElementById('cancelDeliveryPayment').addEventListener('click',payClose);payDialog.addEventListener('click',e=>{if(e.target===payDialog)payClose();});}
})();
</script>
"""

@app.route("/admin/delivery-team", methods=["GET", "POST"])
@admin_required
def admin_delivery_team():
    try:
        data = load_data()
        if request.method == "POST":
            name = request.form.get("name", "").strip()
            phone = request.form.get("phone", "").strip()
            vehicle = request.form.get("vehicle", "").strip()
            if not name or not re.fullmatch(r"[0-9+() -]{10,18}", phone):
                flash("Enter a delivery partner name and valid phone number.", "error")
            elif any(normalise_phone(p.get("phone")) == normalise_phone(phone) for p in data.get("delivery_persons", [])):
                flash("This delivery partner phone number already exists.", "error")
            else:
                data.setdefault("delivery_persons", []).append({
                    "id": uuid.uuid4().hex, "name": name, "phone": phone,
                    "vehicle": vehicle, "active": True,
                    "monthly_salary": max(0.0, float(request.form.get("monthly_salary", "0") or 0)),
                    "per_delivery_rate": max(0.0, float(request.form.get("per_delivery_rate", "0") or 0)),
                    "created_at": india_now().isoformat(timespec="seconds")
                })
                save_data(data)
                flash("Delivery partner added. Future dispatches will use automatic assignment.")
                return redirect(url_for("admin_delivery_team"))
        loads = {}
        for person in data.get("delivery_persons", []):
            pid = str(person.get("id", ""))
            loads[pid] = sum(1 for order in data.get("orders", [])
                             if str(order.get("delivery_person_id", "")) == pid
                             and order.get("status") == "Out for Delivery")
        now = india_now()
        try: payroll_year = int(request.args.get("year", now.year))
        except (TypeError, ValueError): payroll_year = now.year
        try: payroll_month = int(request.args.get("month", now.month))
        except (TypeError, ValueError): payroll_month = now.month
        if payroll_month not in range(1,13): payroll_month = now.month
        payroll = {}
        for person in data.get("delivery_persons", []):
            pid = str(person.get("id", "")); ledger = [x for x in data.get("delivery_ledger", []) if str(x.get("person_id")) == pid and str(x.get("year")) == str(payroll_year) and int(x.get("month",0) or 0) == payroll_month]
            paid = sum(float(x.get("amount",0) or 0) for x in data.get("delivery_payments", []) if str(x.get("person_id")) == pid and str(x.get("year")) == str(payroll_year) and int(x.get("month",0) or 0) == payroll_month)
            earned = sum(float(x.get("amount",0) or 0) for x in ledger)
            base_salary = max(0.0, float(person.get("monthly_salary", 0) or 0))
            payroll[pid] = {"count":len(ledger),"earned":earned,"paid":paid,"due":max(0.0,base_salary+earned-paid)}
        years = {now.year}
        for row in data.get("delivery_ledger", []):
            try: years.add(int(row.get("year", now.year)))
            except (TypeError, ValueError): pass
        return admin_page("Delivery Team", DELIVERY_TEAM_CONTENT,
                          people=list(reversed(data.get("delivery_persons", []))), loads=loads,
                          payroll=payroll, payroll_year=payroll_year, payroll_month=payroll_month,
                          payroll_years=sorted(years, reverse=True),
                          month_names=["January","February","March","April","May","June","July","August","September","October","November","December"])
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Delivery team management failed")
        flash("Could not load or save delivery team: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))


@app.route("/admin/delivery-team/toggle/<person_id>", methods=["POST"])
@admin_required
def admin_toggle_delivery_person(person_id):
    try:
        data = load_data()
        person = next((p for p in data.get("delivery_persons", []) if str(p.get("id")) == str(person_id)), None)
        if not person:
            flash("Delivery partner not found.", "error")
        else:
            person["active"] = not bool(person.get("active", True))
            reassigned = 0
            if not person["active"]:
                for active_order in data.get("orders", []):
                    if (str(active_order.get("delivery_person_id", "")) == str(person_id)
                            and active_order.get("status") == "Out for Delivery"):
                        if assign_delivery_person(data, active_order):
                            active_order.setdefault("status_history", []).append({
                                "status": active_order.get("status", "Out for Delivery"),
                                "at": india_now().isoformat(timespec="seconds"),
                                "note": "Delivery partner automatically reassigned to " + active_order.get("delivery_person_name", "")
                            })
                            reassigned += 1
                        else:
                            active_order["delivery_assignment_status"] = "Needs reassignment"
                            active_order["delivery_person_id"] = ""
                            active_order["delivery_person_name"] = ""
                            active_order["delivery_person_phone"] = ""
            save_data(data)
            message = "Delivery partner " + ("activated." if person["active"] else "deactivated.")
            if reassigned:
                message += f" {reassigned} active delivery order(s) automatically reassigned."
            flash(message)
    except StoreError as exc:
        logger.exception("Delivery partner status update failed")
        flash("Could not update delivery partner: " + str(exc), "error")
    return redirect(url_for("admin_delivery_team"))


@app.route("/admin/delivery-team/save/<person_id>", methods=["POST"])
@admin_required
def admin_save_delivery_person(person_id):
    try:
        data = load_data()
        person = next((x for x in data.get("delivery_persons", []) if str(x.get("id")) == str(person_id)), None)
        if not person:
            flash("Delivery partner not found.", "error")
        else:
            name = request.form.get("name", person.get("name", "")).strip()[:80]
            phone = request.form.get("phone", person.get("phone", "")).strip()[:18]
            duplicate = any(x is not person and normalise_phone(x.get("phone")) == normalise_phone(phone) for x in data.get("delivery_persons", []))
            if not name or not re.fullmatch(r"[0-9+() -]{10,18}", phone) or duplicate:
                raise ValueError("Enter a partner name and a unique valid mobile number.")
            person["name"] = name
            person["phone"] = phone
            person["vehicle"] = request.form.get("vehicle", person.get("vehicle", "")).strip()[:80]
            person["monthly_salary"] = max(0.0, float(request.form.get("monthly_salary", person.get("monthly_salary", 0)) or 0))
            person["per_delivery_rate"] = max(0.0, float(request.form.get("per_delivery_rate", person.get("per_delivery_rate", 0)) or 0))
            save_data(data); flash("Delivery partner details and pay rates updated.")
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Delivery partner edit failed"); flash("Could not update partner: " + str(exc), "error")
    return redirect(url_for("admin_delivery_team"))

@app.route("/admin/delivery-team/payment", methods=["POST"])
@admin_required
def admin_record_delivery_payment():
    try:
        data = load_data(); pid = request.form.get("person_id", "")
        person = next((x for x in data.get("delivery_persons", []) if str(x.get("id")) == pid), None)
        amount = float(request.form.get("amount", "0"))
        year = int(request.form.get("year", india_now().year)); month = int(request.form.get("month", india_now().month))
        if not person or amount <= 0 or month not in range(1,13) or year not in range(2000,2101): raise ValueError("Invalid partner or payment details.")
        data.setdefault("delivery_payments", []).append({"id":uuid.uuid4().hex,"person_id":pid,"person_name":person.get("name",""),"amount":amount,"year":year,"month":month,"note":request.form.get("note","").strip()[:160],"paid_at":india_now().isoformat(timespec="seconds")})
        save_data(data); flash("Salary / delivery payment recorded.")
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Delivery payment record failed"); flash("Could not record payment: " + str(exc), "error")
    return redirect(url_for("admin_delivery_team", year=request.form.get("year",india_now().year), month=request.form.get("month",india_now().month)))


# ==========================================================
# RETURNS / REFUNDS MANAGEMENT
# ==========================================================

RETURNS_CONTENT = r"""
<div class="section-head"><div><h2>Returns & Refunds</h2><p>Review cancellations, returns, damage reports and refund requests.</p></div></div>
<div class="admin-actions" style="margin-bottom:16px">
<a class="btn btn-small btn-outline" href="{{ url_for('admin_returns') }}">All Requests</a>
<a class="btn btn-small btn-outline" href="{{ url_for('admin_returns', type='cancelled') }}">Cancellations</a>
<a class="btn btn-small btn-outline" href="{{ url_for('admin_returns', type='returns') }}">Returns</a>
<a class="btn btn-small btn-outline" href="{{ url_for('admin_returns', type='refunds') }}">Refunds</a>
<a class="btn btn-small btn-outline" href="{{ url_for('admin_returns', type='damage') }}">Damaged / Replacement</a>
</div>
<div class="table-wrap"><table><thead><tr><th>Order</th><th>Customer</th><th>Items</th><th>Request / Status</th><th>Update</th></tr></thead><tbody>
{% for o in orders %}
<tr>
<td><strong>{{ o.get('id','—') }}</strong><br>{{ o.get('date','') }}</td>
<td>{{ o.get('customer_name','—') }}<br>{{ o.get('phone','—') }}<br>
{% if o.get('phone') %}<a href="tel:{{ o.phone }}">Call</a>{% endif %} · {% if o.get('email') %}<a href="mailto:{{ o.email }}">Email</a>{% endif %}<br>
{{ o.get('address','') }}</td>
<td>{% for item in o.get('items',[]) %}{{ item.get('name','Item') }} × {{ item.get('quantity',0) }}<br>{% endfor %}</td>
<td><strong>{{ o.get('status','Pending') }}</strong><br>{{ o.get('return_reason',o.get('cancel_reason','—')) }}
{% if o.get('return_image_url') %}<br><a target="_blank" rel="noopener" href="{{ o.return_image_url }}"><img src="{{ o.return_image_url|image_src('240') }}" alt="Customer return evidence" loading="lazy" style="width:90px;height:70px;object-fit:cover;border-radius:8px;margin-top:7px"> View photo</a>{% endif %}</td>
<td><form method="post" action="{{ url_for('admin_update_order', order_id=o.id) }}">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<select class="status-select" name="status">{% for s in statuses %}<option value="{{ s }}" {% if o.get('status') == s %}selected{% endif %}>{{ s }}</option>{% endfor %}</select>
<button class="btn btn-small">Save</button></form></td>
</tr>
{% else %}<tr><td colspan="5">No return, refund, damage or cancellation requests.</td></tr>{% endfor %}
</tbody></table></div>
"""

@app.route("/admin/returns")
@admin_required
def admin_returns():
    try:
        data = load_data()
        buckets = {
            "cancelled": {"Cancelled"},
            "returns": {"Return Requested", "Returned"},
            "refunds": {"Refund Requested", "Refunded"},
            "damage": {"Damaged", "Replacement Requested", "Replaced"}
        }
        selected = request.args.get("type", "").strip().lower()
        relevant = [o for o in data["orders"] if o.get("status") in (
            "Cancelled", "Return Requested", "Returned", "Refund Requested",
            "Refunded", "Damaged", "Replacement Requested", "Replaced"
        )]
        if selected in buckets:
            relevant = [o for o in relevant if o.get("status") in buckets[selected]]
        return admin_page("Returns & Refunds", RETURNS_CONTENT,
                          orders=list(reversed(relevant)), statuses=ORDER_STATUSES)
    except StoreError as exc:
        logger.exception("Returns page load failed")
        flash("Could not load return/refund records: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))


# ==========================================================
# INVENTORY MANAGEMENT
# ==========================================================

INVENTORY_CONTENT = r"""
<div class="section-head">
    <div><h2>Inventory Management</h2><p>Monitor stock and spot items that need replenishment.</p></div>
    <a class="btn btn-outline" href="{{ url_for('admin_export', export_type='inventory') }}">↓ Export Stock CSV</a>
</div>
<div class="grid-3" style="margin-bottom:16px">
 <div class="stat-card"><div class="stat-label">Total SKUs</div><div class="stat-value">{{ products|length }}</div></div>
 <div class="stat-card"><div class="stat-label">Low Stock</div><div class="stat-value" id="inventoryLowStockCount">{{ low_stock_count }}</div></div>
 <div class="stat-card"><div class="stat-label">Out of Stock</div><div class="stat-value" id="inventoryOutOfStockCount">{{ out_of_stock_count }}</div></div>
</div>
<div class="toolbar">
 <input id="inventorySearch" class="category-select" style="flex:1" placeholder="Search inventory…" oninput="filterInventory()">
 <select id="inventoryState" class="sort-select" onchange="filterInventory()"><option value="">All stock states</option><option value="low">Low stock</option><option value="out">Out of stock</option><option value="available">In stock</option></select>
</div>
<div class="table-wrap">
<table>
<thead><tr><th>Product</th><th>Category</th><th>Current Stock</th><th>Stock Status</th><th>Quick Update</th></tr></thead>
<tbody>
{% for p in products %}
<tr class="inventory-row" data-product-id="{{ p.id }}" data-search="{{ (p.get('name','') ~ ' ' ~ p.get('category',''))|lower }}" data-stock="{{ p.get('stock',0)|int }}" data-threshold="{{ low_stock_threshold|int }}">
<td>{{ p.name }}</td>
<td>{{ p.get('category','General') }}</td>
<td class="inventory-current-stock">{{ p.get('stock',0) }}</td>
<td class="inventory-stock-status">
{% if p.get('stock',0)|int == 0 %}
<span class="badge badge-red">Out of Stock</span>
{% elif p.get('stock',0)|int <= low_stock_threshold|int %}
<span class="badge badge-orange">Low Stock</span>
{% else %}
<span class="badge">In Stock</span>
{% endif %}
</td>
<td><button type="button" class="btn btn-small btn-outline inventory-quick-open" data-product="{{ p.get('name','')|e }}" data-stock="{{ p.get('stock',0) }}" data-action="{{ url_for('admin_update_stock', product_id=p.id) }}">✎ Update Stock</button></td>
</tr>
{% else %}
<tr><td colspan="5">No products found.</td></tr>
{% endfor %}
</tbody>
</table>
</div>
<dialog id="inventoryQuickDialog" class="asq-settings-dialog" style="max-width:520px"><div class="asq-dialog-head"><strong>Quick Stock Update</strong><button type="button" class="asq-dialog-close" id="closeInventoryQuick" aria-label="Close">×</button></div><div class="card" style="max-width:100%;margin:0"><form method="post" id="inventoryQuickForm"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="return_to" value="inventory"><div class="field"><label>Product</label><input id="inventoryProductName" readonly></div><div class="field"><label>Current Stock</label><input id="inventoryCurrentStock" readonly></div><div class="field"><label>New Available Quantity</label><div class="admin-actions"><button type="button" class="btn btn-outline" id="inventoryStockMinus" aria-label="Decrease stock">−</button><input id="inventoryNewStock" name="stock" type="number" min="0" max="1000000" step="1" required style="max-width:170px;text-align:center"><button type="button" class="btn btn-outline" id="inventoryStockPlus" aria-label="Increase stock">＋</button></div><small class="muted-note">Set the final quantity currently available in your store.</small></div><div class="admin-actions"><button class="btn">Save Stock</button><button type="button" class="btn btn-outline" id="cancelInventoryQuick">Cancel</button></div></form></div></dialog>
<script>
function filterInventory(){
 const q=(document.getElementById('inventorySearch').value||'').toLowerCase();
 const s=document.getElementById('inventoryState').value;
 document.querySelectorAll('.inventory-row').forEach(row=>{
  const n=Number(row.dataset.stock||0),t=Number(row.dataset.threshold||5);
  const state=!s||(s==='low'&&n>0&&n<=t)||(s==='out'&&n<=0)||(s==='available'&&n>0);
  row.style.display=(row.dataset.search||'').includes(q)&&state?'':'none';
 });
 const rows=[...document.querySelectorAll('.inventory-row')];
 const low=rows.filter(r=>Number(r.dataset.stock||0)>0&&Number(r.dataset.stock||0)<=Number(r.dataset.threshold||5)).length;
 const out=rows.filter(r=>Number(r.dataset.stock||0)<=0).length;
 const lowEl=document.getElementById('inventoryLowStockCount'),outEl=document.getElementById('inventoryOutOfStockCount');
 if(lowEl)lowEl.textContent=low;if(outEl)outEl.textContent=out;
}
(function(){const d=document.getElementById('inventoryQuickDialog'),f=document.getElementById('inventoryQuickForm');if(!d||!f)return;const name=document.getElementById('inventoryProductName'),current=document.getElementById('inventoryCurrentStock'),value=document.getElementById('inventoryNewStock');let activeRow=null,activeButton=null;document.querySelectorAll('.inventory-quick-open').forEach(btn=>btn.addEventListener('click',()=>{f.action=btn.dataset.action;name.value=btn.dataset.product||'';current.value=btn.dataset.stock||'0';value.value=btn.dataset.stock||'0';activeRow=btn.closest('.inventory-row');activeButton=btn;d.showModal();}));const close=()=>{if(d.open)d.close();};document.getElementById('closeInventoryQuick').addEventListener('click',close);document.getElementById('cancelInventoryQuick').addEventListener('click',close);document.getElementById('inventoryStockMinus').addEventListener('click',()=>value.value=String(Math.max(0,Number(value.value||0)-1)));document.getElementById('inventoryStockPlus').addEventListener('click',()=>value.value=String(Math.min(1000000,Number(value.value||0)+1)));f.addEventListener('submit',async e=>{e.preventDefault();const submit=f.querySelector('button[type="submit"],button:not([type])');const next=Number(value.value);if(!Number.isInteger(next)||next<0||next>1000000){alert('Enter a valid stock quantity.');return;}if(submit){submit.disabled=true;submit.textContent='Saving…';}try{const response=await fetch(f.action,{method:'POST',body:new URLSearchParams(new FormData(f)),credentials:'same-origin',headers:{'X-Requested-With':'XMLHttpRequest','Accept':'application/json'}});const result=await response.json();if(!response.ok||!result.success)throw new Error(result.error||'Stock could not be saved.');if(activeRow){activeRow.dataset.stock=String(result.stock);activeRow.querySelector('.inventory-current-stock').textContent=result.stock;const cell=activeRow.querySelector('.inventory-stock-status'),t=Number(activeRow.dataset.threshold||5);cell.innerHTML=result.stock===0?'<span class="badge badge-red">Out of Stock</span>':result.stock<=t?'<span class="badge badge-orange">Low Stock</span>':'<span class="badge">In Stock</span>';if(activeButton)activeButton.dataset.stock=String(result.stock);}current.value=result.stock;close();filterInventory();}catch(err){alert(err.message||'Stock update failed. Your previous stock value is unchanged.');}finally{if(submit){submit.disabled=false;submit.textContent='Save Stock';}}});d.addEventListener('click',e=>{if(e.target===d)close();});})();
</script>
"""


@app.route("/admin/inventory")
@admin_required
def admin_inventory():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    return admin_page(
        "Inventory",
        INVENTORY_CONTENT,
        products=data["products"],
        low_stock_threshold=get_low_stock_threshold(data),
        low_stock_count=sum(1 for p in data["products"] if 0 < int(p.get("stock", 0)) <= get_low_stock_threshold(data)),
        out_of_stock_count=sum(1 for p in data["products"] if int(p.get("stock", 0)) <= 0)
    )


# ==========================================================
# PAYMENT MANAGEMENT
# ==========================================================

PAYMENT_CONTENT = r"""
<div class="section-head">
    <div><h2>Payments</h2><p>Review payment records, compare periods and update payment status.</p></div>
</div>
<div class="grid-3" style="margin-bottom:16px">
 <div class="stat-card"><div class="stat-label">Records in view</div><div class="stat-value">{{ payments|length }}</div></div>
 <div class="stat-card"><div class="stat-label">Paid total</div><div class="stat-value">{{ paid_total|money }}</div></div>
 <div class="stat-card"><div class="stat-label">Pending total</div><div class="stat-value">{{ pending_total|money }}</div></div>
</div>
<form class="toolbar period-filter-bar" method="get" action="{{ url_for('admin_payments') }}" data-auto-period-filter>
 <label class="filter-field"><span>Year</span><select name="year" class="sort-select" data-auto-period-change aria-label="Filter by year">{% for y in years %}<option value="{{ y }}" {% if selected_year == y %}selected{% endif %}>{{ y }}</option>{% endfor %}<option value="0" {% if selected_year == 0 %}selected{% endif %}>All years</option></select></label>
 <label class="filter-field"><span>Month</span><select name="month" class="sort-select" data-auto-period-change aria-label="Filter by month"><option value="0" {% if selected_month == 0 %}selected{% endif %}>All months</option>{% for m in range(1,13) %}<option value="{{ m }}" {% if selected_month == m %}selected{% endif %}>{{ ['January','February','March','April','May','June','July','August','September','October','November','December'][m-1] }}</option>{% endfor %}</select></label>
 <a class="btn btn-small btn-outline" href="{{ url_for('admin_payments') }}" data-period-reset>↺ Reset</a>
 <input id="paymentSearch" class="category-select" style="flex:1;min-width:170px" placeholder="Search order ID or method…" oninput="filterPayments()">
 <select id="paymentStatusFilter" class="sort-select" onchange="filterPayments()"><option value="">All statuses</option>{% for s in payment_statuses %}<option value="{{ s|lower }}">{{ s }}</option>{% endfor %}</select>
 <select id="paymentMethodFilter" class="sort-select" onchange="filterPayments()"><option value="">All methods</option>{% for method in payment_methods %}<option value="{{ method|lower }}">{{ method }}</option>{% endfor %}</select>
</form>
<div class="table-wrap"><table>
<thead><tr><th>Order ID / Date</th><th>Amount</th><th>Method</th><th>Status</th><th>Update</th></tr></thead>
<tbody>
{% for payment in payments %}
<tr class="admin-payment-row" data-search="{{ (payment.order_id ~ ' ' ~ payment.method)|lower }}" data-status="{{ payment.status|lower }}" data-method="{{ payment.method|lower }}">
<td><strong>{{ payment.order_id }}</strong><br><span class="muted-note">{{ payment.get('date','—') }}</span></td>
<td>{{ payment.amount|money }}</td><td>{{ payment.method }}</td><td>{{ payment.status }}</td>
<td><form method="post" action="{{ url_for('admin_payment_update', order_id=payment.order_id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><select name="status" class="status-select">{% for s in payment_statuses %}<option value="{{ s }}" {% if payment.status == s %}selected{% endif %}>{{ s }}</option>{% endfor %}</select><button class="btn btn-small">Update</button></form></td>
</tr>
{% else %}<tr><td colspan="5">No payment records available for this period.</td></tr>{% endfor %}
</tbody></table></div>
<script>function filterPayments(){const q=(document.getElementById('paymentSearch').value||'').trim().toLowerCase(),s=(document.getElementById('paymentStatusFilter').value||'').toLowerCase(),m=(document.getElementById('paymentMethodFilter').value||'').toLowerCase();document.querySelectorAll('.admin-payment-row').forEach(r=>r.style.display=(r.dataset.search||'').includes(q)&&(!s||r.dataset.status===s)&&(!m||r.dataset.method===m)?'':'none');}</script>
"""

@app.route("/admin/payments")
@admin_required
def admin_payments():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    order_dates = {str(o.get("id")): (o.get("date") or o.get("created_at")) for o in data.get("orders", [])}
    payment_rows = []
    for payment in data.get("payments", []):
        row = dict(payment)
        row["date"] = row.get("date") or order_dates.get(str(row.get("order_id", "")), "")
        payment_rows.append(row)
    filtered_payments, years, selected_year, selected_month = _period_filter_context(payment_rows)
    paid_total = sum(float(p.get("amount", 0) or 0) for p in filtered_payments if str(p.get("status", "")).casefold() == "paid")
    pending_total = sum(float(p.get("amount", 0) or 0) for p in filtered_payments if str(p.get("status", "")).casefold() == "pending")
    methods = sorted({str(p.get("method", "Other")).strip() or "Other" for p in filtered_payments}, key=str.casefold)
    return admin_page(
        "Payments", PAYMENT_CONTENT, payments=list(reversed(filtered_payments)),
        payment_statuses=["Pending", "Paid", "Failed", "Refunded", "Cash on Delivery"],
        payment_methods=methods, paid_total=paid_total, pending_total=pending_total,
        years=years, selected_year=selected_year, selected_month=selected_month
    )


@app.route("/admin/payments/update/<order_id>", methods=["POST"])
@admin_required
def admin_payment_update(order_id):
    status = request.form.get("status", "")

    allowed = ["Pending", "Paid", "Failed", "Refunded", "Cash on Delivery"]

    if status not in allowed:
        flash("Invalid payment status.", "error")
        return redirect(url_for("admin_payments"))

    try:
        data = load_data()

        payment = next(
            (p for p in data["payments"] if str(p.get("order_id")) == order_id),
            None
        )

        order = next(
            (o for o in data["orders"] if str(o.get("id")) == order_id),
            None
        )

        if payment:
            payment["status"] = status

        if order:
            order["payment_status"] = status

        if not payment and not order:
            flash("Payment record not found.", "error")
        else:
            save_data(data)
            flash("Payment status updated.")

    except StoreError as exc:
        logger.exception("Payment update failed")
        flash("Could not update payment: " + str(exc), "error")

    return redirect(url_for("admin_payments"))


# ==========================================================
# REPORTS
# ==========================================================

REPORT_CONTENT = r"""
<div class="section-head">
    <div><h2>Store Reports</h2><p>Summary of store performance for the selected period.</p></div>
</div>
<form class="toolbar period-filter-bar" method="get" action="{{ url_for('admin_reports') }}" data-auto-period-filter>
 <label class="filter-field"><span>Year</span><select name="year" class="sort-select" data-auto-period-change aria-label="Filter by year">{% for y in years %}<option value="{{ y }}" {% if selected_year == y %}selected{% endif %}>{{ y }}</option>{% endfor %}<option value="0" {% if selected_year == 0 %}selected{% endif %}>All years</option></select></label>
 <label class="filter-field"><span>Month</span><select name="month" class="sort-select" data-auto-period-change aria-label="Filter by month"><option value="0" {% if selected_month == 0 %}selected{% endif %}>All months</option>{% for m in range(1,13) %}<option value="{{ m }}" {% if selected_month == m %}selected{% endif %}>{{ ['January','February','March','April','May','June','July','August','September','October','November','December'][m-1] }}</option>{% endfor %}</select></label>
 <a class="btn btn-small btn-outline" href="{{ url_for('admin_reports') }}" data-period-reset>↺ Reset</a>
 <span class="muted-note">{{ total_orders }} orders included in this report</span>
</form>
<div class="grid-3">
    <div class="stat-card">
        <div class="stat-label">Total Order Value</div>
        <div class="stat-value" data-dashboard-stat="sales">{{ sales|money }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-label">Total Orders</div>
        <div class="stat-value">{{ total_orders }}</div>
    </div>
    <div class="stat-card">
        <div class="stat-label">Delivered Orders</div>
        <div class="stat-value">{{ delivered }}</div>
    </div>
</div>

<div class="grid-3" style="margin-top:18px">
 <div class="stat-card"><div class="stat-label">Items Sold</div><div class="stat-value">{{ units_sold }}</div></div>
 <div class="stat-card"><div class="stat-label">Pending Payment Value</div><div class="stat-value">{{ pending_payment_value|money }}</div></div>
 <div class="stat-card"><div class="stat-label">Active Categories</div><div class="stat-value">{{ category_count }}</div></div>
</div>
<div class="section-head"><h2>Top Selling Products</h2></div>
<div class="table-wrap"><table><thead><tr><th>Product</th><th>Units Sold</th><th>Sales Value</th></tr></thead><tbody>
{% for item in top_products %}<tr><td>{{ item.name }}</td><td>{{ item.quantity }}</td><td>{{ item.sales|money }}</td></tr>{% else %}<tr><td colspan="3">No completed sales data yet.</td></tr>{% endfor %}
</tbody></table></div>
<div class="section-head"><h2>Order Summary</h2><a class="btn btn-outline" href="{{ url_for('admin_export', export_type='orders') }}">↓ Download CSV</a></div>
<div class="table-wrap">
<table>
<thead><tr><th>Status</th><th>Number of Orders</th></tr></thead>
<tbody>
{% for status,count in status_counts.items() %}
<tr><td>{{ status }}</td><td>{{ count }}</td></tr>
{% endfor %}
</tbody>
</table>
</div>
"""


@app.route("/admin/reports")
@admin_required
def admin_reports():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)

    orders_list, years, selected_year, selected_month = _period_filter_context(data.get("orders", []))
    counts = {}
    product_summary = {}
    units_sold = 0
    pending_payment_value = 0.0

    for order in orders_list:
        status = order.get("status", "Pending")
        counts[status] = counts.get(status, 0) + 1
        if status == "Cancelled":
            continue
        if str(order.get("payment_status", "")).lower() == "pending":
            try:
                pending_payment_value += float(order.get("total", 0) or 0)
            except (TypeError, ValueError):
                pass
        for item in order.get("items", []):
            name = str(item.get("name", "Product"))[:120]
            try:
                quantity = max(0, int(item.get("quantity", 0)))
                price = max(0.0, float(item.get("price", 0)))
            except (TypeError, ValueError):
                continue
            if quantity <= 0:
                continue
            summary = product_summary.setdefault(name, {"name": name, "quantity": 0, "sales": 0.0})
            summary["quantity"] += quantity
            summary["sales"] += price * quantity
            units_sold += quantity

    top_products = sorted(product_summary.values(), key=lambda item: (item["quantity"], item["sales"]), reverse=True)[:10]
    return admin_page(
        "Reports",
        REPORT_CONTENT,
        sales=sum(float(o.get("total", 0) or 0) for o in orders_list),
        total_orders=len(orders_list),
        delivered=counts.get("Delivered", 0),
        status_counts=counts,
        units_sold=units_sold,
        pending_payment_value=pending_payment_value,
        category_count=len(data.get("categories", [])),
        top_products=top_products,
        years=years, selected_year=selected_year, selected_month=selected_month
    )



# ==========================================================
# STORE SETTINGS (UPI QR) AND CUSTOMER DIRECTORY
# ==========================================================

SETTINGS_CONTENT = r"""
<div class="section-head"><div><h2>Store Settings & Branding</h2><p>Manage your store identity, contact details, payments and delivery preferences.</p></div></div>
<div class="settings-edit-launch">
 <div><strong>Store configuration</strong><p>Update your store name, logo, banner, payment details and delivery settings in one place.</p></div>
 <button class="btn" type="button" id="openSettingsEditor">✎ Edit Store Settings</button>
</div>
<div class="card" style="max-width:900px"><form method="post" id="settingsForm"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<h3>Business Modules</h3><p class="muted-note">Enable only the sections your store currently offers. Enabled modules appear on the customer storefront and in the management shortcuts below.</p><div class="form-grid" style="margin-bottom:20px">
{% set bm = settings.get('business_modules', {}) %}
{% for key,label in [('products','Products / Shopping'),('services','Services'),('printing','Printing & Document Services'),('reels','Reels / Video Showcase'),('custom_forms','Custom Enquiry Forms')] %}<label class="filter-check" style="display:flex;align-items:center;gap:9px;padding:12px;border:1px solid var(--border);border-radius:12px"><input type="checkbox" name="module_{{ key }}" value="yes" style="width:auto" {% if bm.get(key, key == 'products') %}checked{% endif %}> {{ label }}</label>{% endfor %}
</div><div class="admin-actions" style="margin-bottom:18px"><a class="btn btn-outline btn-small" href="{{ url_for('admin_business_content') }}">Manage Services, Reels & Forms</a><a class="btn btn-outline btn-small" href="{{ url_for('home') }}" target="_blank">Preview Storefront ↗</a></div>
<h3>Branding & Store Information</h3><div class="form-grid">
<div class="field"><label>Store Name</label><input name="store_name" value="{{ settings.get('store_name','A SQUARE SUPERMART') }}" maxlength="100" required></div>
<div class="field"><label>Display Name (automatically follows Store Name)</label><input name="brand_name" value="{{ settings.get('store_name','A SQUARE SUPERMART') }}" maxlength="100" readonly><small class="muted-note">Change the Store Name above; the header, splash screen and invoice branding will follow it automatically.</small></div>
<div class="field"><label>Brand Tagline</label><input name="brand_tagline" value="{{ settings.get('brand_tagline','SUPERMART') }}" maxlength="120"></div>
<div class="field"><label>Store Phone Number</label><input name="store_phone" value="{{ settings.get('store_phone','') }}" maxlength="30"></div>
<div class="field"><label>Store Email</label><input type="email" name="store_email" value="{{ settings.get('store_email','') }}" maxlength="120"></div>
<div class="field"><label>Opening Hours</label><input name="store_hours" value="{{ settings.get('store_hours','') }}" placeholder="Mon–Sat, 9 AM–9 PM"></div></div>
<div class="form-grid">
 <div class="field"><label>Store Logo</label><input type="file" id="storeLogoFile" accept="image/png,image/jpeg,image/webp"><input type="hidden" name="store_logo_data" id="storeLogoData"><div class="brand-upload-preview" id="storeLogoPreview">{% if settings.get('store_logo_image') %}<img src="{{ settings.get('store_logo_image')|image_src('240') }}" alt="Current store logo">{% else %}Upload a square or transparent logo{% endif %}</div><label class="filter-check"><input type="checkbox" name="remove_store_logo" value="yes" style="width:auto"> Remove current logo</label></div>
 <div class="field"><label>Store Banner</label><input type="file" id="storeBannerFile" accept="image/png,image/jpeg,image/webp"><input type="hidden" name="store_banner_data" id="storeBannerData"><div class="brand-upload-preview" id="storeBannerPreview">{% if settings.get('store_banner_image') %}<img src="{{ settings.get('store_banner_image')|image_src('480') }}" alt="Current store banner">{% else %}Upload a wide store banner{% endif %}</div><label class="filter-check"><input type="checkbox" name="remove_store_banner" value="yes" style="width:auto"> Remove current banner</label></div>
</div>
<p class="muted-note">Logo appears in the store header and invoice. Banner appears on the customer home page and Store Information page. Images are resized before upload.</p>
<div class="field"><label>Store Description / About Us</label><textarea name="store_description" maxlength="1200">{{ settings.get('store_description','') }}</textarea></div>
<div class="field"><label>Customer Support Information</label><textarea name="customer_support" maxlength="500">{{ settings.get('customer_support','') }}</textarea></div>
<hr style="border:0;border-top:1px solid var(--border);margin:22px 0"><h3>Payment Settings</h3>
<div class="field"><label>Store UPI ID</label><input name="upi_id" value="{{ settings.get('upi_id','9970713062@YBL') }}" placeholder="yourname@upi" required></div>
<div class="field"><label>Payment QR Image URL (optional)</label><input name="payment_qr_url" value="{{ settings.get('payment_qr_image','') if not settings.get('payment_qr_image','').startswith('data:image/') else '' }}" placeholder="https://..."></div>
<div class="field"><label>Or choose QR image from device</label><input type="file" id="qrFile" accept="image/*"><input type="hidden" name="payment_qr_data" id="qrData"><div class="image-preview" id="qrPreview">{% if settings.get('payment_qr_image') %}<img src="{{ settings.get('payment_qr_image') }}" alt="Payment QR" loading="lazy" decoding="async">{% else %}No QR image configured{% endif %}</div></div>
<hr style="border:0;border-top:1px solid var(--border);margin:22px 0"><h3>Invoice Details</h3>
<div class="form-grid"><div class="field"><label>GSTIN</label><input name="invoice_gstin" value="{{ settings.get('invoice_gstin','') }}" maxlength="20" placeholder="GST Identification Number"></div><div class="field"><label>Bank Name</label><input name="invoice_bank_name" value="{{ settings.get('invoice_bank_name','') }}" maxlength="100"></div><div class="field"><label>Bank Account Number</label><input name="invoice_bank_account" value="{{ settings.get('invoice_bank_account','') }}" maxlength="40"></div><div class="field"><label>IFSC Code</label><input name="invoice_bank_ifsc" value="{{ settings.get('invoice_bank_ifsc','') }}" maxlength="20"></div><div class="field"><label>Bank Branch</label><input name="invoice_bank_branch" value="{{ settings.get('invoice_bank_branch','') }}" maxlength="100"></div></div>
<small class="muted-note">These store-level details appear on invoices. CGST, SGST, IGST and discount amounts remain editable per invoice through Invoice Builder fields.</small>
<hr style="border:0;border-top:1px solid var(--border);margin:22px 0"><h3>Store Location & Delivery</h3>
<div class="field"><label>Store Address</label><textarea name="store_address">{{ settings.get('store_address','') }}</textarea></div>
<div class="form-grid"><div class="field"><label>Store Latitude</label><input name="store_latitude" type="number" step="any" value="{{ settings.get('store_latitude','') }}"></div>
<div class="field"><label>Store Longitude</label><input name="store_longitude" type="number" step="any" value="{{ settings.get('store_longitude','') }}"></div></div>
<div class="form-grid">
 <div class="field"><label>Delivery Radius (KM)</label><input name="delivery_radius_km" type="number" min="1" max="100" step="1" value="{{ settings.get('delivery_radius_km',10) }}"></div>
 <div class="field"><label>Low Stock Alert Threshold</label><input name="low_stock_threshold" type="number" min="1" max="10000" step="1" value="{{ settings.get('low_stock_threshold',5) }}"><small class="muted-note">Products at or below this stock quantity will appear in low-stock alerts.</small></div>
</div>
<div class="form-grid">
 <div class="field"><label>Orders per delivery slot</label><input name="delivery_slot_capacity" type="number" min="1" max="100" value="{{ settings.get('delivery_slot_capacity',5) }}"></div>
 <div class="field"><label>ASAP ETA minimum (minutes)</label><input name="delivery_eta_min_minutes" type="number" min="15" max="720" value="{{ settings.get('delivery_eta_min_minutes',60) }}"></div>
 <div class="field"><label>ASAP ETA maximum (minutes)</label><input name="delivery_eta_max_minutes" type="number" min="15" max="720" value="{{ settings.get('delivery_eta_max_minutes',120) }}"></div>
</div>
{% if settings.get('store_latitude') and settings.get('store_longitude') %}<p><a class="btn btn-small btn-outline" target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ settings.store_latitude }},{{ settings.store_longitude }}">Open saved location in Google Maps ↗</a></p>{% endif %}
<div class="field"><label>Choose store pin on map (tap/click the map)</label><div id="storePinMap" class="map-frame" style="height:300px" data-lat="{{ settings.get('store_latitude','') }}" data-lng="{{ settings.get('store_longitude','') }}"></div><small class="muted-note">Map selection fills latitude and longitude. Map tiles are provided by OpenStreetMap.</small></div>
<button class="btn" id="saveSettingsBtn">Save Store Settings</button></form></div>
{% if session.get('admin_role') != 'staff' %}
<div class="settings-edit-launch" style="margin-top:24px"><div><strong>Admin Team Access</strong><p>Create limited staff logins and control which admin sections each person can access.</p></div><button class="btn" type="button" id="openStaffManager">＋ Manage Admin Team</button></div>
<dialog id="staffManagerDialog" class="asq-settings-dialog"><div class="asq-dialog-head" style="display:flex;justify-content:space-between;align-items:center;gap:12px"><strong>Admin Team Access · Owner Controls</strong><button type="button" class="btn btn-small btn-outline" id="closeStaffManager">Close ✕</button></div>
<div class="card" style="max-width:1000px">
 <h3>Create Staff Login</h3>
 <form method="post" action="{{ url_for('admin_staff_create') }}" class="form-grid">
  <input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
  <div class="field"><label>Username</label><input name="username" minlength="3" maxlength="40" pattern="[A-Za-z0-9_.-]+" required></div>
  <div class="field"><label>Initial Password</label><input name="password" type="password" minlength="8" maxlength="128" required autocomplete="new-password"></div>
  <div class="field" style="grid-column:1/-1"><label>Permissions</label><div class="form-grid">{% for key,label in permission_labels.items() %}<label class="filter-check"><input type="checkbox" name="permissions" value="{{ key }}" {% if key in ['orders','delivery_team'] %}checked{% endif %} style="width:auto"> {{ label }}</label>{% endfor %}</div><small class="muted-note">Dashboard access is off by default. A staff member only sees sections you enable.</small></div>
  <div class="field" style="align-self:end"><button class="btn">＋ Create Staff Account</button></div>
 </form>
 <h3 style="margin-top:24px">Existing Staff Accounts</h3>
 <style>.staff-manager-table{min-width:1050px}.staff-manager-table td{vertical-align:top}.staff-manager-table td form{display:grid;gap:7px;min-width:145px}.staff-manager-table input:not([type=checkbox]){width:100%;max-width:100%!important;padding:9px;border:1px solid var(--border);border-radius:8px}.staff-manager-table td .filter-check{font-size:11px;line-height:1.35}.staff-manager-table td .btn{width:max-content;max-width:100%}</style>
 <div class="table-wrap"><table class="staff-manager-table"><thead><tr><th>Username</th><th>Status</th><th>Permissions</th><th>Edit Username & Access</th><th>Password Reset</th><th>Account</th><th>Delete</th></tr></thead><tbody>
 {% for a in staff_accounts %}<tr><td><strong>{{ a.get('username','') }}</strong></td><td>{{ 'Active' if a.get('active',true) else 'Inactive' }}</td><td>{{ a.get('permissions',[])|join(', ') }}</td><td><form method="post" action="{{ url_for('admin_staff_update', staff_id=a.get('id')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input name="username" value="{{ a.get('username','') }}" required maxlength="40" style="max-width:120px">{% for key,label in permission_labels.items() %}<label class="filter-check" style="display:inline-flex;margin:3px 6px"><input type="checkbox" name="permissions" value="{{ key }}" {% if key in a.get('permissions',[]) %}checked{% endif %} style="width:auto">{{ label }}</label>{% endfor %}<button class="btn btn-small">Save</button></form></td><td><form method="post" action="{{ url_for('admin_staff_reset_password', staff_id=a.get('id')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input name="password" type="password" minlength="8" placeholder="New password" required style="max-width:130px"><button class="btn btn-small btn-outline">Reset</button></form><small class="muted-note">Passwords are never displayed.</small></td><td><form method="post" action="{{ url_for('admin_staff_toggle', staff_id=a.get('id')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">{{ 'Deactivate' if a.get('active',true) else 'Activate' }}</button></form></td></tr>{% else %}<tr><td colspan="6">No staff accounts created yet.</td></tr>{% endfor %}
 </tbody></table></div>
</div>
</dialog>
<script>(function(){const d=document.getElementById('staffManagerDialog'),o=document.getElementById('openStaffManager'),c=document.getElementById('closeStaffManager');if(!d||!o)return;o.addEventListener('click',()=>d.showModal());if(c)c.addEventListener('click',()=>d.close());d.addEventListener('click',e=>{if(e.target===d)d.close();});})();</script>
<div class="settings-edit-launch" style="margin-top:14px"><div><strong>Staff Activity Logs</strong><p>Review staff sign-ins, session times, device/browser information and recorded admin actions.</p></div><a class="btn btn-outline" href="{{ url_for('admin_activity_logs') }}">▤ View Activity Logs</a></div>
{% endif %}
<script>
document.getElementById('settingsForm').addEventListener('submit',function(){const b=document.getElementById('saveSettingsBtn');if(b){b.disabled=true;b.textContent='Saving settings…';}});
function prepareBrandUpload(inputId,dataId,previewId,maxSide){const input=document.getElementById(inputId);if(!input)return;input.addEventListener('change',function(){const f=this.files&&this.files[0];if(!f)return;if(!['image/png','image/jpeg','image/webp'].includes(f.type)){alert('Choose a JPG, PNG or WebP image.');this.value='';return;}const preview=document.getElementById(previewId);preview.textContent='Preparing image…';const rd=new FileReader();rd.onload=e=>{const im=new Image();im.onload=()=>{const scale=Math.min(1,maxSide/Math.max(im.width,im.height));const c=document.createElement('canvas');c.width=Math.max(1,Math.round(im.width*scale));c.height=Math.max(1,Math.round(im.height*scale));c.getContext('2d').drawImage(im,0,0,c.width,c.height);let mime=f.type==='image/webp'?'image/webp':f.type;let d=c.toDataURL(mime,mime==='image/jpeg'?0.88:undefined);if(d.length>650000){const factor=Math.sqrt(650000/d.length)*0.92;c.width=Math.max(1,Math.round(c.width*factor));c.height=Math.max(1,Math.round(c.height*factor));const ctx=c.getContext('2d');ctx.clearRect(0,0,c.width,c.height);ctx.drawImage(im,0,0,c.width,c.height);d=c.toDataURL(mime,mime==='image/jpeg'?0.84:undefined);}if(d.length>850000){preview.textContent='Image is too large. Choose a smaller file.';return;}document.getElementById(dataId).value=d;const img=document.createElement('img');img.alt='Selected image preview';img.src=d;preview.replaceChildren(img);};im.onerror=()=>preview.textContent='Could not open image.';im.src=e.target.result;};rd.onerror=()=>preview.textContent='Could not read image.';rd.readAsDataURL(f);});}
prepareBrandUpload('storeLogoFile','storeLogoData','storeLogoPreview',700);prepareBrandUpload('storeBannerFile','storeBannerData','storeBannerPreview',1500);
document.getElementById('qrFile').addEventListener('change',function(){const f=this.files&&this.files[0];if(!f)return;if(!f.type.startsWith('image/')){alert('Please choose an image file.');this.value='';return;}const preview=document.getElementById('qrPreview');preview.textContent='Preparing QR image…';const rd=new FileReader();rd.onload=e=>{const im=new Image();im.onload=()=>{const c=document.createElement('canvas');let scale=Math.min(1,900/Math.max(im.width,im.height));c.width=Math.max(1,Math.round(im.width*scale));c.height=Math.max(1,Math.round(im.height*scale));c.getContext('2d').drawImage(im,0,0,c.width,c.height);let d=c.toDataURL('image/png');if(d.length>600000){scale=Math.min(1,680/Math.max(c.width,c.height));c.width=Math.max(1,Math.round(im.width*scale));c.height=Math.max(1,Math.round(im.height*scale));c.getContext('2d').drawImage(im,0,0,c.width,c.height);d=c.toDataURL('image/png');}if(d.length>600000){preview.textContent='QR image too large. Choose a smaller image.';return;}document.getElementById('qrData').value=d;const img=document.createElement('img');img.alt='QR preview';img.src=d;preview.replaceChildren(img);};im.onerror=()=>preview.textContent='Could not open QR image.';im.src=e.target.result;};rd.onerror=()=>preview.textContent='Could not read QR image.';rd.readAsDataURL(f);});
</script>
<script>
(function(){
 const form=document.getElementById('settingsForm');
 const launch=document.getElementById('openSettingsEditor');
 if(!form||!launch)return;
 const card=form.closest('.card');
 if(!card)return;
 const dialog=document.createElement('dialog');
 dialog.className='asq-settings-dialog';
 dialog.id='storeSettingsDialog';
 const head=document.createElement('div');
 head.className='asq-dialog-head';
 const heading=document.createElement('h3');heading.textContent='Edit Store Settings';
 const close=document.createElement('button');close.type='button';close.className='asq-dialog-close';close.textContent='×';close.setAttribute('aria-label','Close settings');
 head.append(heading,close);
 dialog.append(head,card);
 document.body.appendChild(dialog);
 const closeDialog=()=>{if(dialog.open)dialog.close();};
 close.addEventListener('click',closeDialog);
 dialog.addEventListener('click',e=>{if(e.target===dialog)closeDialog();});
 launch.addEventListener('click',()=>{
   if(!dialog.open)dialog.showModal();
   window.setTimeout(()=>{if(window.L){const mapEl=document.getElementById('storePinMap');if(mapEl&&mapEl._leaflet_id){const map=window.L.DomUtil.get(mapEl);/* Leaflet map is invalidated by the map initializer below. */}}},120);
   window.setTimeout(()=>window.dispatchEvent(new Event('asq-settings-opened')),180);
 });
 document.addEventListener('keydown',e=>{if(e.key==='Escape'&&dialog.open)closeDialog();});
})();
</script>
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css"><script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<script>(function(){const el=document.getElementById('storePinMap');if(!el||!window.L)return;const latInput=document.querySelector('[name="store_latitude"]'),lngInput=document.querySelector('[name="store_longitude"]');const has=el.dataset.lat&&el.dataset.lng;const lat=Number(el.dataset.lat)||20.5937,lng=Number(el.dataset.lng)||78.9627;const map=L.map(el).setView([lat,lng],has?15:5);L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© OpenStreetMap'}).addTo(map);let marker=null;function pin(a,b){if(marker)marker.setLatLng([a,b]);else marker=L.marker([a,b]).addTo(map);latInput.value=a.toFixed(7);lngInput.value=b.toFixed(7);}if(has)pin(lat,lng);map.on('click',e=>pin(e.latlng.lat,e.latlng.lng));function sync(){const a=Number(latInput.value),b=Number(lngInput.value);if(latInput.value&&lngInput.value&&Number.isFinite(a)&&Number.isFinite(b)&&a>=-90&&a<=90&&b>=-180&&b<=180){pin(a,b);map.setView([a,b],15);}}latInput.addEventListener('change',sync);lngInput.addEventListener('change',sync);setTimeout(()=>map.invalidateSize(),250);window.addEventListener('asq-settings-opened',()=>setTimeout(()=>map.invalidateSize(),180));})();</script>
"""


@app.route("/admin/settings", methods=["GET", "POST"])
@admin_required
def admin_settings():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        return redirect(url_for("admin_dashboard"))
    settings = data.setdefault("settings", {})
    if request.method == "POST":
        upi_id = request.form.get("upi_id", "").strip()
        qr = request.form.get("payment_qr_url", "").strip() or settings.get("payment_qr_image", "")
        uploaded = request.form.get("payment_qr_data", "").strip()
        logo = settings.get("store_logo_image", "")
        banner = settings.get("store_banner_image", "")
        logo_data = request.form.get("store_logo_data", "").strip()
        banner_data = request.form.get("store_banner_data", "").strip()
        if request.form.get("remove_store_logo") == "yes":
            logo = ""
        if request.form.get("remove_store_banner") == "yes":
            banner = ""
        lat = request.form.get("store_latitude", "").strip()
        lng = request.form.get("store_longitude", "").strip()
        radius = request.form.get("delivery_radius_km", "10").strip()
        if not upi_id or not re.fullmatch(r"[A-Za-z0-9._-]{2,}@[A-Za-z0-9.-]{2,}", upi_id):
            flash("Enter a valid UPI ID, for example name@bank.", "error")
            return redirect(url_for("admin_settings"))
        if bool(lat) != bool(lng) or (lat and not valid_coordinates(lat, lng)):
            flash("Enter both valid store latitude and longitude.", "error")
            return redirect(url_for("admin_settings"))
        try:
            radius_value = int(radius)
            if radius_value < 1 or radius_value > 100:
                raise ValueError
        except ValueError:
            flash("Delivery radius must be between 1 and 100 KM.", "error")
            return redirect(url_for("admin_settings"))
        try:
            stock_threshold = int(request.form.get("low_stock_threshold", "5"))
            if stock_threshold < 1 or stock_threshold > 10000:
                raise ValueError
        except ValueError:
            flash("Low-stock threshold must be between 1 and 10,000.", "error")
            return redirect(url_for("admin_settings"))
        try:
            slot_capacity = int(request.form.get("delivery_slot_capacity", "5"))
            eta_min = int(request.form.get("delivery_eta_min_minutes", "60"))
            eta_max = int(request.form.get("delivery_eta_max_minutes", "120"))
            if not 1 <= slot_capacity <= 100 or not 15 <= eta_min <= 720 or not 15 <= eta_max <= 720 or eta_min > eta_max:
                raise ValueError
        except ValueError:
            flash("Check delivery slot capacity and ETA range values.", "error")
            return redirect(url_for("admin_settings"))
        try:
            if logo_data:
                logo = upload_drive_image(logo_data, "settings", "store_logo", "store_logo.png")
            if banner_data:
                banner = upload_drive_image(banner_data, "settings", "store_banner", "store_banner.png")
        except (ValueError, StoreError) as exc:
            flash("Store branding upload failed: " + str(exc), "error")
            return redirect(url_for("admin_settings"))
        if uploaded:
            if not uploaded.startswith("data:image/") or len(uploaded) > 850000:
                flash("QR image is invalid or too large.", "error")
                return redirect(url_for("admin_settings"))
            try:
                qr = upload_drive_image(uploaded, "settings", "payment_qr", "store_payment_qr.png")
            except (ValueError, StoreError) as exc:
                flash("QR upload failed: " + str(exc), "error")
                return redirect(url_for("admin_settings"))
        if qr and not (qr.startswith("https://") or qr.startswith("http://") or qr.startswith("data:image/")):
            flash("Enter a valid image URL or upload a QR image.", "error")
            return redirect(url_for("admin_settings"))
        store_phone = request.form.get("store_phone", "").strip()
        store_email = request.form.get("store_email", "").strip()
        if store_email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", store_email):
            flash("Enter a valid store email address.", "error")
            return redirect(url_for("admin_settings"))
        edited_store_name = request.form.get("store_name", "").strip() or settings.get("store_name", "Store")
        settings.update({
            "store_name": edited_store_name,
            "business_modules": {key: (request.form.get("module_" + key) == "yes") for key in ("products", "services", "printing", "reels", "custom_forms")},
            # One editable store identity is used consistently in the header,
            # splash screen, invoice and browser title. The legacy brand_name
            # key remains populated for compatibility with existing templates.
            "brand_name": edited_store_name,
            "brand_tagline": request.form.get("brand_tagline", "").strip(),
            "store_description": request.form.get("store_description", "").strip(),
            "store_phone": store_phone,
            "store_email": store_email,
            "invoice_gstin": request.form.get("invoice_gstin", "").strip().upper(),
            "invoice_bank_name": request.form.get("invoice_bank_name", "").strip(),
            "invoice_bank_account": request.form.get("invoice_bank_account", "").strip(),
            "invoice_bank_ifsc": request.form.get("invoice_bank_ifsc", "").strip().upper(),
            "invoice_bank_branch": request.form.get("invoice_bank_branch", "").strip(),
            "store_hours": request.form.get("store_hours", "").strip(),
            "customer_support": request.form.get("customer_support", "").strip(),
            "upi_id": upi_id,
            "payment_qr_image": qr,
            "store_logo_image": logo,
            "store_banner_image": banner,
            "store_address": request.form.get("store_address", "").strip(),
            "store_latitude": lat,
            "store_longitude": lng,
            "delivery_radius_km": radius_value,
            "low_stock_threshold": stock_threshold,
            "delivery_slot_capacity": slot_capacity,
            "delivery_eta_min_minutes": eta_min,
            "delivery_eta_max_minutes": eta_max
        })
        try:
            save_data(data)
            flash("Store settings saved to the Google Apps Script database.")
            return redirect(url_for("admin_settings"))
        except StoreError as exc:
            logger.exception("Store settings save failed")
            flash("Could not save settings: " + str(exc), "error")
    return admin_page("Store Settings", SETTINGS_CONTENT, settings=settings,
                      staff_accounts=data.get("staff_accounts", []),
                      permission_labels=ADMIN_PERMISSION_LABELS)



def _format_activity_duration(seconds):
    total = max(0, int(seconds)); hours, rem = divmod(total, 3600); minutes, secs = divmod(rem, 60)
    return (f"{hours}h " if hours else "") + f"{minutes}m {secs}s"


STAFF_ACTIVITY_LOGS_CONTENT = r"""
<div class="section-head"><div><h2>Staff Activity Logs</h2><p>Owner-only audit history. Device details are approximate browser-provided information; no IP address or password is collected.</p></div><a class="btn btn-outline" href="{{ url_for('admin_settings') }}">← Store Settings</a></div>
<div class="card" style="margin-bottom:16px"><strong>{{ logs|length }} recorded activity entries</strong><p class="muted-note">Session duration is exact when a staff member uses Logout. If a browser is closed without logging out, the log shows the last recorded activity time instead.</p><div class="grid-3" style="margin-top:12px">{% for item in login_counts %}<div class="stat-card"><div class="stat-label">{{ item.username }} · Successful logins</div><div class="stat-value">{{ item.count }}</div></div>{% else %}<span class="muted-note">No staff logins recorded yet.</span>{% endfor %}</div></div>
<form method="post" action="{{ url_for('admin_activity_logs_delete') }}" id="activityLogsDeleteForm"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><div class="admin-actions" style="margin:12px 0"><button class="btn btn-danger btn-small" name="mode" value="selected" data-confirm="Delete the selected activity logs?">Delete Selected</button><button class="btn btn-outline btn-small" name="mode" value="all" data-confirm="Clear all activity logs? This cannot be undone.">Clear All Logs</button></div>
<div class="table-wrap"><table><thead><tr><th><input type="checkbox" aria-label="Select all logs" onclick="document.querySelectorAll('.activity-log-check').forEach(x=>x.checked=this.checked)"></th><th>Staff / Event</th><th>Login / Event Time</th><th>Last Seen / Logout</th><th>Session Duration</th><th>Device & OS</th><th>Browser</th><th>Action Details</th></tr></thead><tbody>
{% for log in logs %}<tr><td><input class="activity-log-check" type="checkbox" name="log_ids" value="{{ log.get('id','') }}"></td><td><strong>{{ log.get('username','Staff') }}</strong><br><span class="badge">{{ log.get('action','Activity') }}</span></td><td>{{ log.get('at','—') }}</td><td>{{ log.get('logout_at',log.get('last_seen_at','—')) }}</td><td>{{ log.get('duration_label','Until last activity') }}</td><td>{{ log.get('device_type','Unknown') }} · {{ log.get('os_name','Unknown') }} {{ log.get('os_version','') }}</td><td>{{ log.get('browser','Unknown') }} {{ log.get('browser_version','') }}</td><td>{{ log.get('detail','—') }}</td></tr>
{% else %}<tr><td colspan="8">No staff activity has been recorded yet.</td></tr>{% endfor %}
</tbody></table></div></form>
"""

@app.route("/admin/activity-logs")
@admin_required
def admin_activity_logs():
    if session.get("admin_role") == "staff":
        return "Forbidden", 403
    try:
        data = load_data()
        logs = list(data.get("staff_activity_logs", []))
        latest_by_session = {}
        for item in logs:
            sid = str(item.get("session_id", ""))
            if not sid:
                continue
            stamp = str(item.get("at", ""))
            if stamp and stamp > latest_by_session.get(sid, ""):
                latest_by_session[sid] = stamp
        for row in logs:
            seconds = row.get("duration_seconds")
            if row.get("action") == "Staff login":
                sid = str(row.get("session_id", ""))
                last_seen = str(row.get("logout_at") or latest_by_session.get(sid) or row.get("last_seen_at", ""))
                row["last_seen_at"] = last_seen
                if seconds is None:
                    try:
                        started = datetime.fromisoformat(str(row.get("at", "")))
                        ended = datetime.fromisoformat(last_seen)
                        seconds = max(0, int((ended - started).total_seconds()))
                        row["duration_label"] = "≈ " + _format_activity_duration(seconds) + " (last activity)"
                    except (TypeError, ValueError):
                        row["duration_label"] = "Until last activity"
                else:
                    row["duration_label"] = _format_activity_duration(seconds) + " (logout recorded)"
            elif seconds is not None:
                row["duration_label"] = _format_activity_duration(seconds)
            else:
                row["duration_label"] = "—"
        logs.sort(key=lambda x: str(x.get("at", "")), reverse=True)
        counts = {}
        for row in logs:
            if row.get("action") == "Staff login":
                username = str(row.get("username", "Staff"))
                counts[username] = counts.get(username, 0) + 1
        login_counts = [{"username": name, "count": count} for name, count in sorted(counts.items(), key=lambda x: x[0].casefold())]
        return admin_page("Staff Activity Logs", STAFF_ACTIVITY_LOGS_CONTENT, logs=logs[:1000], login_counts=login_counts)
    except StoreError as exc:
        flash("Could not load activity logs: " + str(exc), "error")
        return redirect(url_for("admin_settings"))

@app.route("/admin/activity-logs/delete", methods=["POST"])
@admin_required
def admin_activity_logs_delete():
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data = load_data()
        logs = data.get("staff_activity_logs", [])
        mode = request.form.get("mode", "selected")
        if mode == "all":
            removed = len(logs)
            for log in logs:
                _trash_record(data, "staff_activity_logs", log, "id", str(log.get("username", "Staff")) + " · " + str(log.get("action", "Activity")))
            data["staff_activity_logs"] = []
        else:
            selected = set(request.form.getlist("log_ids"))
            if not selected:
                raise ValueError("Select at least one log to delete.")
            removed_rows = [x for x in logs if str(x.get("id", "")) in selected]
            for log in removed_rows:
                _trash_record(data, "staff_activity_logs", log, "id", str(log.get("username", "Staff")) + " · " + str(log.get("action", "Activity")))
            before = len(logs)
            data["staff_activity_logs"] = [x for x in logs if str(x.get("id", "")) not in selected]
            removed = before - len(data["staff_activity_logs"])
        save_data(data)
        flash(str(removed) + " activity log(s) deleted.")
    except (StoreError, ValueError) as exc:
        flash("Could not delete activity logs: " + str(exc), "error")
    return redirect(url_for("admin_activity_logs"))


@app.route("/admin/staff/create", methods=["POST"])
@admin_required
def admin_staff_create():
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data=load_data(); username=request.form.get("username","").strip()
        password=request.form.get("password","")
        permissions=[x for x in request.form.getlist("permissions") if x in ADMIN_PERMISSION_LABELS]
        if not re.fullmatch(r"[A-Za-z0-9_.-]{3,40}",username) or len(password)<8: raise ValueError("Use a 3–40 character username and a password of at least 8 characters.")
        if username.casefold()==ADMIN_USERNAME.casefold() or any(str(a.get("username","")).casefold()==username.casefold() for a in data.get("staff_accounts",[])): raise ValueError("That username is already in use.")
        salt,digest=hash_customer_password(password)
        data.setdefault("staff_accounts",[]).append({"id":uuid.uuid4().hex,"username":username,"password_salt":salt,"password_hash":digest,"permissions":permissions,"active":True,"auth_version":secrets.token_hex(12),"created_at":india_now().isoformat(timespec="seconds")})
        save_data(data); flash("Staff account created. Share the login details securely.")
    except (StoreError,ValueError) as exc: flash("Could not create staff account: "+str(exc),"error")
    return redirect(url_for("admin_settings"))

@app.route("/admin/staff/update/<staff_id>", methods=["POST"])
@admin_required
def admin_staff_update(staff_id):
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data=load_data(); staff=next((a for a in data.get("staff_accounts",[]) if str(a.get("id"))==str(staff_id)),None)
        username=request.form.get("username","").strip(); permissions=[x for x in request.form.getlist("permissions") if x in ADMIN_PERMISSION_LABELS]
        if not staff or not re.fullmatch(r"[A-Za-z0-9_.-]{3,40}",username): raise ValueError("Invalid staff account or username.")
        if username.casefold()==ADMIN_USERNAME.casefold() or any(a is not staff and str(a.get("username","")).casefold()==username.casefold() for a in data.get("staff_accounts",[])): raise ValueError("Username already exists.")
        staff["username"]=username; staff["permissions"]=permissions; save_data(data); flash("Staff username and permissions updated.")
    except (StoreError,ValueError) as exc: flash("Could not update staff account: "+str(exc),"error")
    return redirect(url_for("admin_settings"))

@app.route("/admin/staff/toggle/<staff_id>", methods=["POST"])
@admin_required
def admin_staff_toggle(staff_id):
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data=load_data(); staff=next((a for a in data.get("staff_accounts",[]) if str(a.get("id"))==str(staff_id)),None)
        if not staff: raise ValueError("Staff account not found.")
        staff["active"]=not bool(staff.get("active",True)); save_data(data); flash("Staff account "+("activated." if staff["active"] else "deactivated."))
    except (StoreError,ValueError) as exc: flash("Could not change account status: "+str(exc),"error")
    return redirect(url_for("admin_settings"))

@app.route("/admin/staff/delete/<staff_id>", methods=["POST"])
@admin_required
def admin_staff_delete(staff_id):
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data = load_data()
        staff = next((a for a in data.get("staff_accounts", []) if str(a.get("id")) == str(staff_id)), None)
        if not staff:
            raise ValueError("Staff account not found.")
        _trash_record(data, "staff_accounts", staff, "id", staff.get("username", "Staff account"))
        data["staff_accounts"] = [a for a in data.get("staff_accounts", []) if str(a.get("id")) != str(staff_id)]
        save_data(data)
        flash("Staff account moved to Trash; existing sessions are invalidated on next verification.")
    except (StoreError, ValueError) as exc:
        flash("Could not delete staff account: " + str(exc), "error")
    return redirect(url_for("admin_settings"))


@app.route("/admin/staff/reset-password/<staff_id>", methods=["POST"])
@admin_required
def admin_staff_reset_password(staff_id):
    if session.get("admin_role") == "staff": return "Forbidden", 403
    try:
        data=load_data(); staff=next((a for a in data.get("staff_accounts",[]) if str(a.get("id"))==str(staff_id)),None); password=request.form.get("password","")
        if not staff or len(password)<8: raise ValueError("Choose a password with at least 8 characters.")
        salt,digest=hash_customer_password(password); staff["password_salt"]=salt; staff["password_hash"]=digest; staff["auth_version"]=secrets.token_hex(12); save_data(data); flash("Staff password reset successfully. The old password and active sessions are no longer valid.")
    except (StoreError,ValueError) as exc: flash("Could not reset password: "+str(exc),"error")
    return redirect(url_for("admin_settings"))


CUSTOMERS_CONTENT = r"""
<div class="section-head"><div><h2>Customer & Account Manager</h2><p>Open a customer's full order, payment and bill history from the eye button. Passwords are never displayed.</p></div><span class="badge">{{ customers|length }} Customers</span></div>
<div class="toolbar"><input id="customerSearch" class="category-select" style="flex:1" placeholder="Search name, phone, email or address" oninput="filterCustomerRows()"></div>
<div class="table-wrap"><table><thead><tr><th>Name & Contact</th><th>Address / Location</th><th>Orders & Spend</th><th>Account</th><th>Admin Actions</th></tr></thead><tbody>
{% for c in customers %}
<tr class="customer-row" data-search="{{ (c.get('name','') ~ ' ' ~ c.get('phone','') ~ ' ' ~ c.get('email','') ~ ' ' ~ c.get('occupation','') ~ ' ' ~ c.get('company_name','') ~ ' ' ~ c.get('address',''))|lower }}">
<td><strong>{{ c.get('name','—') }}</strong><br>{{ c.get('phone','—') }}<br>{{ c.get('email','—') }}{% if c.get('occupation') %}<br><span class="muted-note">{{ c.get('occupation') }}</span>{% endif %}{% if c.get('company_name') %}<br><span class="muted-note">{{ c.get('company_name') }}</span>{% endif %}<div class="admin-actions">{% if c.get('phone') %}<a class="btn btn-small btn-outline" href="tel:{{ c.phone }}">Call</a>{% endif %}{% if c.get('email') %}<a class="btn btn-small btn-outline" href="mailto:{{ c.email }}">Email</a>{% endif %}</div></td>
<td>{{ c.get('address','—') }}<br>{% if c.get('latitude') and c.get('longitude') %}<a target="_blank" rel="noopener" href="https://www.google.com/maps/search/?api=1&query={{ c.latitude }},{{ c.longitude }}">View customer pin ↗</a>{% else %}<span class="muted-note">Location not saved</span>{% endif %}</td>
<td><strong>{{ c.get('order_count',0) }} order(s)</strong><br>Last: {{ c.get('last_order_date','No orders') }}<br><strong>{{ c.get('lifetime_total',0)|money }}</strong> total value</td>
<td>{% if c.get('password_hash') %}<span class="badge">{% if c.get('account_verified') is not true %}Pending verification{% elif c.get('account_enabled',true) %}Active{% else %}Disabled{% endif %}</span><br><span class="muted-note">Last login: {{ c.get('last_login_at','—') }}</span><form method="post" data-ajax-action="admin-customer-toggle" action="{{ url_for('admin_toggle_customer_account', customer_id=c.get('customer_id','')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">{% if c.get('account_verified') is not true %}Verify & Enable{% elif c.get('account_enabled',true) %}Disable{% else %}Enable{% endif %}</button></form>{% else %}<span class="muted-note">Guest profile</span>{% endif %}</td>
<td><div class="admin-actions"><button class="btn btn-small btn-outline customer-history-open" type="button" data-url="{{ url_for('admin_customer_history', customer_id=c.get('customer_id','')) }}" data-name="{{ c.get('name','Customer')|e }}" aria-label="View customer history" title="View full customer history">&#128065;</button><a class="btn btn-small btn-outline" href="{{ url_for('admin_edit_customer', customer_id=c.get('customer_id','')) }}">Edit</a><form method="post" action="{{ url_for('admin_delete_customer', customer_id=c.get('customer_id','')) }}" data-confirm="Permanently delete this customer profile? This does not delete their orders."><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete</button></form></div></td>
</tr>
{% else %}<tr><td colspan="5">No customer profiles saved yet.</td></tr>{% endfor %}
</tbody></table></div>
<dialog class="asq-settings-dialog customer-history-dialog" id="customerHistoryDialog"><div class="asq-dialog-head"><div><strong id="customerHistoryTitle">Customer Order History</strong><div class="muted-note" id="customerHistorySubtitle">Loading details…</div></div><button type="button" class="asq-dialog-close" id="closeCustomerHistory" aria-label="Close">×</button></div><div class="card" id="customerHistoryContent" style="max-width:100%;margin:0"><p class="muted-note">Select the eye icon to load customer details and bills.</p></div></dialog>
<script>
function filterCustomerRows(){const q=(document.getElementById('customerSearch').value||'').toLowerCase();document.querySelectorAll('.customer-row').forEach(r=>r.style.display=(r.dataset.search||'').includes(q)?'':'none');}
(function(){
 const dialog=document.getElementById('customerHistoryDialog'),content=document.getElementById('customerHistoryContent'),title=document.getElementById('customerHistoryTitle'),subtitle=document.getElementById('customerHistorySubtitle');if(!dialog||!content)return;
 const esc=v=>String(v??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
 const money=v=>'₹'+(Number(v||0).toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2}));
 document.querySelectorAll('.customer-history-open').forEach(btn=>btn.addEventListener('click',async()=>{
  title.textContent=(btn.dataset.name||'Customer')+' · Order History';subtitle.textContent='Loading customer information…';content.innerHTML='<p class="muted-note">Loading orders and bills…</p>';if(!dialog.open)dialog.showModal();
  try{const res=await fetch(btn.dataset.url,{credentials:'same-origin',headers:{'X-Requested-With':'XMLHttpRequest'}});if(!res.ok)throw new Error('Could not load customer history');const data=await res.json();const c=data.customer||{};subtitle.textContent=(c.phone||'')+' · '+(data.orders||[]).length+' orders · Lifetime value '+money(c.lifetime_total||0);
   let html='<div class="form-grid"><div><small class="muted-note">Email</small><div>'+esc(c.email||'—')+'</div></div><div><small class="muted-note">Address</small><div>'+esc(c.address||'—')+'</div></div><div><small class="muted-note">Registered</small><div>'+esc(c.created_at||'—')+'</div></div><div><small class="muted-note">Last Login</small><div>'+esc(c.last_login_at||'—')+'</div></div></div><div class="section-head" style="margin-top:18px"><h3>All Orders & Bills</h3></div>';
   (data.orders||[]).forEach(o=>{html+='<div class="card" style="margin:10px 0;padding:14px;border:1px solid var(--border);box-shadow:none"><div style="display:flex;justify-content:space-between;gap:10px;flex-wrap:wrap"><div><strong>Order #'+esc(o.id)+'</strong><div class="muted-note">'+esc(o.date||'')+' · '+esc(o.status||'Pending')+'</div></div><strong>'+money(o.total)+'</strong></div><div style="margin:9px 0">';(o.items||[]).forEach(item=>{const img=String(item.image||'');const safeImg=/^(https?:\/\/|data:image\/)/i.test(img)?img:'';html+='<div style="display:flex;align-items:center;gap:9px;padding:5px 0;min-width:0">'+(safeImg?'<img src="'+esc(safeImg)+'" alt="'+esc(item.name||'Product')+'" loading="lazy" style="width:42px;height:42px;object-fit:contain;border:1px solid var(--border);border-radius:8px;background:#fff;padding:3px">':'')+'<span>'+esc(item.name||'Item')+' × '+esc(item.quantity||0)+' <span class="muted-note">· '+money(item.price)+'</span></span></div>';});html+='</div><div class="muted-note">Payment: '+esc(o.payment_method||'—')+' · '+esc(o.payment_status||'—')+'</div><div class="admin-actions" style="margin-top:10px">'+(o.invoice_url?'<a class="btn btn-small btn-outline" target="_blank" rel="noopener" href="'+esc(o.invoice_url)+'">View / Print Bill</a>':'<span class="muted-note">Bill link unavailable: customer phone is missing.</span>')+(o.edit_invoice_url?'<a class="btn btn-small btn-outline" href="'+esc(o.edit_invoice_url)+'">Edit Invoice Details</a>':'')+'</div></div>';});
   if(!(data.orders||[]).length)html+='<p class="muted-note">No orders found for this customer account yet.</p>';content.innerHTML=html;
  }catch(err){subtitle.textContent='History unavailable';content.innerHTML='<p class="muted-note">'+esc(err.message||'Please try again.')+'</p>';}
 }));
 const close=()=>{if(dialog.open)dialog.close();};document.getElementById('closeCustomerHistory').addEventListener('click',close);dialog.addEventListener('click',e=>{if(e.target===dialog)close();});
})();
</script>
"""

@app.route("/admin/customers")
@admin_required
def admin_customers():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)
    customer_rows = []
    assigned_ids = False
    all_orders = data.get("orders", [])
    for customer in data.get("customers", []):
        if not customer.get("customer_id"):
            customer["customer_id"] = uuid.uuid4().hex
            assigned_ids = True
    if assigned_ids:
        try:
            save_data(data)
        except StoreError as exc:
            logger.exception("Legacy customer ID migration failed")
            flash("Customer records loaded, but ID migration could not be saved: " + str(exc), "error")
    # Build indexes once. This avoids a full orders scan for every customer row.
    orders_by_customer_id = {}
    orders_by_phone = {}
    for saved_order in all_orders:
        oid = str(saved_order.get("customer_id", ""))
        phone_key = normalise_phone(saved_order.get("phone", ""))
        if oid:
            orders_by_customer_id.setdefault(oid, []).append(saved_order)
        if phone_key:
            orders_by_phone.setdefault(phone_key, []).append(saved_order)
    for customer in reversed(data.get("customers", [])):
        row = dict(customer)
        customer_phone = normalise_phone(row.get("phone", ""))
        customer_id = str(row.get("customer_id", ""))
        history_by_id = {str(o.get("id", id(o))): o for o in orders_by_customer_id.get(customer_id, [])}
        for matched_order in orders_by_phone.get(customer_phone, []):
            history_by_id[str(matched_order.get("id", id(matched_order)))] = matched_order
        history = list(history_by_id.values())
        history.sort(key=lambda o: _parse_order_datetime(o.get("date") or o.get("created_at")) or datetime.min, reverse=True)
        row["order_count"] = len(history)
        lifetime_total = 0.0
        for historical_order in history:
            try: lifetime_total += max(0.0, float(historical_order.get("total", 0) or 0))
            except (TypeError, ValueError): pass
        row["lifetime_total"] = lifetime_total
        row["last_order_date"] = (history[0].get("date") or history[0].get("created_at") or "") if history else "No orders"
        customer_rows.append(row)
    return admin_page("Customers", CUSTOMERS_CONTENT, customers=customer_rows)


@app.route("/admin/customers/history/<customer_id>")
@admin_required
def admin_customer_history(customer_id):
    try:
        data = load_data()
        customer = next((c for c in data.get("customers", []) if str(c.get("customer_id", "")) == str(customer_id)), None)
        if not customer:
            return jsonify({"error": "Customer not found."}), 404
        phone = normalise_phone(customer.get("phone", ""))
        history = [o for o in data.get("orders", []) if (customer_id and str(o.get("customer_id", "")) == str(customer_id)) or (phone and normalise_phone(o.get("phone", "")) == phone)]
        history.sort(key=lambda o: _parse_order_datetime(o.get("date") or o.get("created_at")) or datetime.min, reverse=True)
        product_images = {str(product.get("id", "")): str(product.get("image", "") or "") for product in data.get("products", [])}
        order_rows = []
        lifetime_total = 0.0
        for order in history:
            try: lifetime_total += max(0.0, float(order.get("total", 0) or 0))
            except (TypeError, ValueError): pass
            items = []
            for item in order.get("items", []):
                if not isinstance(item, dict): continue
                items.append({"name": str(item.get("name", "Item")), "quantity": item.get("quantity", 0),
                              "price": item.get("price", 0), "image": item.get("image") or product_images.get(str(item.get("id", "")), "")})
            order_id = str(order.get("id", ""))
            order_rows.append({"id": order_id, "date": order.get("date") or order.get("created_at", ""),
                               "status": order.get("status", "Pending"), "total": order.get("total", 0),
                               "payment_method": order.get("payment_method", "—"), "payment_status": order.get("payment_status", "—"),
                               "items": items,
                               "invoice_url": url_for("order_invoice", order_id=order_id, phone=customer.get("phone", "")) if customer.get("phone") else "",
                               "edit_invoice_url": url_for("admin_edit_invoice_values", order_id=order_id) if admin_can("orders") else ""})
        customer_summary = {"name": customer.get("name", "Customer"), "phone": customer.get("phone", ""),
                            "email": customer.get("email", ""), "address": customer.get("address", ""),
                            "occupation": customer.get("occupation", ""), "company_name": customer.get("company_name", ""),
                            "preferred_contact": customer.get("preferred_contact", ""),
                            "created_at": customer.get("created_at", ""), "last_login_at": customer.get("last_login_at", ""),
                            "lifetime_total": lifetime_total}
        return jsonify({"customer": customer_summary, "orders": order_rows})
    except StoreError as exc:
        logger.exception("Customer history fetch failed")
        return jsonify({"error": "Customer history is temporarily unavailable."}), 503


CUSTOMER_CARE_CONTENT = r"""
<div class="section-head"><div><h2>Customer Care & Offers</h2><p>Review account help requests, issue temporary passwords and publish store updates.</p></div><span class="badge">{{ open_count }} Open Requests</span></div>
<div class="card" style="margin-bottom:20px"><h3>Send an in-app offer or update</h3><p class="muted-note">Leave mobile number blank to show it to all customers. For a single customer, enter the account mobile number. WhatsApp/SMS sending is not automated unless a messaging provider is connected.</p>
<form method="post" action="{{ url_for('admin_publish_announcement') }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><div class="form-grid"><div class="field"><label>Title *</label><input name="title" required maxlength="90" placeholder="Weekend special offer"></div><div class="field"><label>Target mobile (optional)</label><input name="phone" maxlength="18" placeholder="Blank = all customers"></div></div><div class="field"><label>Message *</label><textarea name="message" required maxlength="700" placeholder="Write a short offer or important update"></textarea></div><label style="display:flex;align-items:center;gap:8px;margin:8px 0 14px"><input type="checkbox" name="is_offer" value="yes" style="width:auto"> Mark as a special offer banner</label><button class="btn">Publish Update</button></form></div>
<div class="section-head"><div><h3>Account Recovery Requests</h3><p>Verify the customer through an existing order/contact before issuing a temporary password.</p></div></div>
<div class="table-wrap"><table><thead><tr><th>Customer / Contact</th><th>Request</th><th>Details</th><th>Status / Actions</th></tr></thead><tbody>
{% for r in recovery_requests %}<tr><td><strong>{{ r.get('name','—') }}</strong><br>{{ r.get('phone') or 'Phone not provided' }}<br>{{ r.get('contact','') }}<br><small>{{ r.get('created_at','') }}</small></td><td>{{ r.get('request_type','')|replace('_',' ')|title }}</td><td>{{ r.get('details','—') }}</td><td><span class="badge">{{ r.get('status','Open') }}</span><div class="admin-actions">{% if r.get('status','Open') == 'Open' %}<form method="post" action="{{ url_for('admin_issue_temp_password', request_id=r.get('id')) }}" data-confirm="Issue a one-time temporary password? Verify the customer's identity first."><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><select name="customer_id" required style="max-width:190px;padding:7px;border:1px solid var(--border);border-radius:8px"><option value="">Select verified account…</option>{% for c in registered_customers %}{% if c.get('password_hash') %}<option value="{{ c.get('customer_id','') }}" {% if r.get('phone') and c.get('phone') == r.get('phone') %}selected{% endif %}>{{ c.get('name','Customer') }} · {{ c.get('phone','') }}</option>{% endif %}{% endfor %}</select><button class="btn btn-small">Issue Temp Password</button></form><form method="post" action="{{ url_for('admin_close_recovery', request_id=r.get('id')) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-outline">Mark Reviewed</button></form>{% endif %}<form method="post" action="{{ url_for('admin_delete_recovery', request_id=r.get('id')) }}" data-confirm="Delete this recovery request record?"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete</button></form></div></td></tr>{% else %}<tr><td colspan="4">No account recovery requests.</td></tr>{% endfor %}
</tbody></table></div>
<div class="section-head" style="margin-top:24px"><div><h3>Published Updates</h3><p>In-app announcements visible to matching customer accounts.</p></div></div>
<div class="table-wrap"><table><thead><tr><th>Title / Message</th><th>Audience</th><th>Published</th><th>Action</th></tr></thead><tbody>{% for a in announcements %}<tr><td><strong>{{ a.get('title','') }}</strong><br>{{ a.get('message','') }}</td><td>{{ a.get('phone') or 'All customers' }}</td><td>{{ a.get('created_at','') }}</td><td><form method="post" action="{{ url_for('admin_delete_announcement', announcement_id=a.get('id')) }}" data-confirm="Delete this announcement?"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-small btn-danger">Delete</button></form></td></tr>{% else %}<tr><td colspan="4">No updates published yet.</td></tr>{% endfor %}</tbody></table></div>
"""

@app.route("/admin/customer-care")
@admin_required
def admin_customer_care():
    try:
        data = load_data()
    except StoreError as exc:
        flash(str(exc), "error")
        data = dict(DEFAULT_DATA)
    settings = data.get("settings", {})
    reqs = list(settings.get("account_recovery_requests", []))
    reqs.sort(key=lambda x: str(x.get("created_at", "")), reverse=True)
    announcements = list(settings.get("customer_announcements", []))
    announcements.sort(key=lambda x: str(x.get("created_at", "")), reverse=True)
    return admin_page("Customer Care", CUSTOMER_CARE_CONTENT, recovery_requests=reqs,
        announcements=announcements, registered_customers=data.get("customers", []),
        open_count=sum(1 for x in reqs if x.get("status", "Open") == "Open"))


@app.route("/admin/customer-care/announce", methods=["POST"])
@admin_required
def admin_publish_announcement():
    title = request.form.get("title", "").strip()
    message = request.form.get("message", "").strip()
    phone = request.form.get("phone", "").strip()
    is_offer = request.form.get("is_offer") == "yes"
    if not title or not message or len(title) > 90 or len(message) > 700:
        flash("Enter a title and message within the allowed length.", "error")
        return redirect(url_for("admin_customer_care"))
    if phone and not re.fullmatch(r"[0-9+() -]{10,18}", phone):
        flash("Enter a valid target mobile number, or leave it blank for all customers.", "error")
        return redirect(url_for("admin_customer_care"))
    try:
        data = load_data()
        items = data.setdefault("settings", {}).setdefault("customer_announcements", [])
        items.append({"id": uuid.uuid4().hex, "title": title, "message": message, "phone": phone,
                      "is_offer": is_offer,
                      "created_at": india_now().isoformat(timespec="seconds"), "active": True})
        data["settings"]["customer_announcements"] = items[-300:]
        save_data(data)
        flash("Update published to the in-app customer notice area.")
    except StoreError as exc:
        logger.exception("Customer announcement save failed")
        flash("Could not publish update: " + str(exc), "error")
    return redirect(url_for("admin_customer_care"))


@app.route("/admin/customer-care/recovery/<request_id>/temporary-password", methods=["POST"])
@admin_required
def admin_issue_temp_password(request_id):
    try:
        data = load_data()
        settings = data.setdefault("settings", {})
        req = next((x for x in settings.setdefault("account_recovery_requests", []) if str(x.get("id")) == str(request_id)), None)
        if not req:
            flash("Recovery request not found.", "error")
            return redirect(url_for("admin_customer_care"))
        selected_customer_id = request.form.get("customer_id", "").strip()
        phone = normalise_phone(req.get("phone", ""))
        customer = next((c for c in data.get("customers", [])
                         if selected_customer_id and str(c.get("customer_id", "")) == selected_customer_id), None)
        if customer is None and phone:
            customer = get_customer(data, phone=phone)
        if not customer:
            flash("No matching customer account was found. Verify the customer's identity and account phone first; do not issue a password to an unverified contact.", "error")
            return redirect(url_for("admin_customer_care"))
        temp_password = secrets.token_urlsafe(9)
        salt, digest = hash_customer_password(temp_password)
        customer["password_salt"], customer["password_hash"] = salt, digest
        customer["must_change_password"] = True
        customer["account_enabled"] = True
        customer["account_verified"] = True
        customer["password_reset_at"] = india_now().isoformat(timespec="seconds")
        req["status"] = "Password reset issued"
        req["resolved_at"] = india_now().isoformat(timespec="seconds")
        save_data(data)
        flash("ONE-TIME TEMPORARY PASSWORD (copy and send privately now): " + temp_password)
        flash("Customer must change this password immediately after login. This temporary password will not be shown again.")
    except StoreError as exc:
        logger.exception("Temporary password issue failed")
        flash("Could not issue temporary password: " + str(exc), "error")
    return redirect(url_for("admin_customer_care"))


@app.route("/admin/customer-care/recovery/<request_id>/close", methods=["POST"])
@admin_required
def admin_close_recovery(request_id):
    try:
        data = load_data()
        req = next((x for x in data.setdefault("settings", {}).setdefault("account_recovery_requests", []) if str(x.get("id")) == str(request_id)), None)
        if req:
            req["status"] = "Reviewed"
            req["resolved_at"] = india_now().isoformat(timespec="seconds")
            save_data(data)
            flash("Request marked as reviewed.")
        else:
            flash("Request not found.", "error")
    except StoreError as exc:
        flash("Could not update request: " + str(exc), "error")
    return redirect(url_for("admin_customer_care"))


@app.route("/admin/customer-care/recovery/<request_id>/delete", methods=["POST"])
@admin_required
def admin_delete_recovery(request_id):
    try:
        data = load_data()
        items = data.setdefault("settings", {}).setdefault("account_recovery_requests", [])
        target = next((x for x in items if str(x.get("id")) == str(request_id)), None)
        if target:
            _trash_record(data, "settings.account_recovery_requests", target, "id", "Recovery request · " + str(target.get("phone", request_id)))
            data["settings"]["account_recovery_requests"] = [x for x in items if str(x.get("id")) != str(request_id)]
            save_data(data)
            flash("Recovery request moved to Trash.")
        else:
            flash("Request not found.", "error")
    except StoreError as exc:
        flash("Could not delete request: " + str(exc), "error")
    return redirect(url_for("admin_customer_care"))


@app.route("/admin/customer-care/announcement/<announcement_id>/delete", methods=["POST"])
@admin_required
def admin_delete_announcement(announcement_id):
    try:
        data = load_data()
        items = data.setdefault("settings", {}).setdefault("customer_announcements", [])
        target = next((x for x in items if str(x.get("id")) == str(announcement_id)), None)
        if target:
            _trash_record(data, "settings.customer_announcements", target, "id", target.get("title", "Customer announcement"))
            data["settings"]["customer_announcements"] = [x for x in items if str(x.get("id")) != str(announcement_id)]
            save_data(data)
            flash("Announcement moved to Trash.")
        else:
            flash("Announcement not found.", "error")
    except StoreError as exc:
        flash("Could not delete announcement: " + str(exc), "error")
    return redirect(url_for("admin_customer_care"))


CUSTOMER_EDIT_CONTENT = r"""
<div class="section-head"><div><h2>Edit Customer</h2><p>Update the customer profile saved in Google Drive.</p></div><a class="btn btn-outline" href="{{ url_for('admin_customers') }}">← Customers</a></div>
<div class="card" style="max-width:760px">
<form method="post">
<input type="hidden" name="_csrf_token" value="{{ csrf_token() }}">
<div class="form-grid">
<div class="field"><label>Full Name *</label><input name="name" value="{{ customer.get('name','') }}" required maxlength="100"></div>
<div class="field"><label>Phone Number *</label><input name="phone" value="{{ customer.get('phone','') }}" required maxlength="18"></div>
<div class="field"><label>Email</label><input type="email" name="email" value="{{ customer.get('email','') }}"></div>
<div class="field"><label>Occupation</label><input name="occupation" maxlength="80" value="{{ customer.get('occupation','') }}"></div>
<div class="field"><label>Business / Company</label><input name="company_name" maxlength="100" value="{{ customer.get('company_name','') }}"></div>
<div class="field"><label>Customer Type</label><select name="customer_type"><option value="Individual" {% if customer.get('customer_type','Individual') == 'Individual' %}selected{% endif %}>Individual</option><option value="Business" {% if customer.get('customer_type') == 'Business' %}selected{% endif %}>Business</option></select></div>
<div class="field"><label>Preferred Contact</label><select name="preferred_contact"><option value="">No preference</option>{% for method in ['Phone','SMS','WhatsApp','Email'] %}<option value="{{ method }}" {% if customer.get('preferred_contact') == method %}selected{% endif %}>{{ method }}</option>{% endfor %}</select></div>
<div class="field"><label>Preferred Delivery Time</label><select name="preferred_delivery_time"><option value="">No preference</option>{% for method in ['Morning','Afternoon','Evening'] %}<option value="{{ method }}" {% if customer.get('preferred_delivery_time') == method %}selected{% endif %}>{{ method }}</option>{% endfor %}</select></div>
<div class="field"><label>Address *</label><textarea name="address" required>{{ customer.get('address','') }}</textarea></div>
<div class="field"><label>Latitude</label><input name="latitude" type="number" step="any" value="{{ customer.get('latitude','') }}"></div>
<div class="field"><label>Longitude</label><input name="longitude" type="number" step="any" value="{{ customer.get('longitude','') }}"></div>
</div>
<button class="btn">Save Customer Changes</button>
</form></div>
"""

@app.route("/admin/customers/toggle-account/<customer_id>", methods=["POST"])
@admin_required
def admin_toggle_customer_account(customer_id):
    ajax = request.headers.get("X-Requested-With", "").lower() == "xmlhttprequest"
    try:
        data = load_data()
        customer = next((c for c in data.get("customers", []) if str(c.get("customer_id")) == str(customer_id)), None)
        if not customer or not customer.get("password_hash"):
            if ajax: return jsonify({"success": False, "error": "Registered customer account not found."}), 404
            flash("Registered customer account not found.", "error")
        elif customer.get("account_verified") is not True:
            customer["account_verified"] = True
            customer["account_enabled"] = True
            customer["verified_at"] = india_now().isoformat(timespec="seconds")
            save_data(data)
            message = "Customer mobile number verified. The customer can now login."
            if ajax: return jsonify({"success": True, "message": message, "verified": True, "enabled": True})
            flash(message)
        else:
            customer["account_enabled"] = not bool(customer.get("account_enabled", True))
            save_data(data)
            message = "Customer account " + ("enabled." if customer["account_enabled"] else "disabled.")
            if ajax: return jsonify({"success": True, "message": message, "verified": True, "enabled": bool(customer["account_enabled"])})
            flash(message)
    except StoreError as exc:
        logger.exception("Customer account status update failed")
        message = "Could not update customer account: " + str(exc)
        if ajax: return jsonify({"success": False, "error": message}), 503
        flash(message, "error")
    return redirect(url_for("admin_customers"))


@app.route("/admin/customers/edit/<customer_id>", methods=["GET", "POST"])
@admin_required
def admin_edit_customer(customer_id):
    try:
        data = load_data()
        customer = next((c for c in data.get("customers", [])
                         if str(c.get("customer_id", "")) == str(customer_id)), None)
        if not customer:
            flash("Customer not found.", "error")
            return redirect(url_for("admin_customers"))
        if request.method == "POST":
            name = request.form.get("name", "").strip()
            phone = request.form.get("phone", "").strip()
            email = request.form.get("email", "").strip()
            address = request.form.get("address", "").strip()
            lat = request.form.get("latitude", "").strip()
            lng = request.form.get("longitude", "").strip()
            if not name or not phone or not address:
                raise ValueError("Name, phone and address are required.")
            if not re.fullmatch(r"[0-9+() -]{10,18}", phone):
                raise ValueError("Enter a valid phone number.")
            if email and not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
                raise ValueError("Enter a valid email address.")
            if bool(lat) != bool(lng) or (lat and not valid_coordinates(lat, lng)):
                raise ValueError("Enter both valid latitude and longitude.")
            occupation = request.form.get("occupation", "").strip()[:80]
            company_name = request.form.get("company_name", "").strip()[:100]
            preferred_contact = request.form.get("preferred_contact", "").strip()[:30]
            customer_type = request.form.get("customer_type", "Individual").strip()[:20]
            preferred_delivery_time = request.form.get("preferred_delivery_time", "").strip()[:20]
            if customer_type not in {"Individual", "Business"}:
                raise ValueError("Choose a valid customer type.")
            if preferred_delivery_time not in {"", "Morning", "Afternoon", "Evening"}:
                raise ValueError("Choose a valid preferred delivery time.")
            customer.update({
                "name": name, "phone": phone, "email": email, "address": address,
                "occupation": occupation, "company_name": company_name, "preferred_contact": preferred_contact,
                "customer_type": customer_type, "preferred_delivery_time": preferred_delivery_time,
                "latitude": lat, "longitude": lng,
                "updated_at": datetime.now().isoformat(timespec="seconds"),
                "admin_updated": True
            })
            save_data(data)
            flash("Customer profile updated.")
            return redirect(url_for("admin_customers"))
        return admin_page("Edit Customer", CUSTOMER_EDIT_CONTENT, customer=customer)
    except (StoreError, ValueError) as exc:
        logger.exception("Customer edit failed")
        flash("Could not update customer: " + str(exc), "error")
        return redirect(url_for("admin_customers"))

@app.route("/admin/customers/delete/<customer_id>", methods=["POST"])
@admin_required
def admin_delete_customer(customer_id):
    try:
        data = load_data()
        before = len(data.get("customers", []))
        target = next((c for c in data.get("customers", []) if str(c.get("customer_id", "")) == str(customer_id)), None)
        if not target:
            flash("Customer not found.", "error")
        else:
            _trash_record(data, "customers", target, "customer_id", target.get("name", "Customer"))
            data["customers"] = [c for c in data.get("customers", []) if str(c.get("customer_id", "")) != str(customer_id)]
            save_data(data)
            flash("Customer profile moved to Trash. Existing orders remain untouched.")
    except StoreError as exc:
        logger.exception("Customer delete failed")
        flash("Could not delete customer: " + str(exc), "error")
    return redirect(url_for("admin_customers"))


# ==========================================================
# ADMIN DATA EXPORTS
# ==========================================================

def _csv_safe(value):
    """Prevent spreadsheet formula execution when exported cells are opened."""
    text_value = "" if value is None else str(value)
    if text_value.startswith(("=", "+", "-", "@", "\t", "\r")):
        return "'" + text_value
    return text_value



def _xlsx_col_name(index):
    name = ""
    while index:
        index, rem = divmod(index - 1, 26); name = chr(65 + rem) + name
    return name

def _xlsx_cell(value, ref):
    if value is None: value = ""
    if isinstance(value, bool): value = "Yes" if value else "No"
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        return f'<c r="{ref}"><v>{value}</v></c>'
    text_value = str(value)
    text_value = "".join(ch for ch in text_value if ch in "\t\n\r" or ord(ch) >= 32)
    import html as _html
    return f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{_html.escape(text_value)}</t></is></c>'

def _build_xlsx(sheets):
    import html as _html
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",zipfile.ZIP_DEFLATED,compresslevel=5) as z:
        z.writestr("[Content_Types].xml",'<?xml version="1.0" encoding="UTF-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'+''.join(f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>' for i in range(1,len(sheets)+1))+'</Types>')
        z.writestr("_rels/.rels",'<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>')
        names=list(sheets)
        workbook='<?xml version="1.0" encoding="UTF-8"?><workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>'+''.join(f'<sheet name="{_html.escape(n[:31])}" sheetId="{i}" r:id="rId{i}"/>' for i,n in enumerate(names,1))+'</sheets></workbook>'
        z.writestr("xl/workbook.xml",workbook)
        z.writestr("xl/_rels/workbook.xml.rels",'<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'+''.join(f'<Relationship Id="rId{i}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i}.xml"/>' for i in range(1,len(names)+1))+'</Relationships>')
        for i,name in enumerate(names,1):
            rows=sheets[name]; xml_rows=[]
            for r,row in enumerate(rows,1):
                cells=''.join(_xlsx_cell(v,f'{_xlsx_col_name(c)}{r}') for c,v in enumerate(row,1))
                xml_rows.append(f'<row r="{r}">{cells}</row>')
            z.writestr(f"xl/worksheets/sheet{i}.xml",'<?xml version="1.0" encoding="UTF-8"?><worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><sheetViews><sheetView workbookViewId="0"><pane ySplit="1" topLeftCell="A2" activePane="bottomLeft" state="frozen"/></sheetView></sheetViews><sheetData>'+''.join(xml_rows)+'</sheetData><autoFilter ref="A1:'+_xlsx_col_name(max([len(r) for r in rows] or [1]))+str(max(1,len(rows)))+'"/></worksheet>')
    out.seek(0); return out.getvalue()

@app.route("/admin/export/workbook.xlsx")
@admin_required
def admin_export_workbook():
    try:
        data=load_data(); now=india_now()
        try: year=int(request.args.get("year",now.year)); month=int(request.args.get("month",0) or 0)
        except (TypeError,ValueError): return "Invalid export filter.",400
        if year not in range(2000,2101) or month not in range(0,13): return "Invalid export filter.",400
        orders=data.get("orders",[]); filtered_orders=[]
        for order in orders:
            dt=_parse_order_datetime(order.get("date") or order.get("created_at"))
            if dt and dt.year==year and (not month or dt.month==month): filtered_orders.append(order)
        period=f"{year}"+(f"-{month:02d}" if month else " (all months)")
        try: low_stock_count=sum(1 for x in data.get("products",[]) if int(x.get("stock",0) or 0)<=get_low_stock_threshold(data))
        except (TypeError,ValueError): low_stock_count=0
        sheets={"Summary":[[str(data.get("settings", {}).get("store_name") or "Store") + " · DATA EXPORT"],["Period",period],["Generated at",india_now().isoformat(timespec="seconds")],["Total Products",len(data.get("products",[]))],["Total Orders (selected period)",len(filtered_orders)],["Total Orders (all time)",len(orders)],["Total Customers",len(data.get("customers",[]))],["Total Categories",len(data.get("categories",[]))],["Total Delivery Partners",len(data.get("delivery_persons",[]))],["Pending Orders (all time)",sum(1 for o in orders if str(o.get("status","")).casefold()=="pending")],["Delivered Orders (all time)",sum(1 for o in orders if str(o.get("status","")).casefold()=="delivered")],["Low Stock Products",low_stock_count],["Sales (selected period)",sum(float(o.get("total",0) or 0) for o in filtered_orders if str(o.get("status","")).casefold()!="cancelled")],["Sales (all time)",sum(float(o.get("total",0) or 0) for o in orders if str(o.get("status","")).casefold()!="cancelled")]]}
        def table(headers,records,keys):
            rows=[headers]
            for record in records:
                rows.append([_csv_safe(record.get(k,"")) for k in keys])
            return rows
        sheets["Products"]=table(["ID","Name","Category","Brand","SKU","Price","Stock","Unit","Active","Description","Image"],data.get("products",[]),["id","name","category","brand","sku","price","stock","unit","active","description","image"])
        sheets["Orders"]=table(["Order ID","Date","Customer","Phone","Email","Address","Total","Status","Payment Method","Payment Status","Delivery Partner","Delivery Phone","Delivery Mode","Delivery Date","Delivery Slot","Items JSON","Status History JSON","Full Order Record JSON"],filtered_orders,["id","date","customer_name","phone","email","address","total","status","payment_method","payment_status","delivery_person_name","delivery_person_phone","delivery_mode","delivery_date","delivery_slot","items","status_history","__full_record__"])
        # Keep complete order detail in the workbook without dropping item lines or status history.
        for row, order in zip(sheets["Orders"][1:], filtered_orders):
            row[-1]=json.dumps(order,ensure_ascii=False,sort_keys=True,default=str)
            row[-3]=json.dumps(order.get("items",[]),ensure_ascii=False,default=str)
            row[-2]=json.dumps(order.get("status_history",[]),ensure_ascii=False,default=str)
        item_rows=[["Order ID","Order Date","Customer","Product ID","Product","Quantity","Unit Price","Subtotal"]]
        history_rows=[["Order ID","Customer","Status","At","Note"]]
        for order in filtered_orders:
            for item in order.get("items",[]) if isinstance(order.get("items",[]),list) else []:
                item_rows.append([order.get("id",""),order.get("date",""),order.get("customer_name",""),item.get("product_id",item.get("id","")),item.get("name",item.get("product_name","")),item.get("quantity",0),item.get("price",item.get("unit_price",0)),item.get("subtotal","")])
            for event in order.get("status_history",[]) if isinstance(order.get("status_history",[]),list) else []:
                history_rows.append([order.get("id",""),order.get("customer_name",""),event.get("status",""),event.get("at",""),event.get("note","")])
        sheets["Order Items"]=item_rows
        sheets["Order History"]=history_rows
        sheets["Customers"]=table(["Customer ID","Name","Phone","Email","Address","Last Order","Last Order Total","Account Enabled","Verified"],data.get("customers",[]),["customer_id","name","phone","email","address","last_order","last_order_total","account_enabled","account_verified"])
        threshold=get_low_stock_threshold(data)
        inv=[]
        for x in data.get("products",[]):
            try: stock=int(x.get("stock",0) or 0)
            except (TypeError,ValueError): stock=0
            inv.append({"id":x.get("id"),"name":x.get("name"),"category":x.get("category"),"stock":stock,"threshold":threshold,"state":"Out of stock" if stock<=0 else "Low stock" if stock<=threshold else "In stock"})
        sheets["Inventory"]=table(["Product ID","Product","Category","Stock","Low Stock Threshold","Stock State"],inv,["id","name","category","stock","threshold","state"])
        sheets["Categories"]=[["Category"]]+[[x] for x in data.get("categories",[])]
        sheets["Delivery Team"]=table(["ID","Name","Phone","Vehicle","Active","Monthly Salary","Per Delivery Rate"],data.get("delivery_persons",[]),["id","name","phone","vehicle","active","monthly_salary","per_delivery_rate"])
        selected_order_ids={str(o.get("id","")) for o in filtered_orders}
        selected_payments=[x for x in data.get("payments",[]) if str(x.get("order_id","")) in selected_order_ids]
        selected_ledger=[x for x in data.get("delivery_ledger",[]) if str(x.get("year",year))==str(year) and (not month or int(x.get("month",0) or 0)==month)]
        selected_delivery_payments=[x for x in data.get("delivery_payments",[]) if str(x.get("year",year))==str(year) and (not month or int(x.get("month",0) or 0)==month)]
        sheets["Payments"]=table(["Order ID","Amount","Method","Status","Date"],selected_payments,["order_id","amount","method","status","date"])
        sheets["Delivery Ledger"]=table(["Order ID","Partner","Amount","Year","Month","Delivered At"],selected_ledger,["order_id","person_name","amount","year","month","delivered_at"])
        sheets["Delivery Payments"]=table(["Partner","Amount","Year","Month","Note","Paid At"],selected_delivery_payments,["person_name","amount","year","month","note","paid_at"])
        sheets["Inventory Activity"]=[["Record JSON"]]+[[json.dumps(item,ensure_ascii=False,sort_keys=True,default=str)] for item in data.get("inventory",[])]
        sheets["Staff Access"]=table(["Username","Active","Permissions","Created At"],[{"username":a.get("username",""),"active":a.get("active",True),"permissions":", ".join(a.get("permissions",[])),"created_at":a.get("created_at","")} for a in data.get("staff_accounts",[])],["username","active","permissions","created_at"])
        # Export any future list-based modules as their own sheet automatically.
        reserved={"products","orders","customers","delivery_persons","delivery_ledger","delivery_payments","staff_accounts","inventory","payments","categories","settings","_meta"}
        for key,value in data.items():
            if key not in reserved and isinstance(value,list):
                safe_name=re.sub(r"[^A-Za-z0-9 _-]","",str(key)).strip()[:31] or "Other Data"
                rows=[["Record JSON"]]+[[json.dumps(item,ensure_ascii=False,sort_keys=True,default=str)] for item in value]
                if safe_name not in sheets: sheets[safe_name]=rows
        sheets["Store Settings"]=[["Setting","Value"]]+[[str(k),json.dumps(v,ensure_ascii=False,default=str) if isinstance(v,(dict,list)) else str(v)] for k,v in data.get("settings",{}).items()]
        content=_build_xlsx(sheets)
        suffix=f"{year}_{month:02d}" if month else f"{year}_all_months"
        return Response(content,mimetype="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",headers={"Content-Disposition":f'attachment; filename="a_square_full_export_{suffix}.xlsx"',"Content-Length":str(len(content))})
    except (StoreError,TypeError,ValueError,KeyError) as exc:
        logger.exception("Full workbook export failed"); flash("Could not export workbook: "+str(exc),"error"); return redirect(url_for("admin_dashboard"))

@app.route("/admin/export/<export_type>.csv")
@admin_required
def admin_export(export_type):
    try:
        data = load_data()
        export_type = str(export_type).lower()
        output = io.StringIO(newline="")
        writer = csv.writer(output)
        if export_type == "products":
            writer.writerow(["Product ID", "Name", "Category", "Brand", "SKU", "Price", "Stock", "Visible"])
            for p in data.get("products", []):
                writer.writerow([_csv_safe(p.get(k)) for k in ("id", "name", "category", "brand", "sku", "price", "stock", "active")])
            filename = "a_square_products"
        elif export_type == "inventory":
            writer.writerow(["Product ID", "Product", "Category", "Stock", "Low Stock Threshold", "Stock State"])
            threshold = get_low_stock_threshold(data)
            for p in data.get("products", []):
                stock = int(p.get("stock", 0))
                state = "Out of stock" if stock <= 0 else ("Low stock" if stock <= threshold else "In stock")
                writer.writerow([_csv_safe(p.get("id")), _csv_safe(p.get("name")), _csv_safe(p.get("category")), stock, threshold, state])
            filename = "a_square_inventory"
        elif export_type == "orders":
            writer.writerow(["Order ID", "Date", "Customer", "Phone", "Email", "Address", "Total", "Order Status", "Payment Method", "Payment Status"])
            for o in data.get("orders", []):
                writer.writerow([_csv_safe(o.get(k)) for k in ("id", "date", "customer_name", "phone", "email", "address", "total", "status", "payment_method", "payment_status")])
            filename = "a_square_orders"
        else:
            flash("Unknown export type.", "error")
            return redirect(url_for("admin_dashboard"))
        csv_data = "\ufeff" + output.getvalue()
        return Response(
            csv_data,
            mimetype="text/csv; charset=utf-8",
            headers={"Content-Disposition": f'attachment; filename="{filename}_{datetime.now().strftime("%Y%m%d")}.csv"'}
        )
    except (StoreError, TypeError, ValueError) as exc:
        logger.exception("Admin CSV export failed")
        flash("Could not export data: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))


# ==========================================================
# MONTH-WISE / CUSTOMER-WISE PRINTABLE BILL ARCHIVE
# ==========================================================

@app.route("/admin/bills.zip")
@admin_required
def admin_monthly_bills():
    """Download a ZIP containing printable HTML invoices for a selected month."""
    try:
        data = load_data()
        now_local = india_now()
        try:
            year = int(request.args.get("year", now_local.year))
            month = int(request.args.get("month", now_local.month))
        except (TypeError, ValueError):
            return "Invalid year or month filter.", 400
        if year < 2000 or year > 2100 or month not in range(0, 13):
            return "Invalid year or month filter.", 400
        customer_query = normalise_phone(request.args.get("phone", ""))
        selected = []
        for order in data.get("orders", []):
            parsed = _parse_order_datetime(order.get("date") or order.get("created_at"))
            if not parsed or parsed.year != year or (month and parsed.month != month):
                continue
            if customer_query and normalise_phone(order.get("phone", "")) != customer_query:
                continue
            selected.append(order)
        selected.sort(key=lambda o: str(o.get("date", "")))
        if not selected:
            flash("No bills found for the selected period/customer.", "error")
            return redirect(url_for("admin_dashboard", year=year, month=month or 0))
        settings = data.get("settings", {})
        archive = io.BytesIO()
        month_label = f"{year}-{month:02d}" if month else str(year)
        with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as bundle:
            index_lines = [f"{settings.get('store_name', 'A SQUARE SUPERMART')} - Bill Archive", f"Period: {month_label}", f"Bills: {len(selected)}", "", "Each HTML invoice can be opened in a browser and printed or saved as PDF.", ""]
            for order in selected:
                invoice_adjustments, invoice_total = calculate_invoice_adjustments(order, settings)
                field_values = order.get("invoice_fields", {}) if isinstance(order.get("invoice_fields", {}), dict) else {}
                invoice_number = str(order.get("id", ""))
                invoice_date = str(order.get("date", ""))[:10]
                for field in settings.get("invoice_fields", []):
                    label = re.sub(r"[^a-z0-9]+", "", str(field.get("label", "")).casefold())
                    value = str(field_values.get(str(field.get("id", "")), "")).strip()
                    if value and label in {"invoicenumber", "invoiceno", "billnumber"}:
                        invoice_number = value
                    elif value and label in {"invoicedate", "billdate"}:
                        invoice_date = value
                invoice_number = str(order.get("invoice_number") or invoice_number)
                invoice_date = str(order.get("invoice_date") or invoice_date)
                html_invoice = render_template_string(INVOICE_CONTENT, order=order, settings=settings,
                    invoice_adjustments=invoice_adjustments, invoice_total=invoice_total,
                    invoice_number=invoice_number, invoice_date=invoice_date)
                safe_id = re.sub(r"[^A-Za-z0-9_-]+", "_", str(order.get("id", "bill")))[:80]
                bundle.writestr(f"Bills/{safe_id}.html", html_invoice)
                index_lines.append(f"{order.get('id','')} | {order.get('date','')} | {order.get('customer_name','')} | INR {invoice_total:.2f}")
            bundle.writestr("README.txt", "\n".join(index_lines))
        archive.seek(0)
        suffix = ("all_months" if not month else f"{month:02d}")
        return Response(archive.getvalue(), mimetype="application/zip", headers={
            "Content-Disposition": f'attachment; filename="a_square_bills_{year}_{suffix}.zip"',
            "Content-Length": str(len(archive.getvalue()))
        })
    except (StoreError, TypeError, ValueError, zipfile.BadZipFile) as exc:
        logger.exception("Monthly bill archive creation failed")
        flash("Could not prepare bill archive: " + str(exc), "error")
        return redirect(url_for("admin_dashboard"))


# ==========================================================
# DATABASE DIAGNOSTICS
# ==========================================================

@app.route("/admin/database-check")
@admin_required
def database_check():
    try:
        data = load_data()

        return jsonify({
            "success": True,
            "message": "Google Apps Script database connection is working.",
            "products": len(data["products"]),
            "orders": len(data["orders"])
        })

    except Exception as exc:
        logger.exception("Database check failed")
        return jsonify({
            "success": False,
            "error": str(exc)
        }), 500


@app.route("/health")
def health():
    # Keep the health check independent from the remote database so Render's
    # uptime probe remains fast even when Apps Script is temporarily unavailable.
    return jsonify({
        "status": "ok",
        "application": "A SQUARE SUPERMART"
    })


# ==========================================================
# ERROR HANDLERS
# ==========================================================

@app.errorhandler(404)
def page_not_found(error):
    return page(
        "Page Not Found",
        """
        <div class="card empty">
            <div class="empty-icon">🔎</div>
            <h2>Page not found</h2>
            <p>The page you are looking for does not exist.</p>
            <a class="btn" href="/">Back to Home</a>
        </div>
        """
    ), 404


@app.errorhandler(500)
def internal_error(error):
    logger.error("Unhandled server error: %s", error)
    return page(
        "Server Error",
        """
        <div class="card empty">
            <div class="empty-icon">⚠️</div>
            <h2>Something went wrong</h2>
            <p>Please try again. If the problem continues, contact the administrator.</p>
            <a class="btn" href="/">Back to Home</a>
        </div>
        """
    ), 500


# ==========================================================
# FLEXIBLE BUSINESS MODULES — services, printing, reels and forms
# ==========================================================

BUSINESS_CONTENT_ADMIN = r"""
<div class="section-head"><div><h2>Business Content Manager</h2><p>Manage services, printing offers, video links and enquiry forms.</p></div><a class="btn btn-outline" href="{{ url_for('admin_settings') }}">← Store Settings</a></div>
<div class="grid-2">
<section class="card"><h3>Add Service / Printing Offer</h3><form method="post" action="{{ url_for('admin_business_content') }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="kind" value="service"><div class="field"><label>Name</label><input name="name" required maxlength="120" placeholder="e.g. Document Printing"></div><div class="field"><label>Type</label><select name="service_kind"><option value="service">General Service</option><option value="printing">Printing / Document Service</option></select></div><div class="field"><label>Description</label><textarea name="description" maxlength="2000"></textarea></div><div class="field"><label>Price (optional)</label><input type="number" name="price" min="0" step="0.01"></div><div class="field"><label>Price label (optional)</label><input name="price_label" placeholder="e.g. Starting ₹2 / page"></div><button class="btn">Save Service</button></form></section>
<section class="card"><h3>Add Reel / Video</h3><form method="post" action="{{ url_for('admin_business_content') }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="kind" value="reel"><div class="field"><label>Title</label><input name="name" required maxlength="120"></div><div class="field"><label>Video URL</label><input type="url" name="video_url" required placeholder="https://..."></div><div class="field"><label>Description</label><textarea name="description" maxlength="1000"></textarea></div><button class="btn">Save Video Link</button></form><p class="muted-note">This version stores and displays externally hosted video links. Direct video-file uploads need a separate Drive upload policy and quota configuration.</p></section>
</div>
<div class="card" style="margin-top:16px"><h3>Published Services</h3>{% for item in services %}<div class="admin-actions" style="justify-content:space-between;border-bottom:1px solid var(--border);padding:10px 0"><span><strong>{{ item.name }}</strong><small class="muted-note"> · {{ item.get('kind','service') }}</small></span><form method="post" action="{{ url_for('admin_business_delete', item_type='services', item_id=item.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-danger btn-small">Delete</button></form></div>{% else %}<p class="muted-note">No services yet.</p>{% endfor %}</div>
<div class="card" style="margin-top:16px"><h3>Published Reels / Videos</h3>{% for item in reels %}<div class="admin-actions" style="justify-content:space-between;border-bottom:1px solid var(--border);padding:10px 0"><span><strong>{{ item.name }}</strong> · <a href="{{ item.video_url }}" target="_blank" rel="noopener">Open video</a></span><form method="post" action="{{ url_for('admin_business_delete', item_type='reels', item_id=item.id) }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-danger btn-small">Delete</button></form></div>{% else %}<p class="muted-note">No videos yet.</p>{% endfor %}</div>
<div class="card" style="margin-top:16px"><h3>Create a simple enquiry form</h3><form method="post" action="{{ url_for('admin_business_content') }}"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><input type="hidden" name="kind" value="form"><div class="field"><label>Form title</label><input name="name" required maxlength="120" placeholder="e.g. Printing Enquiry"></div><div class="field"><label>Instructions</label><textarea name="description" maxlength="1000"></textarea></div><div class="field"><label>Fields (comma separated)</label><input name="fields" value="Name,Phone,Requirement" placeholder="Name,Phone,Message"></div><button class="btn">Create Form</button></form></div>
<div class="card" style="margin-top:16px"><h3>Enquiry Forms</h3>{% for item in forms %}<div style="padding:10px 0;border-bottom:1px solid var(--border)"><strong>{{ item.name }}</strong> · <a href="{{ url_for('public_forms') }}">Customer form page</a><form method="post" action="{{ url_for('admin_business_delete', item_type='custom_forms', item_id=item.id) }}" style="display:inline"><input type="hidden" name="_csrf_token" value="{{ csrf_token() }}"><button class="btn btn-danger btn-small">Delete</button></form></div>{% else %}<p class="muted-note">No forms yet.</p>{% endfor %}</div>
"""

@app.route("/admin/business-content", methods=["GET", "POST"])
@admin_required
def admin_business_content():
    data = load_data()
    if request.method == "POST":
        kind = request.form.get("kind", "")
        name = request.form.get("name", "").strip()
        if not name:
            flash("Please enter a title or name.", "error")
            return redirect(url_for("admin_business_content"))
        record = {"id": uuid.uuid4().hex, "name": name[:120], "description": request.form.get("description", "").strip()[:2000], "active": True, "created_at": india_now().isoformat(timespec="seconds")}
        if kind == "service":
            service_kind = request.form.get("service_kind", "service")
            record.update({"kind": "printing" if service_kind == "printing" else "service", "price_label": request.form.get("price_label", "").strip()[:100]})
            try: record["price"] = max(0, float(request.form.get("price") or 0))
            except ValueError: record["price"] = 0
            data.setdefault("services", []).append(record)
        elif kind == "reel":
            url = request.form.get("video_url", "").strip()
            if not re.match(r"^https://", url):
                flash("Use a valid HTTPS video URL.", "error")
                return redirect(url_for("admin_business_content"))
            record["video_url"] = url[:1000]
            data.setdefault("reels", []).append(record)
        elif kind == "form":
            fields = [x.strip()[:80] for x in request.form.get("fields", "Name,Phone,Message").split(",") if x.strip()][:15]
            record["fields"] = fields or ["Name", "Phone", "Message"]
            data.setdefault("custom_forms", []).append(record)
        else:
            flash("Unsupported content type.", "error")
            return redirect(url_for("admin_business_content"))
        save_data(data)
        flash("Business content saved and synchronized with the storefront.")
        return redirect(url_for("admin_business_content"))
    return admin_page("Business Content", BUSINESS_CONTENT_ADMIN, services=data.get("services", []), reels=data.get("reels", []), forms=data.get("custom_forms", []))

@app.route("/admin/business-content/delete/<item_type>/<item_id>", methods=["POST"])
@admin_required
def admin_business_delete(item_type, item_id):
    allowed = {"services", "reels", "custom_forms"}
    if item_type not in allowed: return "Not Found", 404
    data = load_data()
    data[item_type] = [x for x in data.get(item_type, []) if str(x.get("id")) != str(item_id)]
    save_data(data)
    flash("Item deleted from the store database.")
    return redirect(url_for("admin_business_content"))

@app.route("/service/<service_id>", methods=["GET", "POST"])
def service_request(service_id):
    data = load_data()
    service = next((x for x in data.get("services", []) if str(x.get("id")) == str(service_id) and x.get("active", True)), None)
    if not service: return "Service not found", 404
    if request.method == "POST":
        submission = {"id": uuid.uuid4().hex, "type": "service", "service_id": service_id, "service_name": service.get("name"), "name": request.form.get("name", "").strip()[:120], "phone": request.form.get("phone", "").strip()[:30], "message": request.form.get("message", "").strip()[:2000], "created_at": india_now().isoformat(timespec="seconds")}
        if not submission["name"] or not submission["phone"]:
            flash("Please enter your name and phone number.", "error")
        else:
            data.setdefault("form_submissions", []).append(submission); save_data(data); flash("Your enquiry has been submitted. We will contact you soon."); return redirect(url_for("home"))
    body = """<div class='card' style='max-width:650px;margin:auto'><h2>{{ service.name }}</h2><p>{{ service.description }}</p><form method='post'><div class='field'><label>Your Name</label><input name='name' required></div><div class='field'><label>Phone</label><input name='phone' required></div><div class='field'><label>Requirement</label><textarea name='message'></textarea></div><button class='btn'>Submit Enquiry</button></form></div>"""
    return page("Service Enquiry", body, service=service)

@app.route("/forms", methods=["GET", "POST"])
def public_forms():
    data = load_data(); forms = data.get("custom_forms", [])
    if request.method == "POST":
        fid = request.form.get("form_id", "")
        form = next((x for x in forms if str(x.get("id")) == fid), None)
        if not form: return "Form not found", 404
        answers = {field: request.form.get("field_" + str(i), "").strip()[:2000] for i, field in enumerate(form.get("fields", []))}
        data.setdefault("form_submissions", []).append({"id": uuid.uuid4().hex, "form_id": fid, "form_name": form.get("name"), "answers": answers, "created_at": india_now().isoformat(timespec="seconds")})
        save_data(data); flash("Your form has been submitted successfully."); return redirect(url_for("home"))
    body = """{% for form in forms %}<div class='card' style='max-width:700px;margin:0 auto 18px'><h2>{{ form.name }}</h2><p>{{ form.description }}</p><form method='post'><input type='hidden' name='form_id' value='{{ form.id }}'>{% for field in form.get('fields',[]) %}<div class='field'><label>{{ field }}</label><input name='field_{{ loop.index0 }}' {% if loop.first %}required{% endif %}></div>{% endfor %}<button class='btn'>Submit</button></form></div>{% else %}<div class='card'>No enquiry forms are currently available.</div>{% endfor %}"""
    return page("Online Forms", body, forms=forms)

# ==========================================================
# START APPLICATION
# ==========================================================

if __name__ == "__main__":
    app.run(
        host="0.0.0.0",
        port=int(os.environ.get("PORT", 5000)),
        debug=False
    )
