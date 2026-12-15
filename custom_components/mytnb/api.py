"""API client for MyTNB smart meter data.

This module is Home Assistant-free so it can be exercised standalone.

The TNB backend only answers requests made in the same order a browser
would issue them, and has two quirks this client hides from callers:

* The timeseries endpoint must be "armed" by loading the matching
  commodity page immediately before each request; otherwise it replies
  HTTP 200 with ``{"redirect": true, "redirectTo": "/login"}`` even when
  the session is valid.
* A freshly created session takes a moment to propagate on TNB's side,
  so requests made right after login can transiently get the same
  login-redirect response. Such responses are retried before being
  treated as an expired session.
* The smartliving session is created by a hand-off form on the myaccount
  smart meter page (hidden ``USERTOKEN`` and ``CA_NO`` fields) that a
  browser POSTs to ``smartliving.../login?renew``. Without that POST every
  smartliving page answers HTTP 500, so login submits the form the same
  way and reads the meter id from the dashboard it redirects to.
"""

from __future__ import annotations

import asyncio
import contextlib
import hashlib
import logging
import re
import time
from html.parser import HTMLParser
from urllib.parse import urljoin, urlsplit
from dataclasses import dataclass
from datetime import datetime
from typing import Any
from zoneinfo import ZoneInfo

import aiohttp
import yarl

_LOGGER = logging.getLogger(__name__)

TIMEZONE = ZoneInfo("Asia/Kuala_Lumpur")

_LOGIN_URL = "https://www.mytnb.com.my/api/sitecore/Account/Login"
_SSO_URL = "https://myaccount.mytnb.com.my/SSO/SSOHandler"
_ACCOUNT_BASE = "https://myaccount.mytnb.com.my"
_SMARTLIVING_BASE = "https://smartliving.myaccount.mytnb.com.my"
_DASHBOARD_URL = f"{_SMARTLIVING_BASE}/dashboard"
# Fallback page for the meter id; it redirects to the dashboard.
_ENTRY_URL = f"{_SMARTLIVING_BASE}/commodity/electric/usage"
_TIMESERIES_URL = f"{_SMARTLIVING_BASE}/my_energy_request/timeseries"

_USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)
# The smartliving WAF rejects requests without a browser-like header set.
# Since December 2026 smartliving also answers every page with HTTP 500
# ("An Error Has Occurred") when Accept-Language is missing.
_HTML_HEADERS = {
    "Host": "smartliving.myaccount.mytnb.com.my",
    "Accept-Encoding": "gzip, deflate, br, zstd",
    "Accept-Language": "en-GB,en;q=0.9",
    "DNT": "1",
    "Connection": "keep-alive",
    "User-Agent": _USER_AGENT,
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,image/png,image/svg+xml,*/*;q=0.8"
    ),
}

_SMARTMETER_PATH_RE = re.compile(r"/AccountManagement/SmartMeter/Index/TRIL\?caNo=[^\"\s]+")
_FORM_FIELD_RE = re.compile(r'name="([^"]+)" value="([^"]*)"')
_SDPUDCID_RE = re.compile(r'"sdpudcid":"(\d+)"')
_POINT_DATETIME_FORMAT = "%Y-%m-%d %H:%M"
_REQUEST_DATE_FORMAT = "%Y-%m-%d+00:00"

# TNB's SSO session cookie (``ssoToken``) is issued with a fixed,
# non-sliding lifetime of about 30 minutes; activity does not extend it.
# Measured on the live portal, so the value is a hard limit rather than a
# guess. A poll interval longer than this always starts from a dead session.
SESSION_TTL = 30 * 60

# A freshly created session keeps propagating on TNB's side for a while, so
# the first requests after login can still be redirected to the login page.
# Retries back off exponentially: 3 + 6 + 12 = 21 seconds by default.
_SESSION_LAG_RETRIES = 4
_SESSION_LAG_DELAY = 3.0


# Pause between loading the smart meter page and posting its hand-off form.
_HANDOFF_DELAY = 1.5
# Redirect hops allowed after the hand-off POST before calling it a loop.
_HANDOFF_MAX_REDIRECTS = 10


def _page_text(html: str) -> str:
    """Collapse an HTML page to its visible text, for debug logs."""
    html = re.sub(r"(?is)<(script|style|head)\b.*?</\1>", " ", html)
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", html)).strip()


def _retry_delay(attempt: int) -> float:
    """Return the backoff before retry ``attempt`` (0-based)."""
    return _SESSION_LAG_DELAY * (2**attempt)


class MyTNBError(Exception):
    """Base error for the MyTNB client."""


class MyTNBAuthError(MyTNBError):
    """The session is missing, expired, or not yet propagated.

    This is transient: logging in again, or simply trying on the next
    poll, recovers it. It must not be reported to Home Assistant as
    invalid credentials.
    """


class MyTNBCredentialsError(MyTNBAuthError):
    """The username or password was rejected by the login endpoint.

    Only this subclass warrants prompting the user to reauthenticate.
    """


class MyTNBConnectionError(MyTNBError):
    """Transient network or server-side failure."""


@dataclass(frozen=True, slots=True)
class EnergyPoint:
    """A single metered interval."""

    start: datetime
    value: float


@dataclass(slots=True)
class SmartMeterData:
    """Usage and cost timeseries for one meter."""

    usage: list[EnergyPoint]
    cost: list[EnergyPoint]


class _FormParser(HTMLParser):
    """Collect every <form>'s action, method and named input values."""

    def __init__(self) -> None:
        super().__init__()
        self.forms: list[dict[str, Any]] = []
        self._current: dict[str, Any] | None = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr = {k.lower(): (v or "") for k, v in attrs}
        if tag == "form":
            self._current = {
                "action": attr.get("action", ""),
                "method": attr.get("method", "get").lower(),
                "fields": {},
            }
            self.forms.append(self._current)
        elif tag == "input" and self._current is not None and attr.get("name"):
            if attr.get("type", "text").lower() not in ("submit", "button", "image", "reset"):
                self._current["fields"][attr["name"]] = attr.get("value", "")

    def handle_endtag(self, tag: str) -> None:
        if tag == "form":
            self._current = None


def find_handoff_form(html: str, page_url: str) -> tuple[str, dict[str, str]] | None:
    """Return (absolute action, fields) of the smartliving login hand-off form.

    That is the POST form whose action is ``/login`` on the smartliving host.
    """
    parser = _FormParser()
    parser.feed(html)
    smartliving_host = urlsplit(_SMARTLIVING_BASE).netloc
    for form in parser.forms:
        action = urljoin(page_url, form["action"])
        parts = urlsplit(action)
        if (
            form["method"] == "post"
            and parts.netloc == smartliving_host
            and parts.path.rstrip("/") == "/login"
        ):
            return action, form["fields"]
    return None


def extract_smartmeter_path(smartmeter_url: str) -> str:
    """Extract the smartmeter path from the URL pasted by the user."""
    match = _SMARTMETER_PATH_RE.search(smartmeter_url)
    if not match:
        raise MyTNBError("Could not find a SmartMeter/Index/TRIL?caNo=... path in the URL")
    return match.group(0)


class MyTNBClient:
    """Client for the MyTNB smart meter portal.

    The aiohttp session is owned by the caller; the client never closes it.
    """

    def __init__(
        self,
        session: aiohttp.ClientSession,
        username: str,
        password: str,
        smartmeter_url: str,
    ) -> None:
        """Initialize the client. Raises MyTNBError on a malformed URL."""
        self._session = session
        self._username = username
        self._password = password
        self._smartmeter_path = extract_smartmeter_path(smartmeter_url)
        self._auth_lock = asyncio.Lock()
        self._authenticated = False
        self._last_login: float | None = None
        self.sdpudcid: str | None = None

    def _session_expired(self) -> bool:
        """Return True if the session is older than TNB's fixed token lifetime.

        Checking before the fetch avoids spending the retry budget on
        requests that cannot succeed.
        """
        if self._last_login is None:
            return True
        return (time.monotonic() - self._last_login) >= SESSION_TTL - 60

    async def async_authenticate(self) -> str:
        """Run the full login flow; returns the meter's sdpudcid."""
        async with self._auth_lock:
            await self._login()
        assert self.sdpudcid is not None
        return self.sdpudcid

    async def async_get_data(self, start: datetime, end: datetime) -> SmartMeterData:
        """Fetch usage and cost, logging in (or re-logging-in) as needed."""
        await self._ensure_authenticated()
        try:
            return await self._fetch_all(start, end)
        except MyTNBAuthError as err:
            _LOGGER.debug("Session rejected (%s); logging in again", err)
            self._authenticated = False
            await self._ensure_authenticated()
            return await self._fetch_all(start, end)

    async def _ensure_authenticated(self) -> None:
        if self._authenticated and not self._session_expired():
            return
        async with self._auth_lock:
            if not self._authenticated or self._session_expired():
                await self._login()

    async def _login(self) -> None:
        """Login → SSO → smartmeter page → smartliving hand-off → dashboard (sdpudcid)."""
        self._authenticated = False
        self.sdpudcid = None
        self._session.cookie_jar.clear()

        try:
            async with self._session.post(
                _LOGIN_URL, data={"Email": self._username, "Password": self._password}
            ) as response:
                if response.status in (401, 403):
                    raise MyTNBCredentialsError(
                        f"Login endpoint rejected the credentials (status {response.status})"
                    )
                response.raise_for_status()
                form_fields = dict(_FORM_FIELD_RE.findall(await response.text()))
            if not form_fields:
                raise MyTNBCredentialsError(
                    "Login page returned no SSO form fields (bad credentials?)"
                )

            async with self._session.post(_SSO_URL, data=form_fields) as response:
                if response.status in (401, 403):
                    raise MyTNBCredentialsError(
                        f"SSO handler rejected login with status {response.status}"
                    )
                if response.status >= 500:
                    raise MyTNBConnectionError(
                        f"SSO handler failed with status {response.status}"
                    )
                response.raise_for_status()

            # A browser reaches the smart meter page through the account
            # pages; load them first in case they finish the session setup.
            for warm_path in ("/", "/AccountManagement/OwnedAccount"):
                async with self._session.get(f"{_ACCOUNT_BASE}{warm_path}") as response:
                    _LOGGER.debug(
                        "myaccount %s -> %s (landed on %s)",
                        warm_path,
                        response.status,
                        response.url.path,
                    )
            smartmeter_url = f"{_ACCOUNT_BASE}{self._smartmeter_path}"
            async with self._session.get(smartmeter_url) as response:
                if response.status != 200:
                    raise MyTNBConnectionError(
                        f"Smartmeter page returned status {response.status}"
                    )
                smartmeter_html = await response.text()
        except aiohttp.ClientError as err:
            raise MyTNBConnectionError(f"Login flow failed: {err}") from err

        sdpudcid = await self._submit_handoff(smartmeter_url, smartmeter_html)
        self.sdpudcid = sdpudcid or await self._fetch_sdpudcid()
        self._authenticated = True
        self._last_login = time.monotonic()
        _LOGGER.debug("Login flow completed; sdpudcid=%s", self.sdpudcid)

    async def _submit_handoff(self, referer: str, smartmeter_html: str) -> str | None:
        """POST the smart meter page's hand-off form to open a smartliving session.

        Returns the sdpudcid when the redirected landing page carries it.
        """
        handoff = find_handoff_form(smartmeter_html, referer)
        if handoff is None:
            # The page normally holds this form; without it the session
            # cannot be opened, which shows up later as smartliving 500s.
            _LOGGER.warning(
                "Smartmeter page has no smartliving hand-off form (length=%d); "
                "check that the configured smart meter URL still opens the "
                "smart meter page",
                len(smartmeter_html),
            )
            return None

        action, fields = handoff
        _LOGGER.debug(
            "Submitting smartliving hand-off form to %s (field lengths: %s, CA_NO=%r)",
            action,
            {k: len(v) for k, v in fields.items()},
            fields.get("CA_NO"),
        )
        _LOGGER.debug(
            "Hand-off USERTOKEN fingerprint sha256[:10]=%s",
            hashlib.sha256(fields.get("USERTOKEN", "").encode()).hexdigest()[:10],
        )
        if _LOGGER.isEnabledFor(logging.DEBUG):
            for m in re.finditer(r"(?is)<form\b[^>]*>.*?</form>", smartmeter_html):
                _LOGGER.debug(
                    "Smartmeter page form (token values masked): %s",
                    re.sub(
                        r'value="([^"]{16,})"',
                        lambda v: f'value="<{len(v.group(1))} chars>"',
                        m.group(0),
                    )[:600],
                )
        navigation = {
            "Content-Type": "application/x-www-form-urlencoded",
            "Cache-Control": "max-age=0",
            "Upgrade-Insecure-Requests": "1",
            "Sec-Fetch-Dest": "document",
            "Sec-Fetch-Mode": "navigate",
            "Sec-Fetch-Site": "same-site",
            "Sec-Fetch-User": "?1",
        }
        # Header sets to try, most browser-like first. Which one smartliving
        # accepts is logged, so the list can be trimmed once known.
        variants: list[tuple[str, dict[str, str]]] = [
            ("origin-no-referer", {**_HTML_HEADERS, **navigation, "Origin": _ACCOUNT_BASE}),
            ("origin-referer-root", {
                **_HTML_HEADERS, **navigation,
                "Origin": _ACCOUNT_BASE, "Referer": f"{_ACCOUNT_BASE}/",
            }),
            ("plain", {
                "User-Agent": _USER_AGENT,
                "Accept": _HTML_HEADERS["Accept"],
                "Accept-Language": _HTML_HEADERS["Accept-Language"],
                "Content-Type": "application/x-www-form-urlencoded",
            }),
            ("origin-full-referer", {
                **_HTML_HEADERS, **navigation, "Origin": _ACCOUNT_BASE, "Referer": referer,
            }),
        ]
        for attempt in range(_SESSION_LAG_RETRIES):
            last_attempt = attempt == _SESSION_LAG_RETRIES - 1
            variant, headers = variants[attempt % len(variants)]
            # A browser's hand-off POST works without any cookies, so send it
            # cookieless first; the portal's own cookies can make it fail.
            cookieless = attempt % 2 == 0
            # A browser submits the form about a second after the smart
            # meter page loads; the token may not be usable before that.
            await asyncio.sleep(_HANDOFF_DELAY)
            try:
                async with self._handoff_post(action, fields, headers, cookieless) as response:
                    self._log_hops(f"Hand-off[{variant}{'/no-cookies' if cookieless else ''}]", response)
                    if response.status in (401, 403):
                        raise MyTNBAuthError(
                            f"Smartliving hand-off rejected with status {response.status}"
                        )
                    if response.status >= 500:
                        body = await response.text(errors="replace")
                        _LOGGER.debug(
                            "Hand-off attempt %d/%d got %s; page text: %r",
                            attempt + 1,
                            _SESSION_LAG_RETRIES,
                            response.status,
                            _page_text(body)[:800],
                        )
                        if last_attempt:
                            raise MyTNBConnectionError(
                                f"Smartliving hand-off failed with status {response.status} "
                                f"at {response.url.path}"
                            )
                        continue
                    response.raise_for_status()
                    text = await response.text()
                    _LOGGER.debug("Hand-off accepted with header set %s", variant)
                    break
            except MyTNBAuthError as err:
                if last_attempt:
                    raise
                _LOGGER.debug(
                    "Hand-off attempt %d/%d with header set %s rejected: %s",
                    attempt + 1,
                    _SESSION_LAG_RETRIES,
                    variant,
                    err,
                )
                continue
            except aiohttp.ClientError as err:
                raise MyTNBConnectionError(f"Smartliving hand-off failed: {err}") from err

        if match := _SDPUDCID_RE.search(text):
            return match.group(1)
        return None

    @contextlib.asynccontextmanager
    async def _handoff_post(
        self, action: str, fields: dict[str, str], headers: dict[str, str], cookieless: bool
    ):
        """POST the hand-off form, optionally without sending any cookies.

        Cookieless, the POST goes through a throwaway session; cookies it
        receives are copied into the main jar and its redirect is followed
        with the main session, so the smartliving session is kept.
        """
        if not cookieless:
            async with self._session.post(
                action, data=fields, headers=headers, allow_redirects=False
            ) as first:
                self._log_hops("Hand-off POST", first)
                async with self._follow_handoff("Hand-off POST", first) as response:
                    yield response
            return
        async with aiohttp.ClientSession(
            cookie_jar=aiohttp.DummyCookieJar(), connector_owner=True
        ) as bare:
            async with bare.post(
                action, data=fields, headers=headers, allow_redirects=False
            ) as first:
                self._session.cookie_jar.update_cookies(first.cookies, first.url)
                self._log_hops("Hand-off (cookieless POST)", first)
                async with self._follow_handoff(
                    "Hand-off (cookieless POST)", first
                ) as response:
                    yield response

    @contextlib.asynccontextmanager
    async def _follow_handoff(
        self, name: str, first: aiohttp.ClientResponse
    ):
        """Follow the hand-off POST's redirects by hand, logging every hop."""
        location = first.headers.get("Location")
        if first.status not in (301, 302, 303, 307, 308) or not location:
            yield first
            return
        url = first.url.join(yarl.URL(location))
        for hop in range(1, _HANDOFF_MAX_REDIRECTS + 1):
            async with self._session.get(
                url, headers=_HTML_HEADERS, allow_redirects=False
            ) as response:
                self._log_hops(f"{name} GET hop {hop}", response)
                next_location = response.headers.get("Location")
                if response.status in (301, 302, 303, 307, 308) and next_location:
                    url = response.url.join(yarl.URL(next_location))
                    continue
                yield response
                return
        raise MyTNBAuthError(
            f"Smartliving hand-off stuck in a redirect loop at {url.path}"
        )

    def _log_hops(self, name: str, response: aiohttp.ClientResponse) -> None:
        """Debug-log each redirect hop: status, URL path and cookie *names*.

        Values are never logged; they are session secrets.
        """
        if not _LOGGER.isEnabledFor(logging.DEBUG):
            return
        for hop in (*response.history, response):
            set_cookies = [
                c.split("=", 1)[0].strip() for c in hop.headers.getall("Set-Cookie", [])
            ]
            _LOGGER.debug(
                "%s hop: %s %s%s -> %s (Set-Cookie names: %s)",
                name,
                hop.method,
                hop.url.host,
                hop.url.path,
                hop.status,
                set_cookies,
            )
        jar = [f"{c['domain'] or '?'}:{c.key}" for c in self._session.cookie_jar]
        _LOGGER.debug("%s: cookie jar now holds %s", name, jar)
        if response.status >= 500:
            _LOGGER.debug("%s: response headers %s", name, dict(response.headers))

    async def _get_smartliving_page(self, url: str, name: str, last_attempt: bool) -> str:
        """GET a smartliving HTML page during login; "" means retry.

        401/403, redirect loops and 5xx are all seen transiently while a
        fresh session propagates, so they only become errors on the last
        attempt.
        """
        try:
            async with self._session.get(url, headers=_HTML_HEADERS) as response:
                if response.status in (401, 403):
                    if last_attempt:
                        raise MyTNBAuthError(
                            f"{name} request rejected with status {response.status}"
                        )
                    return ""
                if response.status >= 500:
                    if last_attempt:
                        raise MyTNBConnectionError(
                            f"{name} request failed with status {response.status}"
                        )
                    return ""
                response.raise_for_status()
                return await response.text()
        except aiohttp.TooManyRedirects:
            # A login redirect loop happens both for dead sessions and
            # transiently while a fresh session propagates; retry.
            return ""
        except aiohttp.ClientError as err:
            raise MyTNBConnectionError(f"{name} request failed: {err}") from err

    async def _fetch_sdpudcid(self) -> str:
        """Load the smartliving pages and extract the meter id.

        Used when the hand-off landing page did not carry the id. The usage
        page is tried before ``/dashboard`` because it redirects there and
        is more tolerant of a session that is still propagating.
        """
        for attempt in range(_SESSION_LAG_RETRIES):
            last_attempt = attempt == _SESSION_LAG_RETRIES - 1

            text = await self._get_smartliving_page(
                _ENTRY_URL, "Smartliving entry page", last_attempt
            )
            if match := _SDPUDCID_RE.search(text):
                return match.group(1)

            text = await self._get_smartliving_page(_DASHBOARD_URL, "Dashboard", last_attempt)
            if match := _SDPUDCID_RE.search(text):
                return match.group(1)

            _LOGGER.debug(
                "No sdpudcid in dashboard response (attempt %d/%d, length=%d)",
                attempt + 1,
                _SESSION_LAG_RETRIES,
                len(text),
            )
            if attempt < _SESSION_LAG_RETRIES - 1:
                await asyncio.sleep(_retry_delay(attempt))

        raise MyTNBAuthError(
            f"No sdpudcid in dashboard response after {_SESSION_LAG_RETRIES} attempts"
        )

    async def _fetch_all(self, start: datetime, end: datetime) -> SmartMeterData:
        """Fetch both metrics, tolerating a transient failure of one."""
        errors: list[MyTNBConnectionError] = []

        async def fetch(metric: str, granularity: str | None) -> list[EnergyPoint]:
            try:
                return await self._fetch_metric(metric, granularity, start, end)
            except MyTNBConnectionError as err:
                _LOGGER.warning("Fetching %s failed: %s", metric, err)
                errors.append(err)
                return []

        # Cost does not support sub-daily granularity.
        usage = await fetch("usage", "HOUR")
        cost = await fetch("cost", None)

        if len(errors) == 2:
            raise errors[0]
        return SmartMeterData(usage=usage, cost=cost)

    async def _fetch_metric(
        self, metric: str, granularity: str | None, start: datetime, end: datetime
    ) -> list[EnergyPoint]:
        """Arm and query the timeseries endpoint for one metric."""
        if self.sdpudcid is None:
            raise MyTNBAuthError("Not authenticated")

        headers = {
            **_HTML_HEADERS,
            "Referer": f"{_SMARTLIVING_BASE}/commodity/electric/{metric}",
            "Accept": "application/json",
            "Accept-Language": "en-US,en;q=0.5",
            "X-Requested-With": "XMLHttpRequest",
            "X-Request": "JSON",
            "Sec-Fetch-Dest": "empty",
            "Sec-Fetch-Mode": "cors",
            "Sec-Fetch-Site": "same-origin",
        }
        params: dict[str, str] = {
            "metric": metric,
            "view": "BILL",
            "sdpudcid": self.sdpudcid,
            "start": start.strftime(_REQUEST_DATE_FORMAT),
            "end": end.strftime(_REQUEST_DATE_FORMAT),
        }
        if granularity:
            params["granularity"] = granularity

        for attempt in range(_SESSION_LAG_RETRIES):
            try:
                await self._visit_commodity_page(metric)
            except MyTNBAuthError:
                # Redirect loops on the commodity page are transient during
                # session propagation, same as the redirect-JSON below.
                if attempt < _SESSION_LAG_RETRIES - 1:
                    await asyncio.sleep(_retry_delay(attempt))
                    continue
                raise

            try:
                async with self._session.get(
                    _TIMESERIES_URL, headers=headers, params=params
                ) as response:
                    if response.status in (401, 403):
                        raise MyTNBAuthError(
                            f"Timeseries request rejected with status {response.status}"
                        )
                    response.raise_for_status()
                    try:
                        payload = await response.json()
                    except aiohttp.ContentTypeError as err:
                        # An expired session is served the HTML login page
                        # with status 200.
                        raise MyTNBAuthError("Timeseries endpoint returned non-JSON") from err
            except MyTNBError:
                raise
            except aiohttp.ClientError as err:
                raise MyTNBConnectionError(f"Timeseries request failed: {err}") from err

            if not (isinstance(payload, dict) and payload.get("redirect")):
                points = self._parse_points(payload)
                _LOGGER.debug("%s: fetched %d points", metric, len(points))
                return points

            _LOGGER.debug(
                "Timeseries %s redirected to %s (attempt %d/%d)",
                metric,
                payload.get("redirectTo"),
                attempt + 1,
                _SESSION_LAG_RETRIES,
            )
            if attempt < _SESSION_LAG_RETRIES - 1:
                await asyncio.sleep(_retry_delay(attempt))

        raise MyTNBAuthError(
            f"Timeseries {metric} kept redirecting to login after {_SESSION_LAG_RETRIES} attempts"
        )

    async def _visit_commodity_page(self, metric: str) -> None:
        """Load the commodity page for a metric to arm the timeseries endpoint."""
        url = f"{_SMARTLIVING_BASE}/commodity/electric/{metric}"
        try:
            async with self._session.get(url, headers=_HTML_HEADERS) as response:
                if response.status in (401, 403):
                    raise MyTNBAuthError(
                        f"Commodity page rejected with status {response.status}"
                    )
                response.raise_for_status()
        except aiohttp.TooManyRedirects as err:
            raise MyTNBAuthError("Commodity page stuck in a login redirect loop") from err
        except aiohttp.ClientError as err:
            raise MyTNBConnectionError(f"Commodity page request failed: {err}") from err

    @staticmethod
    def _parse_points(payload: Any) -> list[EnergyPoint]:
        """Extract sorted points from a timeseries payload, skipping nulls."""
        points: list[EnergyPoint] = []
        inner = payload.get("data") if isinstance(payload, dict) else None
        timeseries = inner.get("timeseries", []) if isinstance(inner, dict) else []
        for item in timeseries:
            if not isinstance(item, dict):
                continue
            for point in item.get("data", []):
                if not isinstance(point, dict):
                    continue
                value = point.get("value")
                dt_str = point.get("datetime")
                if value is None or not dt_str:
                    continue
                try:
                    start = datetime.strptime(dt_str, _POINT_DATETIME_FORMAT).replace(
                        tzinfo=TIMEZONE
                    )
                    points.append(EnergyPoint(start=start, value=float(value)))
                except (ValueError, TypeError):
                    continue
        points.sort(key=lambda p: p.start)
        return points
