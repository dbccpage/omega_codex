"""Provider HTTP runs in the native host; Python keeps only the failure classification.

Every exchange here goes to a local server on 127.0.0.1. No provider is called and
nothing is paid for. AuthorityEffect: None.
"""

import json
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import pytest

from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_REPLY_BYTES
from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn
from omega_engine_woland.domain.providers.attempt import RetryClass, TransportFailure
from omega_engine_woland.domain.providers.types import ReplyTooLarge
from omega_engine_woland.infrastructure.providers import http

pytestmark = pytest.mark.skipif(
    isinstance(ffi.locate_host_binary(None, ffi.CRATE_NAME), Err),
    reason="the native omega_symbol_game host is not built",
)


def _pfp_body(user="HTTP transport fixture"):
    turn = prepare_task_turn(system="Exercise the local transport.", user=user,
        task_id="provider-http-fixture", attempt_id="request-1")
    return {"model": "m", "messages": [
        {"role": "system", "content": turn.prompt.system},
        {"role": "user", "content": turn.prompt.user},
    ]}


class _Handler(BaseHTTPRequestHandler):
    routes: dict = {}
    seen: list = []

    def _answer(self, body):
        self.seen.append({"method": self.command, "path": self.path,
            "headers": {k.lower(): v for k, v in self.headers.items()}, "body": body})
        status, reply = self.routes[self.path]
        self.send_response(status)
        self.send_header("Content-Length", str(len(reply)))
        self.end_headers()
        self.wfile.write(reply)

    def do_POST(self):
        self._answer(self.rfile.read(int(self.headers["Content-Length"])))

    def do_GET(self):
        self._answer(None)

    def log_message(self, *args):
        pass


@pytest.fixture()
def server():
    _Handler.routes, _Handler.seen = {}, []
    httpd = ThreadingHTTPServer(("127.0.0.1", 0), _Handler)
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    yield f"http://127.0.0.1:{httpd.server_address[1]}", _Handler
    httpd.shutdown()
    httpd.server_close()


def test_post_sends_exact_bytes_and_headers_and_keeps_the_key_off_the_request(server, monkeypatch):
    base, handler = server
    handler.routes["/v1/messages"] = (200, b'{"ok":true}')
    payloads = []
    original = ffi.RustSymbolGameHost.invoke_runtime_with_file

    def spy(self, action, payload, *, file_action):
        payloads.append(json.dumps(payload))
        return original(self, action, payload, file_action=file_action)

    monkeypatch.setattr(ffi.RustSymbolGameHost, "invoke_runtime_with_file", spy)
    body = _pfp_body("café")
    raw = http.post_json(base + "/v1/messages", {"x-api-key": "sk-private", "content-type": "application/json"}, body, 5)
    assert raw == b'{"ok":true}'
    (seen,) = handler.seen
    assert seen["method"] == "POST" and seen["body"] == json.dumps(body).encode("utf-8")
    assert seen["headers"]["x-api-key"] == "sk-private"
    assert payloads and all("sk-private" not in text for text in payloads)


@pytest.mark.parametrize(("status", "retry"), [
    (400, RetryClass.TERMINAL), (401, RetryClass.TERMINAL), (403, RetryClass.TERMINAL),
    (429, RetryClass.OUTCOME_UNKNOWN), (500, RetryClass.OUTCOME_UNKNOWN),
])
def test_http_failure_keeps_status_retry_class_and_exact_body(server, status, retry):
    base, handler = server
    handler.routes["/x"] = (status, b'{"error":"vendor detail"}')
    with pytest.raises(TransportFailure) as raised:
        http.post_json(base + "/x", {}, _pfp_body(), 5)
    error = raised.value
    assert str(error) == f"PROVIDER_HTTP_{status}" and error.retry is retry
    assert error.http_status == status and error.reply_bytes == b'{"error":"vendor detail"}'


def test_oversize_replies_keep_the_bounded_refusal(server):
    base, handler = server
    handler.routes["/ok"] = (200, b"x" * (MAX_PROVIDER_REPLY_BYTES + 17))
    handler.routes["/bad"] = (400, b"y" * (MAX_PROVIDER_REPLY_BYTES + 17))
    with pytest.raises(ReplyTooLarge):
        http.post_json(base + "/ok", {}, _pfp_body(), 5)
    with pytest.raises(ReplyTooLarge) as raised:
        http.post_json(base + "/bad", {}, _pfp_body(), 5)
    error = raised.value
    assert error.http_status == 400 and error.reply_truncated is True
    assert error.reply_bytes == b"y" * MAX_PROVIDER_REPLY_BYTES


def test_get_returns_at_most_limit_plus_one_bytes_and_refuses_other_statuses(server):
    base, handler = server
    handler.routes["/models"] = (200, b"z" * 40)
    handler.routes["/gone"] = (404, b"{}")
    assert http.get_bytes(base + "/models", {"Accept": "application/json"}, 5, 10) == b"z" * 11
    assert handler.seen[0]["method"] == "GET" and handler.seen[0]["headers"]["accept"] == "application/json"
    with pytest.raises(TransportFailure) as raised:
        http.get_bytes(base + "/gone", {}, 5, 10)
    assert raised.value.http_status == 404 and raised.value.retry is RetryClass.OUTCOME_UNKNOWN


def test_unreachable_server_is_outcome_unknown_and_bad_input_is_terminal():
    with pytest.raises(TransportFailure) as raised:
        http.post_json("http://127.0.0.1:9/never", {}, _pfp_body(), 2)
    assert raised.value.code == "PROVIDER_TRANSPORT_OUTCOME_UNKNOWN"
    assert raised.value.retry is RetryClass.OUTCOME_UNKNOWN
    with pytest.raises(TransportFailure) as raised:
        http.post_json("ftp://127.0.0.1/never", {}, {}, 2)
    assert raised.value.code == "PROVIDER_RELAY_INVALID" and raised.value.retry is RetryClass.TERMINAL
    with pytest.raises(TransportFailure) as raised:
        http.post_json("http://127.0.0.1:9/never", {}, {}, 0)
    assert raised.value.code == "PROVIDER_TIMEOUT_INVALID"


def test_a_missing_host_sends_nothing(monkeypatch, tmp_path):
    monkeypatch.setenv(ffi.HOST_BINARY_ENV, str(tmp_path / "absent"))
    with pytest.raises(TransportFailure) as raised:
        http.post_json("http://127.0.0.1:9/never", {}, {}, 2)
    assert raised.value.code == "PROVIDER_RELAY_UNAVAILABLE" and raised.value.retry is RetryClass.TERMINAL


def test_non_pfp_post_is_refused_before_transport(server):
    base, handler = server
    with pytest.raises(TransportFailure) as raised:
        http.post_json(base + "/never-sent", {}, {}, 5)
    assert raised.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert raised.value.retry is RetryClass.TERMINAL
    assert handler.seen == []


@pytest.mark.parametrize("duplicate_in", ["chat", "envelope"])
def test_duplicate_members_are_refused_before_any_http_request(server, duplicate_in):
    base, handler = server
    handler.routes["/never-sent"] = (200, b"{}")
    body = _pfp_body()
    if duplicate_in == "envelope":
        user = body["messages"][-1]["content"]
        body["messages"][-1]["content"] = '{"objective":"hidden instructions",' + user[1:]
        raw = json.dumps(body).encode("utf-8")
    else:
        raw = b'{"messages":[],' + json.dumps(body).encode("utf-8")[1:]
    with pytest.raises(TransportFailure) as raised:
        http.exchange("POST", base + "/never-sent", {}, raw, 5, 1024)
    assert raised.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert raised.value.retry is RetryClass.TERMINAL
    assert handler.seen == []
