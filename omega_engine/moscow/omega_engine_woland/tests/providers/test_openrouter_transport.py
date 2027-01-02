"""OpenRouter transport: explicit .env path, typed refusals, no os.environ writes. No network."""

from __future__ import annotations

import os
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.providers.types import CandidateRequest
from omega_engine_woland.infrastructure.providers import openrouter_transport as ot
from omega_engine_woland.infrastructure.providers.credential_source import parse_env_text


def test_parse_env_text_handles_comments_quotes_export():
    text = '# c\n\nexport A=1\nOPENROUTER_API_KEY = "sk-x"\nB=\'y\'\nnoequals\n'
    assert parse_env_text(text) == {"A": "1", "OPENROUTER_API_KEY": "sk-x", "B": "y"}


def test_key_from_explicit_file_and_never_written_to_environ(tmp_path: Path):
    env = tmp_path / ".env"
    env.write_bytes(b"\xef\xbb\xbfOPENROUTER_API_KEY=sk-file\n")
    before = os.environ.get("OPENROUTER_API_KEY")
    result = ot.resolve_openrouter_key(env, environ={})
    assert result == Ok("sk-file")
    assert os.environ.get("OPENROUTER_API_KEY") == before


def test_process_environment_is_second_source(tmp_path: Path):
    assert ot.resolve_openrouter_key(tmp_path / "none", {"OPENROUTER_API_KEY": " k "}) == Ok("k")


def test_missing_key_and_unreadable_file_are_typed(tmp_path: Path):
    res = ot.resolve_openrouter_key(tmp_path / "none", {})
    assert isinstance(res, Err) and res.error.code == "OPENROUTER_KEY_MISSING"
    empty = tmp_path / ".env"
    empty.write_text("OTHER=1\n", encoding="utf-8")
    assert ot.resolve_openrouter_key(empty, {}).error.code == "OPENROUTER_KEY_MISSING"
    bad = tmp_path / "bad.env"
    bad.write_bytes(b"\xff\xfe\x00\x80=\n")
    assert ot.resolve_openrouter_key(bad, {}).error.code == "ENV_FILE_UNREADABLE"
    assert ot.openrouter_transport(tmp_path / "none", environ={}).error.code == "OPENROUTER_KEY_MISSING"


def test_transport_body_url_and_headers(monkeypatch):
    sent = []
    monkeypatch.setattr(ot, "_post", lambda url, headers, body, timeout: sent.append((url, headers, body)) or b"{}")
    send = ot.openrouter_transport(None, environ={"OPENROUTER_API_KEY": "k"}).value
    send("a/x", CandidateRequest(system="s", user="u"), 64)
    ((url, headers, body),) = sent
    assert url.endswith("/chat/completions") and body["usage"] == {"include": True}
    assert body["max_tokens"] == 64 and headers["Authorization"] == "Bearer k"


def test_post_reads_bounded_reply(monkeypatch):
    from omega_engine_woland.infrastructure.providers import http

    captured = {}

    def fake_exchange(method, url, headers, body, timeout, limit, *, answer_schema=None):
        captured["method"], captured["timeout"] = method, timeout
        return 200, b'{"ok": true}'

    monkeypatch.setattr(http, "exchange", fake_exchange)
    assert ot._post("https://example.invalid", {"a": "b"}, {"x": 1}, 5.0) == b'{"ok": true}'
    assert captured == {"method": "POST", "timeout": 5.0}
