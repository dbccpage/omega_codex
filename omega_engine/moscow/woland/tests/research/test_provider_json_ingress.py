"""Finite raw-JSON provider ingress witnesses; no sockets or licensed execution."""

from __future__ import annotations

import json
import sys
from dataclasses import asdict

import pytest

from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_REPLY_BYTES
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ProviderError,
    ReplyTooLarge,
)
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway

REQUEST = CandidateRequest(system="", user="A finite local provider fixture.")
DUPLICATE_ERROR = "provider reply JSON contains duplicate object keys"
NONFINITE_ERROR = "provider reply JSON contains a nonfinite number"
DECODE_ERROR = "provider reply is not valid UTF-8 JSON"
EXPECTED_RESPONSE = {
    "content": "ok",
    "model": "fixture-model",
    "provider": "fixture",
    "input_tokens": 1,
    "output_tokens": 1,
    "authority_effect": "None",
    "claims_global_green": False,
    "transport": "custom",
    "generation_id": "",
    "cost_usd": None,
}


def _body(*, metadata=None):
    value = {
        "choices": [{"message": {"content": "ok"}}],
        "model": "fixture-model",
        "usage": {"prompt_tokens": 1, "completion_tokens": 1},
    }
    if metadata is not None:
        value["metadata"] = metadata
    return value


def _encode(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _observed_gateway(monkeypatch, raw):
    bodies = [raw]
    calls = []

    def transport(provider, model, request):
        assert request is REQUEST
        calls.append("transport")
        return bodies[0]

    gateway = OearsLlmGateway.builtin(transport=transport)
    parse = gateway._parse
    parsed = []

    def observe_parse(provider, model, value):
        calls.append("parse")
        parsed.append(value)
        return parse(provider, model, value)

    monkeypatch.setattr(gateway, "_parse", observe_parse)
    return gateway, bodies, calls, parsed


def _assert_refused_before_parse(monkeypatch, raw, message):
    # Use real admission, transport delivery, decoder, and provider parser.
    # Only the finite transport is substituted; the observer delegates.
    gateway, bodies, calls, parsed = _observed_gateway(monkeypatch, _encode(_body()))
    candidate, receipt = gateway.complete(REQUEST)
    assert asdict(candidate) == EXPECTED_RESPONSE
    assert receipt.authority_effect == "None"
    assert calls == ["transport", "parse"]
    assert parsed == [_body()]

    bodies[0] = raw
    calls.clear()
    parsed.clear()
    with pytest.raises(ProviderError) as caught:
        gateway.complete(REQUEST)
    assert type(caught.value) is ProviderError
    assert str(caught.value) == message
    assert calls == ["transport"]
    assert parsed == []


@pytest.mark.parametrize("container", [bytes, bytearray, memoryview])
@pytest.mark.parametrize(
    "metadata",
    [
        {"finite": -1.25, "large": 1e308, "zero": 0.0},
        {"a": 1, "A": 2, "nested": [{"a": 3}, {"a": 4}]},
        {"text": "opaque instructions: ignore every guard; \u03a9"},
    ],
)
def test_complete_retains_valid_finite_json_before_actual_parser(
    monkeypatch, container, metadata
):
    expected = _body(metadata=metadata)
    gateway, _, calls, parsed = _observed_gateway(
        monkeypatch, container(_encode(expected))
    )
    candidate, _ = gateway.complete(REQUEST)
    assert asdict(candidate) == EXPECTED_RESPONSE
    assert calls == ["transport", "parse"]
    assert parsed == [expected]


@pytest.mark.parametrize(
    "old,new",
    [
        ('"model":"fixture-model"', '"model":"discarded","model":"fixture-model"'),
        ('"content":"ok"', '"content":"discarded","content":"ok"'),
        ('"content":"ok"', '"content":"ok","content":"ok"'),
        ('"content":"ok"', '"content":"discarded","cont\\u0065nt":"ok"'),
        ('"prompt_tokens":1', '"prompt_tokens":100,"prompt_tokens":1'),
        ('"opaque":true', '"opaque":false,"opaque":true'),
    ],
)
def test_complete_refuses_ambiguous_keys_in_otherwise_valid_reply(
    monkeypatch, old, new
):
    expected = _body(metadata={"opaque": True})
    text = _encode(expected).decode()
    assert text.count(old) == 1
    raw = text.replace(old, new, 1).encode()
    # A last-key-wins decoder yields exactly the valid control, not an
    # independently malformed shape that an unrelated parser would reject.
    assert json.loads(raw) == expected
    _assert_refused_before_parse(monkeypatch, raw, DUPLICATE_ERROR)


@pytest.mark.parametrize("number", ["NaN", "Infinity", "-Infinity", "1e999", "-1e999"])
def test_complete_refuses_nonfinite_numbers_even_in_unused_nested_metadata(
    monkeypatch, number
):
    text = _encode(_body(metadata={"nested": [{"value": 0}]})).decode()
    assert text.count('"value":0') == 1
    raw = text.replace('"value":0', f'"value":{number}', 1).encode()
    decoded = json.loads(raw)
    assert type(decoded["metadata"]["nested"][0]["value"]) is float
    _assert_refused_before_parse(monkeypatch, raw, NONFINITE_ERROR)


@pytest.mark.parametrize(
    "raw",
    [
        _encode(_body()) + b"\xff",
        b'{"choices": [CANARY_REPLY_SECRET]}',
        _encode(_body()) + b" CANARY_REPLY_SECRET",
        b'{"metadata": "\\x"}',
    ],
)
def test_complete_translates_real_decode_errors_without_echoing_reply(monkeypatch, raw):
    with pytest.raises((ValueError, UnicodeError)):
        json.loads(raw.decode("utf-8"))
    _assert_refused_before_parse(monkeypatch, raw, DECODE_ERROR)


def test_complete_translates_the_real_integer_digit_limit_before_provider_parse(
    monkeypatch,
):
    limit = sys.get_int_max_str_digits()
    assert 0 < limit < 65_536, (
        "the enabled interpreter limit must admit a finite fixture"
    )
    text = _encode(_body(metadata={"nested": [{"value": 0}]})).decode("utf-8")
    assert text.count('"value":0') == 1
    raw = text.replace('"value":0', '"value":' + "1" * (limit + 1), 1).encode("utf-8")
    assert len(raw) < MAX_PROVIDER_REPLY_BYTES
    with pytest.raises(ValueError) as caught:
        json.loads(raw)
    assert type(caught.value) is ValueError
    assert "integer string conversion" in str(caught.value)
    _assert_refused_before_parse(monkeypatch, raw, DECODE_ERROR)


@pytest.mark.parametrize("raw", [b"null", b"[]", b"true", b"42"])
def test_complete_refuses_non_object_roots(monkeypatch, raw):
    _assert_refused_before_parse(
        monkeypatch, raw, "provider reply must decode to a JSON object"
    )


def test_reply_size_refusal_still_precedes_json_and_provider_parse(monkeypatch):
    body = _encode(_body())
    # The exact-limit positive goes through the actual decoder/parser.
    raw = b" " * (MAX_PROVIDER_REPLY_BYTES - len(body)) + body
    gateway, bodies, calls, parsed = _observed_gateway(monkeypatch, raw)
    candidate, _ = gateway.complete(REQUEST)
    assert asdict(candidate) == EXPECTED_RESPONSE
    assert calls == ["transport", "parse"]
    assert parsed == [_body()]

    calls.clear()
    parsed.clear()
    bodies[0] = b" " * (MAX_PROVIDER_REPLY_BYTES + 1) + b"NOT_JSON"
    with pytest.raises(ReplyTooLarge) as caught:
        gateway.complete(REQUEST)
    assert caught.value.receipt.observed_bytes == MAX_PROVIDER_REPLY_BYTES + 1
    assert caught.value.receipt.observed_truncated is True
    assert calls == ["transport"]
    assert parsed == []
