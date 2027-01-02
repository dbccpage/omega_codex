"""Bounded provider error bytes survive without entering public diagnostics."""

import base64
from hashlib import sha256

import pytest

from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_REPLY_BYTES
from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.attempt import (
    ProviderFailure,
    RetryClass,
    TransportFailure,
)
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider, ReplyTooLarge
from omega_engine_woland.infrastructure.providers import http
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers.http import post_json


def _reply(monkeypatch, status, raw, calls=None):
    """The native relay's answer: the status and at most ``limit + 1`` reply bytes."""
    def exchange(method, url, headers, body, timeout, limit, *, answer_schema=None):
        if calls is not None:
            calls.append((method, url))
        return status, raw[:limit + 1]
    monkeypatch.setattr(http, "exchange", exchange)


@pytest.mark.parametrize(("status", "retry"), [
    (400, RetryClass.TERMINAL), (401, RetryClass.TERMINAL),
    (403, RetryClass.TERMINAL), (429, RetryClass.OUTCOME_UNKNOWN),
    (500, RetryClass.OUTCOME_UNKNOWN),
])
def test_http_failure_retains_exact_bounded_body_and_redacts_message(monkeypatch, status, retry):
    raw = b'{"error":{"message":"vendor diagnostic with private context"}}'
    _reply(monkeypatch, status, raw)
    with pytest.raises(TransportFailure) as raised:
        post_json("https://provider.invalid", {"Authorization": "Bearer private-key"}, {"prompt": "private prompt"}, 1)
    error = raised.value
    assert str(error) == f"PROVIDER_HTTP_{status}"
    assert error.retry is retry
    failure = ProviderFailure(error.code, "provider.completion", error.retry, "attempt-1", error)
    metadata = failure.response_metadata()
    assert base64.b64decode(metadata["raw_reply_base64"]) == raw
    assert metadata["raw_reply_sha256"] == sha256(raw).hexdigest()
    assert metadata["raw_reply_bytes"] == len(raw) and metadata["http_status"] == status
    assert metadata["raw_reply_truncated"] is False
    assert "private-key" not in repr(metadata)
    assert "private" not in str(error) and "private" not in repr(failure)


def test_oversize_http_error_keeps_original_refusal_and_labels_retained_prefix(monkeypatch):
    raw = b"x" * (MAX_PROVIDER_REPLY_BYTES + 17)
    _reply(monkeypatch, 400, raw)
    with pytest.raises(ReplyTooLarge) as raised:
        post_json("https://provider.invalid", {}, {}, 1)
    error = raised.value
    failure = ProviderFailure(error.code, "provider.completion", RetryClass.TERMINAL, "attempt-1", error)
    metadata = failure.response_metadata()
    assert metadata["raw_reply_truncated"] is True
    assert base64.b64decode(metadata["raw_reply_base64"]) == raw[:MAX_PROVIDER_REPLY_BYTES]
    assert metadata["raw_reply_sha256"] == sha256(raw[:MAX_PROVIDER_REPLY_BYTES]).hexdigest()
    assert metadata["raw_reply_bytes"] == MAX_PROVIDER_REPLY_BYTES


def test_success_body_is_unchanged_and_absent_failure_has_no_fabricated_body(monkeypatch):
    raw = b'{"choices":[]}'
    _reply(monkeypatch, 200, raw)
    assert post_json("https://provider.invalid", {}, {}, 1) == raw
    assert ProviderFailure("NO_RESPONSE", "provider.completion", RetryClass.OUTCOME_UNKNOWN).response_metadata() == {}


def test_http400_propagates_through_real_accounting_and_keeps_reservation_unknown(monkeypatch):
    import omega_engine_woland.infrastructure.providers.gateway as gateway_module
    calls = []
    raw = b'{"error":{"code":400,"message":"unsupported request parameter"}}'
    _reply(monkeypatch, 400, raw, calls)
    # The existing fixture transport remains the admitted finite liability owner;
    # only its response producer exercises the HTTP error boundary.
    monkeypatch.setattr(gateway_module, "fixture_openai_compat_payload",
        lambda *args, **kwargs: post_json("https://provider.invalid", {}, {}, 1))
    gateway = OearsLlmGateway.builtin()
    result = gateway.complete_result(CandidateRequest("system", "user"),
        provider=Provider.OPENROUTER, model="deepseek/deepseek-v4-flash")
    assert isinstance(result, Err) and result.error.code == "PROVIDER_HTTP_400"
    assert result.error.retry is RetryClass.TERMINAL and len(calls) == 1
    assert gateway.policy.budget.attempt(result.error.attempt_id)["state"] == "OutcomeUnknown"
    assert gateway.policy.budget.spent_microusd > 0
    assert base64.b64decode(result.error.response_metadata()["raw_reply_base64"]) == raw
