"""A host failure before the relay runs is terminal, never OUTCOME_UNKNOWN.

No host binary and no network: the host call is replaced. AuthorityEffect: None.
"""

from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.providers.attempt import RetryClass, TransportFailure
from omega_engine_woland.infrastructure.providers import http


def _host_answers(monkeypatch, response):
    monkeypatch.setattr(http, "locate_host_binary",
        lambda *args: Ok(ffi.HostLocation(binary=Path("host"), discovered_by="explicit")))
    monkeypatch.setattr(ffi.RustSymbolGameHost, "invoke_runtime_with_file",
        lambda self, action, payload, *, file_action: response)


def _refusal(code):
    return Err(Refusal(code=code, message="m", locus="test"))


def _outcome(success, error=None):
    return Ok({"success": success, "result": None, "error": error})


@pytest.mark.parametrize(("response", "code"), [
    # A host built before provider_http existed.
    (_outcome(False, "unsupported runtime action: provider_http_file"), "PROVIDER_RELAY_HOST_STALE"),
    (_outcome(False, "RUNTIME_REQUEST_SCHEMA_MISMATCH: expected v1, got v0"), "PROVIDER_RELAY_UNAVAILABLE"),
    (_refusal("HOST_SPAWN_FAILED"), "PROVIDER_RELAY_UNAVAILABLE"),
    (_refusal("HOST_RUNTIME_REQUEST_TOO_LARGE"), "PROVIDER_RELAY_UNAVAILABLE"),
    (_refusal("RUNTIME_ARTIFACT_UNAVAILABLE"), "PROVIDER_RELAY_UNAVAILABLE"),
])
def test_unsent_failures_are_terminal(monkeypatch, response, code):
    _host_answers(monkeypatch, response)
    with pytest.raises(TransportFailure) as raised:
        http.post_json("https://provider.invalid", {"x-api-key": "k"}, {}, 5)
    assert raised.value.code == code and raised.value.retry is RetryClass.TERMINAL


@pytest.mark.parametrize("code", ["HOST_TIMEOUT", "HOST_NONZERO_EXIT", "HOST_OUTPUT_NOT_JSON"])
def test_failures_after_the_host_ran_stay_outcome_unknown(monkeypatch, code):
    _host_answers(monkeypatch, _refusal(code))
    with pytest.raises(TransportFailure) as raised:
        http.post_json("https://provider.invalid", {}, {}, 5)
    assert raised.value.code == "PROVIDER_TRANSPORT_OUTCOME_UNKNOWN"
    assert raised.value.retry is RetryClass.OUTCOME_UNKNOWN


def test_a_relay_refusal_of_a_non_pfp_post_is_terminal_and_names_itself(monkeypatch):
    # The relay refuses a POST whose last user message is not a PFP task envelope
    # before it opens a socket, so nothing was sent and nothing may be retried.
    refused = {"code": "PROVIDER_RELAY_NOT_PFP", "message": "user message is not a PFP task envelope"}
    _host_answers(monkeypatch, Ok({"success": True, "error": None,
        "result": {"input_digest": "d", "outcome": None, "refusal": refused}}))
    with pytest.raises(TransportFailure) as raised:
        http.post_json("https://provider.invalid", {}, {"messages": [{"role": "user", "content": "hi"}]}, 5)
    assert raised.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert raised.value.retry is RetryClass.TERMINAL
