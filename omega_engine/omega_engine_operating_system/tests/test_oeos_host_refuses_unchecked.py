"""A parsed OEOS host request is not admission. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeos_host import OeosHostAdapter


def test_parsed_request_is_not_accepted() -> None:
    adapter = OeosHostAdapter()
    result = adapter.execute_host_request(b'{"action":"ping"}')
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "HOST_REQUEST_REFUSED"
    assert refusal.message == "request was parsed and not admitted"
    body = adapter.audit_log[0]["response"]
    assert body["status"] != "ACCEPTED"
    assert body["status"] == "REFUSED"
    assert body["reason"] == "request was parsed and not admitted"
    assert body["authority_effect"] == "None"
    assert adapter.audit_log[0]["request"]["action"] == "ping"
    assert adapter.audit_log[0]["response"]["status"] == "REFUSED"


def test_unparsed_request_stays_a_refusal() -> None:
    adapter = OeosHostAdapter()
    result = adapter.execute_host_request(b"not-json")
    assert result.is_err
    assert result.unwrap_err().code == "HOST_REQUEST_REFUSED"
    assert "request" not in adapter.audit_log[0]
