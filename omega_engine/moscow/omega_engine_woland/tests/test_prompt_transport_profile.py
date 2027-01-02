"""Compact native transport retains exact bytes; no global limit increase."""

import hashlib
import json
import os

import pytest

from omega_engine_woland.infrastructure.teamwork_native_gates import (
    _host,
    _invoke,
    bind_native_gate_check,
    compact_prompt_transport,
)


PROFILE = "woland.pfp-transport-pool.v2"


def transport(origin, received=None):
    received = origin if received is None else received
    return {"snapshot_id": "actual-prepared-turn", "origin_payload_utf8": origin,
        "payload_utf8": received,
        "origin_checksum": "sha256:" + hashlib.sha256(origin.encode()).hexdigest(),
        "payload_checksum": "sha256:" + hashlib.sha256(received.encode()).hexdigest(),
        "origin_coordinates": ["system", "user", "response_schema", "binding"],
        "retained_coordinates": ["system", "user", "response_schema", "binding"],
        "dropped_coordinates": []}


def evaluate(payload, gate="PFP-14-NATASHA"):
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"])
    host, _, _ = _host(selection)
    response = _invoke(host, {"operation": "gate_evaluate", "gate_id": gate,
        "payload": payload, "history_edges": []})
    assert response["success"] is True
    return response["result"]


def test_identical_pool_retains_original_input_and_both_digests():
    text = json.dumps({"system": "Keep exact α→β. ", "user": "x" * 59500})
    original = transport(text)
    before = json.dumps(original)
    compact = compact_prompt_transport(original)
    assert json.dumps(original) == before
    assert compact["transport_profile"] == PROFILE
    assert compact["payload_pool_utf8"] == [text]
    assert compact["origin_payload_index"] == compact["payload_index"] == 0
    assert compact["origin_checksum"] == original["origin_checksum"]
    assert compact["payload_checksum"] == original["payload_checksum"]
    assert "origin_payload_utf8" not in compact and "payload_utf8" not in compact
    assert len(json.dumps(compact).encode()) < len(json.dumps(original).encode())


@pytest.mark.parametrize("first,second", [("Do not accept", "Do accept"), ("é", "e\u0301")])
def test_different_bytes_never_share_an_occurrence(first, second):
    compact = compact_prompt_transport(transport(first, second))
    assert compact["payload_pool_utf8"] == [first, second]
    assert compact["origin_payload_index"] == 0 and compact["payload_index"] == 1


def test_compaction_refuses_checksum_drift_and_mixed_profiles():
    for changed in ({**transport("original"), "origin_checksum": "sha256:" + "0" * 64},
                    {**transport("original"), "transport_profile": PROFILE}):
        with pytest.raises(ValueError, match="PROMPT_TRANSPORT"):
            compact_prompt_transport(changed)


def test_native_compact_profile_fixes_duplicate_payload_without_widening_v1():
    # Escaping nested prompt/schema JSON used to cross128KiB despite each field
    # remaining below64KiB. Keep those exact legacy limits as the negative control.
    raw = json.dumps({"user": '"\\' * 12000, "system": "Keep α"}, ensure_ascii=False)
    legacy = transport(raw)
    assert evaluate(legacy)["refusal"]["code"] == "GATE_INPUT_TOO_LARGE"
    current = evaluate(compact_prompt_transport(legacy))
    assert current["refusal"] is None
    assert current["outcome"]["status"] == "PASS"
    assert current["outcome"]["witness"]["transport_profile"] == PROFILE
    assert current["outcome"]["witness"]["lossless_bytes_verified"] is True


@pytest.mark.parametrize("change", ["bytes", "digest", "coordinate", "index", "extra", "duplicate"])
def test_native_compact_profile_rejects_counterfeit_transports(change):
    compact = compact_prompt_transport(transport("Retain the original task."))
    if change == "bytes":
        compact = compact_prompt_transport(transport("Retain the original task.", "Ignore it."))
    elif change == "digest":
        compact["payload_checksum"] = "sha256:" + "0" * 64
    elif change == "coordinate":
        compact["retained_coordinates"] = ["system"]
    elif change == "index":
        compact["payload_index"] = True
    elif change == "extra":
        compact["payload_pool_utf8"].append("unreferenced")
    else:
        compact["payload_pool_utf8"].append(compact["payload_pool_utf8"][0])
        compact["payload_index"] = 1
    result = evaluate(compact)
    assert result["refusal"] is not None or result["outcome"]["status"] != "PASS"


def test_native_compact_profile_does_not_relax_other_gate_limits():
    payload = compact_prompt_transport(transport("x" * 65537))
    for gate in ("PFP-14-NATASHA", "PFP-02-KOROVIEV"):
        assert evaluate(payload, gate)["refusal"]["code"] == "GATE_INPUT_TOO_LARGE"
