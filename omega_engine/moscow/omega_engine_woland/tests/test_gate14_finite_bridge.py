"""Finite Natasha projection retains actual bytes; trust remains with the host."""

import copy
import hashlib

import pytest

from omega_engine_woland.infrastructure.gate_occurrences import (
    gate14_transport_preserved, gate14_transport_projection,
)


def payload(origin="Do not erase α", received="Do not erase α"):
    digest = lambda text: "sha256:" + hashlib.sha256(text.encode()).hexdigest()
    return {"snapshot_id": "actual-turn", "origin_payload_utf8": origin,
        "payload_utf8": received, "origin_checksum": digest(origin),
        "payload_checksum": digest(received), "origin_coordinates": ["system", "user"],
        "retained_coordinates": ["user", "system", "system"], "dropped_coordinates": []}


def test_finite_projection_preserves_ordered_utf8_but_uses_coordinate_sets():
    projected = gate14_transport_projection(payload())
    assert projected["schema_version"] == "woland.gate14-transport-projection.v1"
    assert bytes(projected["origin_bytes"]).decode() == "Do not erase α"
    assert projected["origin_bytes"] == projected["received_bytes"]
    assert projected["origin_coordinates"] == ["system", "user"]
    assert projected["retained_coordinates"] == ["user", "system", "system"]
    assert gate14_transport_preserved(projected) is True


@pytest.mark.parametrize("change", ["byte", "drop", "coordinate"])
def test_computed_finite_negatives_require_an_actual_difference(change):
    current = payload()
    if change == "byte":
        current = payload(received="Erase α")
    elif change == "drop":
        current["dropped_coordinates"] = ["user"]
    else:
        current["retained_coordinates"] = ["system"]
    assert gate14_transport_preserved(gate14_transport_projection(current)) is False


@pytest.mark.parametrize("field,value", [("origin_checksum", "sha256:" + "0" * 64),
    ("retained_coordinates", [True]), ("transport_profile", "invented.v9")])
def test_invalid_field_cannot_supply_a_finite_projection(field, value):
    changed = payload()
    changed[field] = value
    with pytest.raises(ValueError, match="GATE14_PROJECTION"):
        gate14_transport_projection(changed)


def test_pool_profile_expands_to_the_same_finite_byte_witness():
    legacy = payload("Keep α", "Erase α")
    pooled = copy.deepcopy(legacy)
    del pooled["origin_payload_utf8"], pooled["payload_utf8"]
    pooled.update(transport_profile="woland.pfp-transport-pool.v2",
        payload_pool_utf8=["Keep α", "Erase α"], origin_payload_index=0, payload_index=1)
    projected = gate14_transport_projection(pooled)
    expected = gate14_transport_projection(legacy)
    expected["transport_profile"] = "woland.pfp-transport-pool.v2"
    assert projected == expected
    pooled["origin_payload_utf8"] = "Keep α"
    with pytest.raises(ValueError, match="GATE14_PROJECTION"):
        gate14_transport_projection(pooled)


def test_actual_checked_occurrence_retains_projection_and_refuses_changed_field():
    import json
    from dataclasses import replace
    from omega_engine_woland.tests.test_gate_occurrences import setup
    from omega_engine.moscow.operads.skill_operad.resolver.native_runtime import run_native

    wire, inventory, checker = setup()
    consumed = []
    receipt = run_native(inventory, wire, ["source"],
        {"prepare": lambda _: payload(received="Erase α"),
         "consume": lambda value: consumed.append(value)}, {}, occurrence_checker=checker)
    assert receipt.null_tree and not consumed and len(receipt.steps) == 1
    invocation, rejection = receipt.null_tree.invocations[0], receipt.null_tree.rejected_occurrences[0]
    scope = json.loads(rejection.scope_json)
    assert scope["finite_predicate_projection"] == gate14_transport_projection(scope["capture"]["request"]["payload"])
    assert bytes(scope["finite_predicate_projection"]["received_bytes"]).decode() == "Erase α"
    assert scope["native_model_binding"]["occurrences"][0]["ordinal"] == invocation.ordinal
    assert scope["finite_predicate_binding"]["ordinal"] == invocation.ordinal
    assert scope["finite_predicate_binding"]["native_model_sha256"] == scope["native_model_binding_sha256"]
    assert scope["finite_predicate_binding"]["input_sha256"] == hashlib.sha256(invocation.args_json.encode()).hexdigest()
    assert checker.replay_rejection(invocation, rejection) is True
    scope["finite_predicate_projection"]["received_bytes"][0] += 1
    changed = replace(rejection, scope_json=json.dumps(scope, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    with pytest.raises(ValueError, match="FINITE_PROJECTION_CHANGED"):
        checker.replay_rejection(invocation, changed)
    scope = json.loads(rejection.scope_json)
    scope["finite_predicate_binding"]["ordinal"] += 1
    changed = replace(rejection, scope_json=json.dumps(scope, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    with pytest.raises(ValueError, match="FINITE_PROJECTION_CHANGED"):
        checker.replay_rejection(invocation, changed)
