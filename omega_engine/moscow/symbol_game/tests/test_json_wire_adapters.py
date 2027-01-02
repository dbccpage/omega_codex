"""JSON adapters use the current envelope contract and retain refusal checks."""

from __future__ import annotations

import json

import pytest

from omega_engine_pfp.domain.entities.packet_envelope import PACKET_SCHEMA, PacketEnvelopeV2
from omega_engine_pfp.domain.exceptions import PacketSchemaError
from omega_engine_pfp.domain.shared_kernel.canonical import CanonicalizationError
from omega_engine_pfp.infrastructure.serialization.json_wire import (
    ENVELOPE_SCHEMA_V2,
    deserialize_envelope_v2,
    serialize_envelope_v2,
    write_content_addressed_json,
)


def _packet() -> PacketEnvelopeV2:
    return PacketEnvelopeV2(
        task_id="adapter-task",
        packet_family="adapter-family",
        carrier_id="adapter-carrier",
        initial_state_hash="a" * 64,
        payload={"text": "alpha", "count": 2},
        constraints=("bounded",),
        protected_boundaries=("input",),
    )


def test_current_envelope_round_trip_preserves_identity_and_wire() -> None:
    packet = _packet()
    encoded = serialize_envelope_v2(packet)
    decoded = deserialize_envelope_v2(encoded)
    assert ENVELOPE_SCHEMA_V2 == PACKET_SCHEMA
    assert decoded.packet_id == packet.packet_id
    assert decoded.to_dict() == packet.to_dict()
    assert serialize_envelope_v2(decoded) == encoded


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("packet_id", "b" * 64),
        ("authority_effect", "Promoted"),
        ("schema_version", "omega.symbol-game.envelope.v2"),
        ("step_budget", True),
    ],
)
def test_adapter_does_not_bypass_domain_wire_validation(field: str, value: object) -> None:
    wire = _packet().to_dict()
    wire[field] = value
    with pytest.raises(CanonicalizationError):
        deserialize_envelope_v2(json.dumps(wire))


def test_invalid_json_has_typed_adapter_error() -> None:
    with pytest.raises(PacketSchemaError):
        deserialize_envelope_v2("{")


@pytest.mark.parametrize("mutation", ["missing", "unknown", "not-object"])
def test_invalid_wire_shape_is_refused(mutation: str) -> None:
    wire = _packet().to_dict()
    if mutation == "missing":
        del wire["task_id"]
    elif mutation == "unknown":
        wire["unexpected"] = "field"
    else:
        wire = []
    with pytest.raises(CanonicalizationError):
        deserialize_envelope_v2(json.dumps(wire))


def test_content_addressed_writer_refuses_existing_different_bytes(tmp_path) -> None:
    output = write_content_addressed_json(tmp_path, "packet", {"n": 1})
    assert write_content_addressed_json(tmp_path, "packet", {"n": 1}) == output
    output.write_bytes(b"changed\n")
    with pytest.raises(CanonicalizationError, match="different bytes"):
        write_content_addressed_json(tmp_path, "packet", {"n": 1})
