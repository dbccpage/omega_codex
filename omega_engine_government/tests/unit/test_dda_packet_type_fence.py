"""Exact role admission is independent of semantic claims and Python -O."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

import pytest

from omega_engine_governance.contracts import (
    CochainComplexData, DDAPacketTypeError, FidelityPacket,
    ObstructionDescentPacket, ProposalEnvelope, assert_packet_type_separation,
    require_proposal_envelope,
)

ROOT = Path(__file__).resolve().parents[3]
PROBE = ROOT / "omega_engine_governance/tests/fixtures/dda_packet_type_probe.py"
ROLES = ("proposal", "fidelity", "obstruction")


def packets():
    proposal = ProposalEnvelope("p", "f", "0"*64, "1"*64, "fixture://p")
    fidelity = FidelityPacket(proposal, "fixture", False, False, "not verified")
    obstruction = ObstructionDescentPacket("o", CochainComplexData([], [], {}), "fixture")
    return proposal, fidelity, obstruction


def test_exact_types_return_none_without_certifying_false_semantic_flags():
    proposal, fidelity, obstruction = packets()
    assert require_proposal_envelope(proposal) is proposal
    assert assert_packet_type_separation(proposal, fidelity, obstruction) is None
    assert fidelity.shape_check_passed is False and fidelity.semantic_check_passed is False
    assert all(p.authority_effect == "None" for p in (proposal, fidelity, obstruction))


@pytest.mark.parametrize("position", range(3), ids=ROLES)
def test_missing_role_has_bounded_named_type_refusal(position):
    values = list(packets())
    values[position] = None
    with pytest.raises(DDAPacketTypeError) as caught:
        assert_packet_type_separation(*values)
    error = caught.value
    assert type(error) is DDAPacketTypeError and isinstance(error, TypeError)
    assert error.code == "DDA_PACKET_TYPE_MISMATCH" and error.role == ROLES[position]
    assert error.authority_effect == "None"
    assert error.args == ("DDA_PACKET_TYPE_MISMATCH:" + ROLES[position],)


@pytest.mark.parametrize("position", range(3), ids=ROLES)
def test_subclass_is_not_the_declared_exact_packet_type(position):
    values = list(packets())
    child_type = type("PacketSubclass", (type(values[position]),), {})
    # A subclass has the inherited field data and can pass a duck-type consumer.
    child = object.__new__(child_type)
    child.__dict__.update(values[position].__dict__)
    values[position] = child
    with pytest.raises(DDAPacketTypeError) as caught:
        assert_packet_type_separation(*values)
    assert caught.value.role == ROLES[position]


@pytest.mark.parametrize("position", range(3), ids=ROLES)
def test_spoofed_class_is_not_an_exact_packet_type(position):
    values = list(packets())
    expected_type = type(values[position])

    class Spoof:
        @property
        def __class__(self):
            return expected_type

    values[position] = Spoof()
    with pytest.raises(DDAPacketTypeError) as caught:
        assert_packet_type_separation(*values)
    assert caught.value.role == ROLES[position]


@pytest.mark.parametrize("position", range(3), ids=ROLES)
def test_fence_does_not_read_untrusted_attributes_or_representation(position):
    class Trap:
        def __getattribute__(self, name):
            raise RuntimeError("UNTRUSTED_ATTRIBUTE_READ")

        def __repr__(self):
            raise RuntimeError("UNTRUSTED_REPR_READ")

    values = list(packets())
    values[position] = Trap()
    with pytest.raises(DDAPacketTypeError) as caught:
        assert_packet_type_separation(*values)
    assert caught.value.role == ROLES[position]


@pytest.mark.parametrize("left,right", [(0, 1), (0, 2), (1, 2)])
def test_aliased_roles_are_rejected_by_exact_type(left, right):
    values = list(packets())
    values[right] = values[left]
    with pytest.raises(DDAPacketTypeError) as caught:
        assert_packet_type_separation(*values)
    assert caught.value.role == ROLES[right]


@pytest.mark.parametrize("optimization", [0, 1, 2])
def test_fresh_interpreter_enforces_all_packet_roles_under_optimization(optimization):
    options = [] if optimization == 0 else ["-" + "O" * optimization]
    result = subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", *options, str(PROBE), str(ROOT)],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=60, check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    payload = json.loads(result.stdout)
    assert payload["optimization"] == optimization
    assert payload["status"] == "TYPE_FENCE_ENFORCED"
    assert payload["authority_effect"] == "None" and payload["failures"] == []
    rows = payload["observations"]
    assert len(rows) == 9 and all(row["matched"] for row in rows)
    assert [row["case"] for row in rows if row["accepted"]] == ["valid_exact_types"]
