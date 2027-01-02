"""STORY-030-004: omega.work_packet.v1 schema."""

from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.evidence_status import (
    EvidenceStatus,
)

from omega_engine_governance.domain.swarm_control.work_packet_v1 import (
    WorkPacketV1,
    validate_work_packet,
)
from omega_engine_governance.domain.swarm_control.authority_effect_v1 import (
    AuthorityEffectV1,
)
from omega_engine_governance.domain.swarm_control.work_packet_validation_error import (
    WorkPacketValidationError,
)

def _minimal(**overrides):
    base = {
        "packet_id": "P01",
        "base_epoch_sha": "a" * 40,
        "branch": "feat/x",
        "worktree_id": "W01",
        "read_paths": ["omega_engine/"],
        "write_paths": [
            "omega_engine/omega_engine_operations/use_cases/swarm_control/"
        ],
        "exclusive_resources": [],
        "forbidden_paths": ["omega_engine/src/"],
        "residual_slots": [],
        "authority_effect": "None",
    }
    base.update(overrides)
    return base

def test_valid_minimal_packet_passes_once():
    pkt = validate_work_packet(_minimal())
    assert pkt.packet_id == "P01"
    assert pkt.schema == "omega.work_packet.v1"
    assert len(pkt.write_paths) == 1
    assert pkt.authority_effect is AuthorityEffectV1.NONE

def test_missing_write_paths_fails():
    raw = _minimal()
    del raw["write_paths"]
    with pytest.raises(WorkPacketValidationError) as ei:
        validate_work_packet(raw)
    assert ei.value.residual == "MISSING_FIELD:write_paths"

def test_empty_packet_id_fails():
    with pytest.raises(WorkPacketValidationError) as ei:
        validate_work_packet(_minimal(packet_id="  "))
    assert ei.value.residual == "EMPTY_PACKET_ID"

def test_invalid_authority_effect_fails():
    with pytest.raises(WorkPacketValidationError) as ei:
        validate_work_packet(_minimal(authority_effect="Approved"))
    assert "INVALID_AUTHORITY_EFFECT" in ei.value.residual

def test_empty_write_paths_list_fails():
    with pytest.raises(WorkPacketValidationError) as ei:
        validate_work_packet(_minimal(write_paths=[]))
    assert ei.value.residual == "EMPTY_WRITE_PATHS"

def test_direct_work_packet_cannot_bypass_authority_fence():
    fields = {
        "packet_id": "P01",
        "base_epoch_sha": "a" * 40,
        "branch": "feat/x",
        "worktree_id": "W01",
        "read_paths": ("omega_engine/",),
        "write_paths": ("omega_engine_operations/",),
        "exclusive_resources": (),
        "forbidden_paths": (),
        "residual_slots": (),
    }
    with pytest.raises(WorkPacketValidationError):
        WorkPacketV1(**fields, authority_effect="Approved")
    with pytest.raises(WorkPacketValidationError):
        WorkPacketV1(**fields, authority_effect="none")
    with pytest.raises(WorkPacketValidationError):
        WorkPacketV1(**fields, authority_effect=EvidenceStatus.MISSING)
    assert WorkPacketV1(**fields, authority_effect="None").authority_effect is (
        AuthorityEffectV1.NONE
    )
