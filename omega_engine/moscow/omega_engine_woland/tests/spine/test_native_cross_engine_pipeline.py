"""Bounded native detectors -> offline native bout -> real canonical IC stores.

Outer non-fixture orchestration is exercised with an explicitly offline fixture
bout port. This does not exercise paid seats or confer checker/admission authority.
"""

from __future__ import annotations

import hashlib
import json
import os
from dataclasses import replace
from pathlib import Path

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_catalog_bytes,
)
from omega_engine_woland.infrastructure.estates.oewas_native_anti_skill import (
    load_native_anti_skill_gate,
)
from omega_engine_woland.runtime import build_woland_swarm
from omega_engine_woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm


def _swarm(tmp_path):
    binary = Path(os.environ["OMEGA_SYMBOL_GAME_HOST"])
    gate = load_native_anti_skill_gate(
        binary, hashlib.sha256(binary.read_bytes()).hexdigest()
    ).unwrap()
    swarm = build_woland_swarm(
        OmegaEngineWolandSwarm,
        repo_root=tmp_path,
        specialization=RESEARCH_PROFILE_V01,
        anti_skill_gate=gate,
    )
    native_bout = swarm.spine.bout
    calls = []
    outcomes = []

    class OfflineNativeBout:
        def execute_bout(self, request):
            calls.append(request)
            produced = native_bout.execute_bout(replace(request, fixture_mode=True))
            outcomes.append(produced.unwrap())
            return produced

    swarm.spine = replace(swarm.spine, bout=OfflineNativeBout())
    return swarm, gate, calls, outcomes


def test_native_gate_and_candidate_readback_share_exact_task_run_and_ic_root(tmp_path):
    swarm, gate, calls, outcomes = _swarm(tmp_path)
    result = swarm.run_bout(
        "Finite cross-engine ingress control", "parity-009", fixture_mode=False,
        carrier_context={"live_execution": {"max_cost_microusd": 50_000}},
    ).unwrap()
    assert len(calls) == 1
    assert result.dispatch_decision.disposition == "CLEAR"
    assert result.seal_decision.disposition == "CLEAR"
    assert (
        result.dispatch_decision.registry_id
        == result.seal_decision.registry_id
        == gate.snapshot.registry_id
    )
    assert result.outcome.status == "NOT_MEASURED"
    assert result.routing_terminal == "RequiresLift"
    assert result.authority_effect == "None"
    assert result.composted_antibody_ids
    repository = PharmacyCatalogRepository(tmp_path, byte_source=filesystem_catalog_bytes)
    entries = repository.load_catalog()["antibodies"]
    for identity in result.composted_antibody_ids:
        entry = entries[identity]
        assert entry["source_run_id"] == result.outcome.receipt_id
        assert entry["source_task_id"] == "parity-009"
        assert entry["pharmacy_status"] == "candidate"
        assert entry["authority_effect"] == "None"
        assert json.loads((repository.candidates_dir / f"{identity}.json").read_bytes()) == entry
    assert swarm.spine.immune.admitted_guidance().unwrap().lines == ()
    packet_file = swarm.spine.sgt.packet_file
    assert packet_file.is_relative_to(tmp_path / "_ic")
    packets = [json.loads(line) for line in packet_file.read_bytes().splitlines()]
    assert packets[-1]["turn"]["task_key"] == "parity-009"
    assert packets[-1]["turn"]["receipt_id"] == result.outcome.receipt_id
    assert not (tmp_path / "_intelligence").exists()


def test_actual_native_refusal_stops_executor_and_estate_writes(tmp_path):
    swarm, gate, calls, outcomes = _swarm(tmp_path)
    result = swarm.run_bout(
        "Finite authority overclaim control",
        "parity-refuse",
        fixture_mode=False,
        request_external_admission=True,
        carrier_context={"live_execution": {"max_cost_microusd": 50_000}},
    )
    assert result.is_err
    assert result.unwrap_err().code == "ANTI_SKILL_PRE_DISPATCH_UNCLEARED"
    assert calls == []
    assert not swarm.spine.sgt.packet_file.exists()
    assert not PharmacyCatalogRepository.catalog_path(tmp_path).exists()


def test_candidate_storage_failure_is_residual_and_keeps_native_bout_verdict(tmp_path, monkeypatch):
    swarm, gate, calls, outcomes = _swarm(tmp_path)

    def disk_failure(self, antibody):
        raise OSError("controlled candidate disk failure")

    monkeypatch.setattr(PharmacyCatalogRepository, "save_antibody", disk_failure)
    result = swarm.run_bout(
        "Finite storage failure control", "parity-store-fail", fixture_mode=False,
        carrier_context={"live_execution": {"max_cost_microusd": 50_000}},
    ).unwrap()
    assert len(calls) == 1
    assert result.outcome.status == "NOT_MEASURED"
    assert result.outcome is outcomes[0]
    assert result.outcome.terminal_verdict == "COMPOSTED"
    assert result.routing_terminal == "RequiresLift"
    assert result.composted_antibody_ids == ()
    assert "OEEIS_COMPOST_FAILED" in {r.code for r in result.estate_residuals}
    assert result.dispatch_decision.disposition == result.seal_decision.disposition == "CLEAR"
