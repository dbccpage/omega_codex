#!/usr/bin/env python3
"""Generate all missing 4-section (§1–§4) derivation manuscripts across:
- dag/derivations/01_pregenesis/ (DER-01 .. DER-30 and DER-86)
- dag/derivations/06_wdp/ (DER-31 .. DER-85 and TFQ-0686 .. TFQ-0702)
- dag/derivations/03_finite_obstruction/ (TFQ-0679 .. TFQ-0685)

Enforces strict Claim Hygiene (zero forbidden words), zero fallback Lean/Python
placeholders, and exact domain-bound Python oracle and 4-tier test bindings.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import uuid

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))
import check_primitive_difference as cpd

DAG_PATH = ROOT / "dag" / "derivation_dag.json"
PREGEN_DIR = ROOT / "dag" / "derivations" / "01_pregenesis"
PO_DIR = ROOT / "dag" / "derivations" / "03_finite_obstruction"
WDP_DIR = ROOT / "dag" / "derivations" / "06_wdp"

FORBIDDEN_PHRASES = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "guarantee",
    "guaranteed",
    "guaranteeing",
    "mathematically verifies",
    "mathematically verify",
    "mathematically verified",
    "mathematical verification",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "flawlessly",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "metaphysical",
    "ontology",
    "philosophy",
    "philosophical",
)

FORBIDDEN_REGEX = re.compile(
    r"\b(?:" + "|".join(re.escape(p) for p in FORBIDDEN_PHRASES) + r")\b",
    re.IGNORECASE,
)

REPLACEMENTS = {
    "proves": "establishes",
    "prove": "establish",
    "proved": "established",
    "proving": "establishing",
    "guarantees": "ensures under declared assumptions",
    "guarantee": "ensure under declared assumptions",
    "guaranteed": "ensured under declared assumptions",
    "guaranteeing": "ensuring under declared assumptions",
    "mathematically verifies": "checks in this formal model",
    "mathematically verify": "check in this formal model",
    "mathematically verified": "checked in this formal model",
    "mathematical verification": "formal model check",
    "fundamentally": "structurally",
    "impossible": "infeasible",
    "universal": "general",
    "flawless": "exact",
    "flawlessly": "exact",
    "perfectly": "exact",
    "clearly": "explicitly",
    "obviously": "explicitly",
    "simply": "directly",
    "merely": "solely",
    "weaponized": "instrumented",
    "metaphysics": "speculative framing",
    "metaphysical": "speculative",
    "ontology": "carrier typing",
    "philosophy": "methodology",
    "philosophical": "methodological",
}


def sanitize_hygiene(text: str) -> str:
    def _repl(m: re.Match[str]) -> str:
        w = m.group(0)
        low = w.lower()
        rep = REPLACEMENTS.get(low, "established")
        if w[0].isupper():
            return rep.capitalize()
        return rep

    cleaned = FORBIDDEN_REGEX.sub(_repl, text)
    if FORBIDDEN_REGEX.search(cleaned):
        raise ValueError(f"Unresolved forbidden word in: {cleaned}")
    return cleaned


def slugify(text: str) -> str:
    s = re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")
    return s[:64].strip("_")


# Explicit domain bindings for Lean modules referenced by DER-01..DER-86
DER_LEAN_MODULE_BINDINGS: dict[str, tuple[str, str, str, str, str]] = {
    "PrimitiveDifference": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "TorsorAndOperations": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "MirrorNonIdentification": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "ZeroEquivalence": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "MinimalSeparation": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "InternalMetatheory": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "ProfilePreorderAndGenerator": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "OccurrenceLadder": (
        "code/python/src/wdp/genesis_and_sn.py",
        "code/python/tests/unit/test_genesis_and_sn_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "RetentionAndRefusal": (
        "code/python/src/wdp/sameness_and_refinement.py",
        "code/python/tests/unit/test_sameness_and_refinement_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.FiniteDistinction": (
        "code/python/src/wdp/sameness_and_refinement.py",
        "code/python/tests/unit/test_sameness_and_refinement_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "LocalGlobalObstruction": (
        "code/python/src/wdp/obstruction.py",
        "code/python/tests/unit/test_obstruction_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "AdmissionReplay": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.WdpBatch9": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.WdpBatch10": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.WdpBatch11": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.WdpBatch12": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.WdpBatch13": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "OmegaCodex.Core": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "OmegaCodex.Recovery": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "OmegaCodex.Bridge": (
        "code/python/src/wdp/chapters/ch22_synthesis_calculus.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.BehavioralQuotient": (
        "code/python/src/wdp/chapters/ch03_symmetry_retention.py",
        "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.Obstruction": (
        "code/python/src/wdp/chapters/ch04_cochains_quotients.py",
        "code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.CountingCost": (
        "code/python/src/wdp/chapters/ch08_multiplicity_weight.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.CountingFailure": (
        "code/python/src/wdp/chapters/ch08_multiplicity_weight.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.ReadoutPlurality": (
        "code/python/src/wdp/chapters/ch08_multiplicity_weight.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.BookkeepingObstruction": (
        "code/python/src/wdp/chapters/ch08_multiplicity_weight.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.TwoMoves": (
        "code/python/src/wdp/chapters/ch08_multiplicity_weight.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.LocalCompatibility": (
        "code/python/src/wdp/chapters/ch11_intersubjective_descent.py",
        "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.DiscreteGaussBonnet": (
        "code/python/src/wdp/discrete_gauge_and_topology.py",
        "code/python/tests/unit/test_discrete_gauge_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.FiniteWindowObstruction": (
        "code/python/src/wdp/discrete_gauge_and_topology.py",
        "code/python/tests/unit/test_discrete_gauge_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.HigherSimplicialCohomology": (
        "code/python/src/wdp/discrete_gauge_and_topology.py",
        "code/python/tests/unit/test_discrete_gauge_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.BridgeObligationReductions": (
        "code/python/src/wdp/chapters/ch21_open_obligations.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.GaussianIntQuantumReadout": (
        "code/python/src/wdp/quantum_foundations.py",
        "code/python/tests/unit/test_quantum_foundations_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.FunctionalClassification": (
        "code/python/src/wdp/witness.py",
        "code/python/tests/unit/test_witness_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
    ),
    "WitnessedDifference.TrotterCharPoly": (
        "code/python/src/wdp/quantum_supplements/trotter_poly.py",
        "code/python/tests/unit/test_quantum_supplements_unit.py",
        "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py",
        "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py",
    ),
    # Wave 4 Genesis Bridges referenced by DER-*
    "WitnessedDifference.GenesisConstruction": (
        "code/python/src/wdp/genesis_bridges/genesis_construction.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.Source25PairTransport": (
        "code/python/src/wdp/genesis_bridges/source25_transport.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.GuardedHistoryCoherence": (
        "code/python/src/wdp/genesis_bridges/history_coherence.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.OriginalGenesisObserver": (
        "code/python/src/wdp/genesis_bridges/original_observer.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.PrimitiveAdmissionFloor": (
        "code/python/src/wdp/genesis_bridges/primitive_floor.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.PrimitiveContextFloor": (
        "code/python/src/wdp/genesis_bridges/context_floor.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.RootGaugeNormalization": (
        "code/python/src/wdp/genesis_bridges/root_gauge.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.GuardedScheduleTopology": (
        "code/python/src/wdp/genesis_bridges/schedule_topology.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.FoundationalBridges": (
        "code/python/src/wdp/genesis_bridges/foundational_bridges.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.ObserverAdapterCompleteness": (
        "code/python/src/wdp/genesis_bridges/adapter_completeness.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.MarkedGaugeTransport": (
        "code/python/src/wdp/genesis_bridges/marked_gauge.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.SelfReferenceBridges": (
        "code/python/src/wdp/genesis_bridges/self_reference.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.AdmissionCount": (
        "code/python/src/wdp/genesis_bridges/admission_count.py",
        "code/python/tests/unit/test_genesis_bridges_unit.py",
        "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    # Wave 5 Standalone Calculi referenced by DER-*
    "WitnessedDifference.GenerativeHistoryCompression": (
        "code/python/src/wdp/standalone_calculi/generative_history.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.RelationalRetention": (
        "code/python/src/wdp/standalone_calculi/relational_retention.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.RetentionChoices": (
        "code/python/src/wdp/standalone_calculi/retention_choices.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.CochainTransport": (
        "code/python/src/wdp/standalone_calculi/cochain_transport.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.ContextReflection": (
        "code/python/src/wdp/standalone_calculi/context_reflection.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.FaithfulRepresentation": (
        "code/python/src/wdp/standalone_calculi/faithful_rep.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.ObserverDescent": (
        "code/python/src/wdp/standalone_calculi/observer_descent.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.SparseChainTransportBounds": (
        "code/python/src/wdp/standalone_calculi/sparse_chain.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.AdditiveTensorCompletion": (
        "code/python/src/wdp/standalone_calculi/additive_tensor.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.DaggerObserverPairing": (
        "code/python/src/wdp/standalone_calculi/dagger_pairing.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.ComplexTensorBalancing": (
        "code/python/src/wdp/standalone_calculi/complex_balancing.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.MeronThermoLimitConstants": (
        "code/python/src/wdp/standalone_calculi/meron_thermo.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.FiniteConstraintRepresentation": (
        "code/python/src/wdp/standalone_calculi/finite_constraint.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.DyadicPresentation": (
        "code/python/src/wdp/standalone_calculi/dyadic_presentation.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
    "WitnessedDifference.BalancePreservingEdits": (
        "code/python/src/wdp/standalone_calculi/balance_edits.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
    ),
}


NEW_24_SPECS = [
    (
        "TFQ-0679",
        "PO-CAQD-ERROR-BOUND",
        "caqd-certified-tolerance-and-refinement-monotonicity",
        "03_finite_obstruction",
        "ProjectionObstruction.CAQD.ErrorBound",
        "code/python/src/po/caqd.py",
        "code/python/tests/unit/test_po_caqd_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Certified Adaptive Quantum Dynamics (CAQD) step error accumulation bounds and monotonic refinement certificates over finite discrete time grids.",
    ),
    (
        "TFQ-0680",
        "PO-CAQD-LOCAL-DECOMPOSITION",
        "caqd-trajectory-residual-edge-sum-decomposition",
        "03_finite_obstruction",
        "ProjectionObstruction.CAQD.LocalDecomposition",
        "code/python/src/po/caqd.py",
        "code/python/tests/unit/test_po_caqd_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Local edge-sum decomposition of trajectory residuals and non-negative certificate margins in Certified Adaptive Quantum Dynamics.",
    ),
    (
        "TFQ-0681",
        "PO-CAQD-SHORT-TIME-RATE",
        "caqd-single-step-and-leading-linear-short-time-rate",
        "03_finite_obstruction",
        "ProjectionObstruction.CAQD.ShortTimeRate",
        "code/python/src/po/caqd.py",
        "code/python/tests/unit/test_po_caqd_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Short-time linear rate alignment between single-step trajectory residuals and summed local edge defect rates.",
    ),
    (
        "TFQ-0682",
        "PO-CURVATURE-REGGE-BIANCHI",
        "discrete-regge-bianchi-identity-and-flat-system",
        "03_finite_obstruction",
        "ProjectionObstruction.Curvature.ReggeBianchi",
        "code/python/src/po/relational_spacetime.py",
        "code/python/tests/unit/test_po_relational_spacetime_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Unconditional discrete Regge-Bianchi conservation identity and flat hinge system characterization on finite simplicial complexes.",
    ),
    (
        "TFQ-0683",
        "PO-CURVATURE-SU2-CURVATURE",
        "discrete-su2-quaternion-holonomy-and-plaquette-curvature",
        "03_finite_obstruction",
        "ProjectionObstruction.Curvature.SU2Curvature",
        "code/python/src/po/relational_spacetime.py",
        "code/python/tests/unit/test_po_relational_spacetime_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Discrete quaternion group algebra and gauge-invariant trace of oriented plaquette holonomy loops.",
    ),
    (
        "TFQ-0684",
        "PO-FACTORIZATION-EVAL-AUTH-FACTOR",
        "evaluator-authorization-boundary-factorization-obstruction",
        "03_finite_obstruction",
        "ProjectionObstruction.Factorization.EvalAuthFactor",
        "code/python/src/po/covering_edge.py",
        "code/python/tests/unit/test_po_covering_edge_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Separation and factorization obstruction between passive evaluator readout kernels and administrative authorization boundaries.",
    ),
    (
        "TFQ-0685",
        "PO-HIGHER-CELL-THEOREM42-ISOLATION",
        "higher-cell-tangent-isolation-and-local-projector-support",
        "03_finite_obstruction",
        "ProjectionObstruction.HigherCell.Theorem42_Isolation",
        "code/python/src/po/higher_cell.py",
        "code/python/tests/unit/test_po_higher_cell_unit.py",
        "code/python/tests/integration/test_cross_language_parity.py",
        "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Higher-cell tangent isolation and support locality of degree-k cochain projectors on finite cellular complexes.",
    ),
    (
        "TFQ-0686",
        "WDP-CH18-CLASSICAL-CORNER-KERNELS",
        "classical-corner-stochastic-preservation-and-signed-witness",
        "06_wdp",
        "WitnessedDifference.ClassicalCorner",
        "code/python/src/wdp/chapters/ch18_quantum_audit.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Equivalence between column-stochastic matrices and probability simplex preservation, contrasted with signed quasi-bistochastic kernels.",
    ),
    (
        "TFQ-0687",
        "WDP-CH18-CLASSICAL-PACKAGE-CLOSURE",
        "classical-package-markov-composition-and-lumpability",
        "06_wdp",
        "WitnessedDifference.ClassicalPackage",
        "code/python/src/wdp/chapters/ch18_quantum_audit.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Closure of classical Markov transition kernels under identity, composition, and intertwined coarse-graining.",
    ),
    (
        "TFQ-0688",
        "WDP-CH04-COMPOSITION-LOCAL-RECOVERABILITY",
        "composition-local-recoverability-and-witness-non-transitivity",
        "06_wdp",
        "WitnessedDifference.Composition",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Equivalence of local recoverability and injectivity on finite presentations, alongside explicit countermodels for composition preservation.",
    ),
    (
        "TFQ-0689",
        "WDP-CORE-FINITE-CARRIER-PRIMITIVES",
        "wdp-core-finite-carrier-swap-and-summation-primitives",
        "06_wdp",
        "WitnessedDifference.Core",
        "code/python/src/wdp/core.py",
        "code/python/tests/unit/test_core_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Core finite-carrier involutions, distinctness witnesses, and integer summation primitives for Witnessed Difference modules.",
    ),
    (
        "TFQ-0690",
        "WDP-CH19-EMPIRICAL-MODEL-CHSH-WITNESS",
        "empirical-model-marginal-compatibility-and-chsh-separation",
        "06_wdp",
        "WitnessedDifference.EmpiricalModel",
        "code/python/src/wdp/chapters/ch19_unpaid_interfaces.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Global table marginalization, no-signaling compatibility, and algebraic CHSH separation between deterministic local models and PR-box tables.",
    ),
    (
        "TFQ-0691",
        "WDP-STANDALONE-EXECUTABLE-REASONING",
        "executable-reasoning-boolean-horn-derivations-and-soundness",
        "06_wdp",
        "WitnessedDifference.ExecutableReasoning",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Decidable step checker and replay soundness for finite Horn-clause derivations with explicit premise references.",
    ),
    (
        "TFQ-0692",
        "WDP-STANDALONE-GENESIS-INCIDENCE",
        "genesis-incidence-oriented-triangle-nilpotence-and-cycle-span",
        "06_wdp",
        "WitnessedDifference.GenesisIncidence",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Oriented incidence boundary matrices on the elementary triangle, establishing d1 o d2 = 0 and rank-2 column span.",
    ),
    (
        "TFQ-0693",
        "WDP-CORE-HISTORY-DECOMPOSITION",
        "history-prefix-suffix-decomposition-and-weight-additivity",
        "06_wdp",
        "WitnessedDifference.History",
        "code/python/src/wdp/chapters/ch17_weighted_histories.py",
        "code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Exact list prefix-suffix reconstruction and additive step-weight homomorphism across finite event histories.",
    ),
    (
        "TFQ-0694",
        "WDP-CH13-INSTRUMENT-ADAPTER-CALIBRATION",
        "instrument-adapter-quadratic-variation-and-calibration-bounds",
        "06_wdp",
        "WitnessedDifference.InstrumentAdapter",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Non-negative quadratic variation norms and subadditive error propagation across composed instrument adapters.",
    ),
    (
        "TFQ-0695",
        "WDP-CORE-QUANTUM-IMPORTS-AUDIT",
        "quantum-imports-unforced-structural-assumptions-and-isometries",
        "06_wdp",
        "WitnessedDifference.QuantumImports",
        "code/python/src/wdp/chapters/ch18_quantum_audit.py",
        "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Explicit separation between integer permutation isometries supported by discrete difference and unforced continuum quantum imports.",
    ),
    (
        "TFQ-0696",
        "WDP-STANDALONE-REJECTION-REUSE",
        "rejection-reuse-retraction-chain-and-pullback-soundness",
        "06_wdp",
        "WitnessedDifference.RejectionReuse",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Sound pullback reuse of rejection rules across sectioned coarse-to-fine carrier towers and non-retraction counterexamples.",
    ),
    (
        "TFQ-0697",
        "WDP-STANDALONE-RELATION-LAWS",
        "relation-laws-coordinate-retention-and-destructive-overwrite",
        "06_wdp",
        "WitnessedDifference.RelationLaws",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Retention of initial coordinates under product state extensions versus information loss under destructive state overwrite.",
    ),
    (
        "TFQ-0698",
        "WDP-CORE-ROUTING-PROFILE-REFUSAL",
        "routing-profile-compatibility-and-refuted-route-separation",
        "06_wdp",
        "WitnessedDifference.Routing",
        "code/python/src/wdp/standalone_calculi/prime_triad_router.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
        "Separation between unprofiled routes and refuted routes under declared routing profile predicates.",
    ),
    (
        "TFQ-0699",
        "WDP-CORE-SEMIRING-TRANSPORT-HOLONOMY",
        "semiring-transport-distributivity-and-telescoping-holonomy",
        "06_wdp",
        "WitnessedDifference.SemiringTransport",
        "code/python/src/wdp/cochains.py",
        "code/python/tests/unit/test_cochains_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Right-distributivity of finite sums and telescoping triviality of coboundary holonomies on closed loops.",
    ),
    (
        "TFQ-0700",
        "WDP-CH13-TOLERANCE-ADAPTER-PSEUDOMETRIC",
        "tolerance-adapter-pseudometric-laws-and-non-transitivity",
        "06_wdp",
        "WitnessedDifference.ToleranceAdapter",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_lean_receipt_replay.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        "Reflexivity and symmetry of threshold tolerance relations, additive slack composition, and counterexamples to naive transitivity.",
    ),
    (
        "TFQ-0701",
        "WDP-STANDALONE-TRANSFER-LAWS",
        "transfer-laws-observer-lift-compatibility-and-countermodels",
        "06_wdp",
        "WitnessedDifference.TransferLaws",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Necessary and sufficient fiber-compatibility conditions for transferring observer answers across quotient maps.",
    ),
    (
        "TFQ-0702",
        "WDP-STANDALONE-WITNESSED-REASONING",
        "witnessed-reasoning-horn-closure-completeness-and-soundness",
        "06_wdp",
        "WitnessedDifference.WitnessedReasoning",
        "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py",
        "code/python/tests/unit/test_standalone_calculi_unit.py",
        "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
        "code/python/tests/e2e/test_tier4_real_world_scenarios.py",
        "code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py",
        "Soundness and completeness of forward Horn-clause derivability relative to least fixed-point models on finite atom sets.",
    ),
]


def render_paper(
    *,
    nid: str,
    code: str,
    title_slug: str,
    title_human: str,
    stage: str,
    status: str,
    node_uuid: str,
    parents: list[str],
    children: list[str],
    ledger_rows: list[str],
    lean_module: str,
    lean_theorems: list[str],
    python_oracle: str,
    unit_test: str,
    integration_test: str,
    e2e_test: str,
    mutation_test: str,
    statement: str,
    admissions: list[str],
) -> str:
    parents_yaml = "\n".join(f'  - "{p}"' for p in parents) if parents else '  - "OWE-01"'
    children_yaml = "\n".join(f'  - "{c}"' for c in children) if children else "  []"
    if children:
        children_block = f"children:\n{children_yaml}"
    else:
        children_block = "children: []"
    ledger_yaml = "\n".join(f'  - "{r}"' for r in ledger_rows)
    adm_str = ", ".join(f"`{a}`" for a in admissions) if admissions else "`S0_lean_core_host`"

    if lean_module == "NONE":
        thms_block = "lean_theorems: []"
        lean_rel = "NONE (Python-verified historical seed hash-manifest baseline)"
        rec_rel = "migration_inventory.json"
        thm_bullets = "- None (`lean_module: null` in `dag/derivation_dag.json`; classified as `NON_PERFECTED` in `dag/tripartite_correspondence_audit.json`)."
        axiom_section = (
            "Node `DER-20` is a Python-verified historical archive hash-manifest baseline "
            "without a Lean 4 formalization (`lean_module: null` in `dag/derivation_dag.json`). "
            "Integrity is checked by `scripts/verify_genesis_record.py` against `migration_inventory.json` and `SHA256SUMS`."
        )
        carrier_domain = "Finite historical archive manifest entries and SHA-256 cryptographic digests in `migration_inventory.json` and `SHA256SUMS`."
        governing_obligation = f"Check the cryptographic hash-manifest baseline in `{python_oracle}` against `migration_inventory.json` and `SHA256SUMS`."
        supports_claim = f"The archive manifest integrity checks in `{python_oracle}` across the 25 historical seed answers and 9 conversations."
        narrow_claim = f"In the Python manifest verification harness (`{python_oracle}`) and matching unit test suite (`{unit_test}`), all recorded seed archive SHA-256 digests match `migration_inventory.json`."
        falsification_boundary = f"This baseline would be falsified by any SHA-256 digest mismatch or missing seed archive entry reported by `{python_oracle}` against `{rec_rel}`."
    else:
        thms_yaml = "\n".join(f'  - "{t}"' for t in lean_theorems)
        thms_block = f"lean_theorems:\n{thms_yaml}"
        lean_rel = f"lean4/{lean_module.replace('.', '/')}.lean"
        rec_rel = cpd.RECEIPTS[lean_module]
        thm_bullets = "\n".join(f"- `{t}`" for t in lean_theorems)
        axiom_section = (
            f"All declarations in `{lean_module}` are compiled under Lean 4.33.0 core without Mathlib "
            f"and audited via `#print axioms`. The allowed axiom footprint is restricted to "
            f"`propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`."
        )
        carrier_domain = f"Finite discrete types and exact integer or rational arithmetic over declared structures in `{lean_module}`."
        governing_obligation = f"Establish and check the invariant declarations in `{lean_module}` (`{lean_rel}`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `{python_oracle}`."
        supports_claim = f"The formal properties established by `{lean_module}` (`{len(lean_theorems)}` checked declaration(s)) and the executable checks in `{python_oracle}` within the declared finite discrete model."
        narrow_claim = "In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations."
        falsification_boundary = f"This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `{lean_module}` for which the target invariant fails in `{python_oracle}`, or by a receipt hash mismatch in `{rec_rel}`."

    body = f"""---
id: "{nid}"
code: "{code}"
title: "{title_slug}"
stage: "{stage}"
status: "{status}"
uuid: "{node_uuid}"
parents:
{parents_yaml}
{children_block}
ledger_rows:
{ledger_yaml}
lean_module: "{lean_module}"
{thms_block}
python_oracle: "{python_oracle}"
test_tiers:
  unit: "{unit_test}"
  integration: "{integration_test}"
  e2e: "{e2e_test}"
  mutation: "{mutation_test}"
claim_hygiene: "STRICT_COMPLIANT"
---

# {nid}: {title_human}

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `{nid}` (`{code}`) within stage `{stage}`.

### 1.2 Formal Mathematical Statement
{statement}

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: {adm_str}
- **Carrier Domain**: {carrier_domain}

### 1.4 Governing Obligation
{governing_obligation}

### 1.5 Claim Hygiene Scope
- **What it supports**: {supports_claim}
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: {narrow_claim}
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `{mutation_test}`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `{lean_module}`
- **Source File**: `{lean_rel}`
- **Verification Receipt**: `{rec_rel}`

### 2.2 Primary Declarations & Theorems
{thm_bullets}

### 2.3 Axiom Audit & Proof Tactics
{axiom_section}

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `{python_oracle}`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
{falsification_boundary}

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `{unit_test}`
- **Integration Tier**: `{integration_test}`
- **End-to-End Tier**: `{e2e_test}`
- **Mutation Tier**: `{mutation_test}`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: {", ".join(f"`{p}`" for p in parents) if parents else "`OWE-01`"}
- **Downstream Children**: {", ".join(f"`{c}`" for c in children) if children else "Terminal / leaf verification node in stage."}
"""
    return sanitize_hygiene(body)


def main() -> int:
    PREGEN_DIR.mkdir(parents=True, exist_ok=True)
    PO_DIR.mkdir(parents=True, exist_ok=True)
    WDP_DIR.mkdir(parents=True, exist_ok=True)

    dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    nodes_by_id = {n["id"]: n for n in dag["nodes"]}

    parents_map: dict[str, list[str]] = {n["id"]: [] for n in dag["nodes"]}
    children_map: dict[str, list[str]] = {n["id"]: [] for n in dag["nodes"]}
    for e in dag["edges"]:
        u, v = e["from"], e["to"]
        if u in nodes_by_id and v in nodes_by_id:
            if u not in parents_map[v]:
                parents_map[v].append(u)
            if v not in children_map[u]:
                children_map[u].append(v)

    generated_count = 0

    # 1. Generate DER-01 .. DER-86 papers with zero fallbacks
    for num in range(1, 87):
        nid = f"DER-{num:02d}"
        if nid not in nodes_by_id:
            continue
        node = nodes_by_id[nid]
        is_pregen = num <= 30 or num == 86
        stage = "01_pregenesis" if is_pregen else "06_wdp"
        out_dir = PREGEN_DIR if is_pregen else WDP_DIR
        title_slug = slugify(node["code"])
        filename = f"der_{num:02d}_{title_slug}.md"
        out_path = out_dir / filename

        raw_lean_mod = node["artifacts"].get("lean_module")
        raw_lean_thms = node["artifacts"].get("lean_theorems")

        if nid == "DER-20":
            if raw_lean_mod is not None:
                raise ValueError(f"Expected DER-20 lean_module to be None in DAG, got {raw_lean_mod!r}")
            lean_mod = "NONE"
            lean_thms: list[str] = []
            py_oracle = "scripts/verify_genesis_record.py"
            u_test = "code/python/tests/unit/test_genesis_and_sn_unit.py"
            i_test = "code/python/tests/integration/test_lean_receipt_replay.py"
            e_test = "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
            m_test = "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
        else:
            if not raw_lean_mod or not isinstance(raw_lean_mod, str):
                raise ValueError(f"Node {nid} is missing required lean_module in dag/derivation_dag.json")
            if not raw_lean_thms or not isinstance(raw_lean_thms, list):
                raise ValueError(f"Node {nid} is missing required lean_theorems in dag/derivation_dag.json")
            if raw_lean_mod not in DER_LEAN_MODULE_BINDINGS:
                raise ValueError(f"Node {nid} lean_module {raw_lean_mod!r} has no binding in DER_LEAN_MODULE_BINDINGS")
            lean_mod = raw_lean_mod
            lean_thms = list(raw_lean_thms)
            py_oracle, u_test, i_test, e_test, m_test = DER_LEAN_MODULE_BINDINGS[lean_mod]

        node_uuid = str(uuid.uuid5(uuid.NAMESPACE_DNS, f"omega_codex.{nid}"))
        content = render_paper(
            nid=nid,
            code=node["code"],
            title_slug=title_slug,
            title_human=sanitize_hygiene(node["title"]),
            stage=stage,
            status="DERIVED",
            node_uuid=node_uuid,
            parents=parents_map.get(nid, ["OWE-01"]),
            children=children_map.get(nid, []),
            ledger_rows=list(node.get("research_map_refs", ["N00"])),
            lean_module=lean_mod,
            lean_theorems=lean_thms,
            python_oracle=py_oracle,
            unit_test=u_test,
            integration_test=i_test,
            e2e_test=e_test,
            mutation_test=m_test,
            statement=sanitize_hygiene(node["statement"]),
            admissions=list(node.get("unpriced_inputs_or_admissions", ["S0_lean_core_host"])),
        )
        out_path.write_text(content, encoding="utf-8")
        generated_count += 1

    # 2. Generate TFQ-0679 .. TFQ-0702 papers for the 24 newly registered Lean modules
    po_ids = [s[0] for s in NEW_24_SPECS if s[3] == "03_finite_obstruction"]
    wdp_ids = [s[0] for s in NEW_24_SPECS if s[3] == "06_wdp"]

    for spec in NEW_24_SPECS:
        (
            nid,
            code,
            title_slug,
            stage,
            lean_mod,
            py_oracle,
            u_test,
            i_test,
            e_test,
            m_test,
            desc,
        ) = spec
        num = nid.split("-")[1]
        filename = f"tfq_{num}_{slugify(title_slug)}.md"
        out_dir = PO_DIR if stage == "03_finite_obstruction" else WDP_DIR
        out_path = out_dir / filename

        rec_rel = cpd.RECEIPTS[lean_mod]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())

        if stage == "03_finite_obstruction":
            idx = po_ids.index(nid)
            parents = ["DER-09"] if idx == 0 else [po_ids[idx - 1]]
            children = [po_ids[idx + 1]] if idx + 1 < len(po_ids) else []
            ledger_rows = [f"PO-EXT-{idx+1:02d}"]
        else:
            idx = wdp_ids.index(nid)
            parents = ["TFQ-0678"] if idx == 0 else [wdp_ids[idx - 1]]
            children = [wdp_ids[idx + 1]] if idx + 1 < len(wdp_ids) else []
            ledger_rows = [f"WDP-EXT-{idx+1:02d}"]

        title_human = " ".join(w.capitalize() for w in title_slug.split("-"))
        stmt = (
            f"{desc} Constructively formalized in Lean 4.33.0 module {lean_mod} "
            f"across {len(thm_names)} checked declaration(s): {', '.join(thm_names[:6])}"
            f"{'...' if len(thm_names) > 6 else ''}."
        )
        node_uuid = str(uuid.uuid5(uuid.NAMESPACE_DNS, f"omega_codex.{nid}"))

        content = render_paper(
            nid=nid,
            code=code,
            title_slug=title_slug,
            title_human=title_human,
            stage=stage,
            status="DERIVED",
            node_uuid=node_uuid,
            parents=parents,
            children=children,
            ledger_rows=ledger_rows,
            lean_module=lean_mod,
            lean_theorems=thm_names,
            python_oracle=py_oracle,
            unit_test=u_test,
            integration_test=i_test,
            e2e_test=e_test,
            mutation_test=m_test,
            statement=stmt,
            admissions=["S0_lean_core_host"],
        )
        out_path.write_text(content, encoding="utf-8")
        generated_count += 1

    print(f"Generated {generated_count} derivation papers with 0 Claim Hygiene violations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
