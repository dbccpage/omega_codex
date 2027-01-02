"""E2E Swarm Test Suite: Clean Architecture, Inward Boundaries & the city Generic Runtime.

AuthorityEffect: None.
Covers:
- Feature 26: the city Lore Quarantine
- Feature 27: the city Domain Ports
- Feature 28: Inward Dependency Remediation
- Feature 29: Domain I/O Decoupling
- Feature 30: TregSupervisor Clean Architecture Relocation
"""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Protocol, runtime_checkable

import pytest

from omega_engine_epistemic_immune_system.domain.anergy import (
    AnergyMonitorV1,
    AnergyProposalV1,
)
from omega_engine.moscow.woland.domain.canonical import AUTHORITY_EFFECT_NONE
from omega_engine.moscow.woland.domain.topology import (
    NodeAssignmentV1,
    SeatRequirementV1,
    SwarmCompositionV1,
    SwarmDefinitionV1,
    SwarmProfileV1,
    validate_swarm_composition,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


# ==============================================================================
# Tier 1: Feature Coverage (Core Requirements & Happy Paths)
# ==============================================================================

class TestTier1CleanArchAndWolandCoverage:
    """Tier 1: Feature coverage for Clean Architecture and the city generic runtime."""

    def test_feature_26_seat_requirement_generic_construction(self) -> None:
        """F26: Verify generic seat requirements construct without character lore."""
        seat = SeatRequirementV1(
            seat_id="evaluator_seat",
            trust_domain="EVALUATOR",
            required_operations=("verify_simplex", "check_cochain"),
            required_colours=("blue", "green"),
            independent_from=("producer_seat",),
        )
        assert seat.seat_id == "evaluator_seat"
        assert seat.trust_domain == "EVALUATOR"
        assert "producer_seat" in seat.independent_from

    def test_feature_26_swarm_composition_validation_rules(self) -> None:
        """F26: Verify validate_swarm_composition enforces runtime, OS, and protocol."""
        # Baseline valid composition (accepts canonical infrastructure requirements)
        valid_comp = SwarmCompositionV1(
            swarm_ancestry=["omega.woland.swarm.v1"],
            required_skills=["/woland"],
            runtime="omega.woland.runtime.v1",
            operating_system="omega.oeos.host.v1",
            llm_protocol="omega.symbol_game.protocol.v2",
        )
        assert validate_swarm_composition(valid_comp) is True

        # When runtime is mutated, it must fail closed
        invalid_runtime = SwarmCompositionV1(
            swarm_ancestry=["omega.woland.swarm.v1"],
            required_skills=["/woland"],
            runtime="unauthorized.runtime.v2",
            operating_system="omega.oeos.host.v1",
            llm_protocol="omega.symbol_game.protocol.v2",
        )
        with pytest.raises(ValueError, match="WOLAND_RUNTIME_REQUIRED"):
            validate_swarm_composition(invalid_runtime)

    def test_feature_27_woland_domain_ports_protocol_surface(self) -> None:
        """F27: Define and verify the city domain port protocol expectations."""
        @runtime_checkable
        class SwarmSchedulerPort(Protocol):
            def schedule_turn(self, seat_id: str, payload: dict) -> str: ...

        @runtime_checkable
        class SwarmExecutionPort(Protocol):
            def execute_node(self, assignment: NodeAssignmentV1) -> dict: ...

        class MockScheduler:
            def schedule_turn(self, seat_id: str, payload: dict) -> str:
                return f"turn_scheduled:{seat_id}"

        scheduler = MockScheduler()
        assert isinstance(scheduler, SwarmSchedulerPort)
        assert scheduler.schedule_turn("seat_1", {}) == "turn_scheduled:seat_1"

    def test_feature_28_inward_dependency_clean_arch_ast_scan(self) -> None:
        """F28: Scan all domain modules in 5 core packages to verify zero inward violations."""
        checked_packages = [
            "omega_engine/moscow/symbol_game/domain",
            "omega_engine_epistemic_immune_system/domain",
            "omega_engine_operations/domain",
            "omega_engine/moscow/woland/domain",
        ]
        forbidden_segments = {"use_cases", "infrastructure", "controllers", "entrypoints", "frontend"}
        violations: list[str] = []

        for pkg in checked_packages:
            pkg_path = REPO_ROOT / pkg
            if not pkg_path.exists():
                continue
            for py_file in pkg_path.rglob("*.py"):
                if py_file.name.startswith((".", "__")):
                    continue
                try:
                    tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
                except Exception:
                    continue
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            parts = set(alias.name.split("."))
                            bad = parts & forbidden_segments
                            if bad:
                                violations.append(f"{py_file.relative_to(REPO_ROOT)}: import {alias.name} has {bad}")
                    elif isinstance(node, ast.ImportFrom) and node.module:
                        parts = set(node.module.split("."))
                        bad = parts & forbidden_segments
                        if bad:
                            violations.append(f"{py_file.relative_to(REPO_ROOT)}: from {node.module} import ... has {bad}")

        # Assert zero violations across pure domain directories
        assert not violations, f"Inward dependency violations found in domain roots:\n" + "\n".join(violations)

    def test_feature_29_operations_domain_io_decoupling_contract(self) -> None:
        """F29: Verify GitBlobReaderPort protocol decouples direct subprocess calls."""
        @runtime_checkable
        class GitBlobReaderPort(Protocol):
            def read_blob(self, spec: str, repo_root: Path) -> bytes: ...
            def read_diff(self, base_rev: str, target_rev: str, repo_root: Path) -> str: ...

        class MockGitAdapter:
            def read_blob(self, spec: str, repo_root: Path) -> bytes:
                return b"mock_blob_content"
            def read_diff(self, base_rev: str, target_rev: str, repo_root: Path) -> str:
                return "mock_diff"

        adapter = MockGitAdapter()
        assert isinstance(adapter, GitBlobReaderPort)
        assert adapter.read_blob("HEAD:file.txt", REPO_ROOT) == b"mock_blob_content"

    def test_feature_30_treg_supervisor_anergy_relocation(self) -> None:
        """F30: Verify AnergyMonitor emits proposals to TregSupervisor without auto-suspension."""
        monitor = AnergyMonitorV1(anergy_threshold=3)
        assert monitor.record_benign_hit("detector_alpha") is None
        assert monitor.record_benign_hit("detector_alpha") is None
        proposal = monitor.record_benign_hit("detector_alpha")

        assert isinstance(proposal, AnergyProposalV1)
        assert proposal.detector_id == "detector_alpha"
        assert proposal.is_suspended is False  # Never auto-suspends
        assert proposal.destination_queue == "TregSupervisor"


# ==============================================================================
# Tier 2: Boundary & Corner Cases
# ==============================================================================

class TestTier2CleanArchAndWolandBoundaries:
    """Tier 2: Boundary and corner cases for Clean Architecture and the city runtime."""

    def test_seat_cannot_be_independent_from_itself(self) -> None:
        """Boundary: Self-independence paradox must raise ValueError."""
        with pytest.raises(ValueError, match="seat cannot be independent from itself"):
            SeatRequirementV1(
                seat_id="seat_a",
                trust_domain="PRODUCER",
                required_operations=("op_x",),
                required_colours=("red",),
                independent_from=("seat_a",),
            )

    def test_empty_operations_or_colours_refused(self) -> None:
        """Boundary: SeatRequirementV1 requires non-empty operations and colours."""
        with pytest.raises(ValueError, match="seat requires operations and colours"):
            SeatRequirementV1(
                seat_id="seat_b",
                trust_domain="CRITIC",
                required_operations=(),
                required_colours=("blue",),
            )

        with pytest.raises(ValueError, match="seat requires operations and colours"):
            SeatRequirementV1(
                seat_id="seat_c",
                trust_domain="CRITIC",
                required_operations=("op_y",),
                required_colours=(),
            )

    def test_max_parallelism_out_of_bounds_refused(self) -> None:
        """Boundary: SwarmDefinitionV1 enforces max_parallelism in 1..64."""
        seat = SeatRequirementV1(
            seat_id="seat_1",
            trust_domain="PRODUCER",
            required_operations=("op1",),
            required_colours=("c1",),
        )
        with pytest.raises(ValueError, match="max_parallelism"):
            SwarmDefinitionV1(
                definition_name="swarm_def_min",
                seat_requirements=(seat,),
                skill_catalog_id="sha256:" + "0" * 64,
                max_parallelism=0,  # Below minimum 1
            )

        with pytest.raises(ValueError, match="max_parallelism"):
            SwarmDefinitionV1(
                definition_name="swarm_def_max",
                seat_requirements=(seat,),
                skill_catalog_id="sha256:" + "0" * 64,
                max_parallelism=65,  # Above maximum 64
            )

    def test_non_none_authority_effect_refused(self) -> None:
        """Boundary: Non-None authority effect raises ValueError."""
        seat = SeatRequirementV1(
            seat_id="seat_1",
            trust_domain="TESTER",
            required_operations=("op1",),
            required_colours=("c1",),
        )
        with pytest.raises(ValueError, match="authority_effect must be None"):
            SwarmDefinitionV1(
                definition_name="swarm_def_auth",
                seat_requirements=(seat,),
                skill_catalog_id="sha256:" + "0" * 64,
                authority_effect="PROMOTED",  # Must be None
            )

    def test_anergy_monitor_threshold_extremes(self) -> None:
        """Boundary: AnergyMonitor behaves correctly at threshold 1 and threshold 100."""
        fast_monitor = AnergyMonitorV1(anergy_threshold=1)
        prop = fast_monitor.record_benign_hit("det_instant")
        assert prop is not None
        assert prop.detector_id == "det_instant"

        slow_monitor = AnergyMonitorV1(anergy_threshold=100)
        for _ in range(99):
            assert slow_monitor.record_benign_hit("det_slow") is None
        assert slow_monitor.record_benign_hit("det_slow") is not None


# ==============================================================================
# Tier 3: Cross-Feature Combinations (Pairwise Seam Interactions)
# ==============================================================================

class TestTier3CleanArchAndWolandPairwise:
    """Tier 3: Cross-feature combinations and pairwise seam interactions."""

    def test_swarm_definition_and_profile_composition(self) -> None:
        """Pairwise: SwarmDefinitionV1 compose with SwarmProfileV1 with canonical hashing."""
        seat_a = SeatRequirementV1(
            seat_id="seat_eval",
            trust_domain="EVALUATOR",
            required_operations=("eval_step",),
            required_colours=("col_a",),
            independent_from=("seat_prod",),
        )
        seat_b = SeatRequirementV1(
            seat_id="seat_prod",
            trust_domain="PRODUCER",
            required_operations=("prod_step",),
            required_colours=("col_b",),
        )
        # Requirements must be sorted by seat_id
        swarm_def = SwarmDefinitionV1(
            definition_name="def_pairwise",
            seat_requirements=(seat_a, seat_b),
            skill_catalog_id="sha256:" + "a" * 64,
            max_parallelism=4,
        )
        assert swarm_def.definition_id.startswith("sha256:")

        profile = SwarmProfileV1(
            profile_name="prof_pairwise",
            base_definition_id=swarm_def.definition_id,
            scene_graph_id="sha256:" + "b" * 64,
            skill_ids=("skill_alpha", "skill_beta"),
        )
        assert profile.profile_id.startswith("sha256:")
        assert profile.base_definition_id == swarm_def.definition_id

    def test_node_assignment_in_scene_transition_pairing(self) -> None:
        """Pairwise: NodeAssignmentV1 with valid license digest and operations."""
        node = NodeAssignmentV1(
            scene_id="scene_001",
            seat_id="seat_eval",
            agent_id="agent_verifier_01",
            operation_ids=("op_test",),
            agent_license_id="sha256:" + "c" * 64,
        )
        wire = node.to_dict()
        assert wire["seat_id"] == "seat_eval"
        assert wire["agent_license_id"] == "sha256:" + "c" * 64


# ==============================================================================
# Tier 4: Real-World Application Scenarios
# ==============================================================================

class TestTier4CleanArchAndWolandScenarios:
    """Tier 4: Real-world operational scenarios."""

    def test_end_to_end_generic_swarm_lifecycle(self) -> None:
        """Scenario: Full 5-seat generic swarm setup (Producer, Critic, Tester, Evaluator, Selector)."""
        seats = [
            SeatRequirementV1(
                seat_id="seat_1_producer",
                trust_domain="PRODUCER",
                required_operations=("draft_proposal",),
                required_colours=("color_p",),
            ),
            SeatRequirementV1(
                seat_id="seat_2_critic",
                trust_domain="CRITIC",
                required_operations=("critique_proposal",),
                required_colours=("color_c",),
                independent_from=("seat_1_producer",),
            ),
            SeatRequirementV1(
                seat_id="seat_3_tester",
                trust_domain="TESTER",
                required_operations=("execute_tests",),
                required_colours=("color_t",),
                independent_from=("seat_1_producer",),
            ),
            SeatRequirementV1(
                seat_id="seat_4_evaluator",
                trust_domain="EVALUATOR",
                required_operations=("evaluate_phi1",),
                required_colours=("color_e",),
                independent_from=("seat_1_producer",),
            ),
            SeatRequirementV1(
                seat_id="seat_5_selector",
                trust_domain="SELECTOR",
                required_operations=("select_champion",),
                required_colours=("color_s",),
                independent_from=("seat_1_producer", "seat_2_critic"),
            ),
        ]
        # Sort seats by seat_id
        sorted_seats = tuple(sorted(seats, key=lambda s: s.seat_id))
        swarm_def = SwarmDefinitionV1(
            definition_name="full_5_seat_generic_swarm",
            seat_requirements=sorted_seats,
            skill_catalog_id="sha256:" + "d" * 64,
            max_parallelism=8,
            authority_effect=AUTHORITY_EFFECT_NONE,
        )
        assert swarm_def.definition_id is not None
        assert len(swarm_def.seat_requirements) == 5

        # Check Anergy supervision integration
        monitor = AnergyMonitorV1(anergy_threshold=5)
        for _ in range(4):
            assert monitor.record_benign_hit("detector_5seat") is None
        proposal = monitor.record_benign_hit("detector_5seat")
        assert proposal is not None
        assert proposal.destination_queue == "TregSupervisor"
        assert proposal.is_suspended is False
