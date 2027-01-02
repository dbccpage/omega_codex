"""
test_symbol_game_bridge.py
==========================

Deterministic Unit and Integration Tests for the Symbol Game Control Spine Bridge
and Woland Retinue Dialogue / UNS Emitter.

Verifies:
1. Compilation of problem statements into PacketEnvelopeV2 (Packet 0).
2. Multi-character debate generation across rounds (Begemot, Jeremy, Koroviev, Polina, Luda, Yaroslava, Yeshua, Woland).
3. Strict verified descent logic and child packet emission.
4. Continuous Unified Narrative Script (UNS) Markdown generation in _intelligence/_woland/.
5. Execution of specimen mt_000 reduction and CLI flags (--symbol-game, --mt000).
"""

from pathlib import Path

import pytest

from omega_engine.moscow.symbol_game.domain.bridge.symbol_game_engine import (
    ObstructionScore,
    SymbolGamePacketCompiler,
)
from omega_engine.moscow.woland.entrypoints.woland_retinue_cli import main as woland_cli_main
from omega_engine_operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (
    SymbolGameRunnerUseCase,
)
from omega_engine.moscow.symbol_game.controllers.symbol_game_controller import (
    SymbolGameController,
)
from omega_engine.moscow.symbol_game.domain import PacketEnvelopeV2
from omega_engine.moscow.symbol_game.functional_boundary import RustFunctionalRequired


def test_packet_compiler_creates_valid_envelope():
    """Verify compilation of text problem into PacketEnvelopeV2."""
    packet_0 = SymbolGamePacketCompiler.compile_text_problem(
        task_id="test_claim_task_001",
        text_content="All 1-cochains must decompose into exact coboundaries and harmonic obstructions.",
        step_budget=6,
    )

    assert isinstance(packet_0, PacketEnvelopeV2)
    assert packet_0.task_id == "test_claim_task_001"
    assert packet_0.carrier_id == "text_claim_carrier_v1"
    assert packet_0.step_budget == 6
    assert packet_0.authority_effect == "None"
    assert len(packet_0.initial_state_hash) == 64
    assert len(packet_0.packet_id) == 64


def test_obstruction_score_strict_descent():
    """Verify strict verified descent ordering."""
    s0 = ObstructionScore(gamma_2=1, phi_1=3, active_count=3)
    s1 = ObstructionScore(gamma_2=0, phi_1=1, active_count=1)
    s2 = ObstructionScore(gamma_2=0, phi_1=0, active_count=0)

    assert s1.strictly_improves(s0)
    assert s2.strictly_improves(s1)
    assert not s0.strictly_improves(s1)
    assert s2.is_exact
    assert not s1.is_exact


def test_symbol_game_runner_multi_round_execution(tmp_path):
    """Verify symbol game runner refuses in Python with RustFunctionalRequired."""
    runner = SymbolGameRunnerUseCase(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired) as excinfo:
        runner.run_problem(
            problem_input={"theorem": "Stokes Coboundary Exactness", "domain": "finite cell complex"},
            task_id="test_stokes_task",
            max_steps=4,
        )
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"


def test_controller_mt000_reduction(tmp_path):
    """Verify execution of specimen mt_000 claim reduction refuses with RustFunctionalRequired."""
    controller = SymbolGameController(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired) as excinfo:
        controller.run_specimen_mt000()
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"


def test_cli_symbol_game_flags():
    """Verify CLI --symbol-game, --mt000, --refactor, and --ast-refactor refuse with RustFunctionalRequired."""
    with pytest.raises(RustFunctionalRequired):
        woland_cli_main(["--mt000", "--quiet"])

    with pytest.raises(RustFunctionalRequired):
        woland_cli_main(["--symbol-game", "--input", "Test claim statement", "--quiet"])

    with pytest.raises(RustFunctionalRequired):
        woland_cli_main(["--refactor", "--quiet"])

    with pytest.raises(RustFunctionalRequired):
        woland_cli_main(["--ast-refactor", "--quiet"])


def test_continuous_multi_agent_replay_code_refactoring_packet(tmp_path):
    """Validate continuous multi-agent replay refuses in Python with RustFunctionalRequired."""
    controller = SymbolGameController(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired) as excinfo:
        controller.run_refactoring_packet(max_steps=6)
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"


def test_live_ast_refactoring_with_functional_kernel(tmp_path):
    """Validate live AST-cochain extraction refuses in Python with RustFunctionalRequired."""
    controller = SymbolGameController(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired) as excinfo:
        controller.run_live_ast_refactoring_specimen()
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"


def test_audit_pr_diff_clean_and_defect(tmp_path):
    """Verify PR diff cochain audit refuses in Python with RustFunctionalRequired."""
    controller = SymbolGameController(target_dir=tmp_path)

    # 1. Clean PR diff with proper Clean Architecture layers
    clean_diff = """--- a/domain/entities.py
+++ b/domain/entities.py
@@ -1,3 +1,5 @@
 class User:
     def __init__(self, uid: str):
         self.uid = uid
+    def get_id(self) -> str:
+        return self.uid
"""
    with pytest.raises(RustFunctionalRequired) as excinfo:
        controller.audit_pr_diff(clean_diff, pr_id="pr_101_clean")
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"

    # 2. Defect PR diff with circular dependency violation
    defect_diff = """--- a/domain/entities.py
+++ b/domain/entities.py
@@ -1,3 +1,6 @@
+from infrastructure.db import DBClient
 class User:
     def __init__(self, uid: str):
+        self.db = DBClient()
         self.uid = uid
"""
    with pytest.raises(RustFunctionalRequired) as excinfo:
        controller.audit_pr_diff(defect_diff, pr_id="pr_102_defect")
    assert excinfo.value.code == "RUST_FUNCTIONAL_REQUIRED"
