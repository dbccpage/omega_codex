"""Symbol Game operations runner with an explicit native PR-audit boundary.

The former runner built PHI/GAMMA2 descent trajectories from Python counters
and accepted unverified metric inputs as exactness evidence. The PR audit now
requires an explicit native functional port and records its bounded source
carrier. The live-refactoring and problem entry points still refuse before
trace or packet emission because their valuation routes are not wired.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Dict, Optional, Sequence

from omega_engine.moscow.symbol_game.domain import PacketEnvelopeV2
from omega_engine.moscow.symbol_game.domain.models import ObstructionScore
from omega_engine.moscow.symbol_game.functional_boundary import require_rust_functional


class SymbolGameRunnerUseCase:
    """Keep the public entry points without manufacturing named metrics."""

    def __init__(
        self,
        target_dir: Optional[Path] = None,
        layer_rules: Optional[Dict[str, int]] = None,
        functional_port=None,
    ) -> None:
        self.target_dir = target_dir
        self.layer_rules = layer_rules
        self.functional_port = functional_port

    def run_live_ast_refactoring(
        self,
        source_tree_progression: Sequence[Dict[str, str]],
        *,
        task_id: Optional[str] = None,
        problem_title: str = "Live Python AST Code Refactoring",
    ) -> Dict[str, Any]:
        require_rust_functional("SymbolGameRunnerUseCase.run_live_ast_refactoring")

    def run_pr_diff_audit(
        self,
        diff_text: str,
        *,
        pr_id: Optional[str] = None,
        pr_title: str = "PR Diff Cochain Audit",
        source_files: Optional[Dict[str, str]] = None,
    ) -> Dict[str, Any]:
        if self.functional_port is None:
            require_rust_functional("SymbolGameRunnerUseCase.run_pr_diff_audit")
        from .pr_cochain_audit import audit_sources

        return audit_sources(source_files or {}, diff_text, self.functional_port, self.target_dir, self.layer_rules)

    def run_problem(
        self,
        problem_input: str | Dict[str, Any] | PacketEnvelopeV2,
        *,
        task_id: Optional[str] = None,
        max_steps: int = 4,
        obstruction_trajectory: Optional[Sequence[ObstructionScore]] = None,
    ) -> Dict[str, Any]:
        require_rust_functional("SymbolGameRunnerUseCase.run_problem")
