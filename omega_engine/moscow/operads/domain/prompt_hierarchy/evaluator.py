"""Prompt Hierarchy Gate Evaluator.

Evaluates prompt payloads against OEWAS procedural Anti-Ops and OEEIS empirical Antibodies
(gated by the Two-Signal Danger Gate).

AuthorityEffect: None.
"""

from __future__ import annotations

from .default_keyword_patterns import DEFAULT_KEYWORD_PATTERNS
from .derivation_map_collector import (
    DerivationMapCollector,
    collect_derivation_map_operads,
)
from .operad_dof_evaluator import (
    OperadDofEvaluator,
    evaluate_operad_dof_locks,
)
from .prompt_gate_evaluator import (
    PromptGateEvaluator,
    evaluate_prompt_gates,
)

# Backward-compatibility alias
_evaluate_operad_dof_locks = evaluate_operad_dof_locks

__all__ = [
    "DEFAULT_KEYWORD_PATTERNS",
    "DerivationMapCollector",
    "OperadDofEvaluator",
    "PromptGateEvaluator",
    "_evaluate_operad_dof_locks",
    "collect_derivation_map_operads",
    "evaluate_operad_dof_locks",
    "evaluate_prompt_gates",
]
