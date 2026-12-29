"""Prompt Hierarchy Package.

Canonical addressing, parsing, and gate evaluation for attaching OEWAS Anti-Ops
and OEEIS Admitted Antibodies to individual prompts.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .anti_op_binding import AntiOpBinding
    from .antibody_binding import AntibodyBinding
    from .default_keyword_patterns import DEFAULT_KEYWORD_PATTERNS
    from .derivation_map_collector import (
        DerivationMapCollector,
        collect_derivation_map_operads,
    )
    from .derivation_map_operad_report import DerivationMapOperadReport
    from .immune_fence_binding import ImmuneFenceBinding
    from .operad_dof_evaluator import OperadDofEvaluator, evaluate_operad_dof_locks
    from .operad_prompt_binding import OperadPromptBinding
    from .prompt_gate_evaluator import (
        PromptGateEvaluator,
        evaluate_prompt_gates,
    )
    from .prompt_gate_receipt import PromptGateReceipt
    from .prompt_hierarchy_parser import (
        PromptHierarchyParser,
        load_prompt_node_from_binding_dict,
        parse_prompt_uri,
    )
    from .prompt_tree_node import PromptTreeNode
    from .prompt_uri import PROMPT_URI_PATTERN, PromptUri

__all__ = [
    "AntiOpBinding",
    "AntibodyBinding",
    "DEFAULT_KEYWORD_PATTERNS",
    "DerivationMapCollector",
    "DerivationMapOperadReport",
    "ImmuneFenceBinding",
    "OperadDofEvaluator",
    "OperadPromptBinding",
    "PROMPT_URI_PATTERN",
    "PromptGateEvaluator",
    "PromptGateReceipt",
    "PromptHierarchyParser",
    "PromptTreeNode",
    "PromptUri",
    "collect_derivation_map_operads",
    "evaluate_operad_dof_locks",
    "evaluate_prompt_gates",
    "load_prompt_node_from_binding_dict",
    "parse_prompt_uri",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "AntiOpBinding": (".anti_op_binding", "AntiOpBinding"),
    "AntibodyBinding": (".antibody_binding", "AntibodyBinding"),
    "DEFAULT_KEYWORD_PATTERNS": (".default_keyword_patterns", "DEFAULT_KEYWORD_PATTERNS"),
    "DerivationMapCollector": (".derivation_map_collector", "DerivationMapCollector"),
    "DerivationMapOperadReport": (".derivation_map_operad_report", "DerivationMapOperadReport"),
    "ImmuneFenceBinding": (".immune_fence_binding", "ImmuneFenceBinding"),
    "OperadDofEvaluator": (".operad_dof_evaluator", "OperadDofEvaluator"),
    "OperadPromptBinding": (".operad_prompt_binding", "OperadPromptBinding"),
    "PROMPT_URI_PATTERN": (".prompt_uri", "PROMPT_URI_PATTERN"),
    "PromptGateEvaluator": (".prompt_gate_evaluator", "PromptGateEvaluator"),
    "PromptGateReceipt": (".prompt_gate_receipt", "PromptGateReceipt"),
    "PromptHierarchyParser": (".prompt_hierarchy_parser", "PromptHierarchyParser"),
    "PromptTreeNode": (".prompt_tree_node", "PromptTreeNode"),
    "PromptUri": (".prompt_uri", "PromptUri"),
    "collect_derivation_map_operads": (".derivation_map_collector", "collect_derivation_map_operads"),
    "evaluate_operad_dof_locks": (".operad_dof_evaluator", "evaluate_operad_dof_locks"),
    "evaluate_prompt_gates": (".prompt_gate_evaluator", "evaluate_prompt_gates"),
    "load_prompt_node_from_binding_dict": (".prompt_hierarchy_parser", "load_prompt_node_from_binding_dict"),
    "parse_prompt_uri": (".prompt_hierarchy_parser", "parse_prompt_uri"),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
