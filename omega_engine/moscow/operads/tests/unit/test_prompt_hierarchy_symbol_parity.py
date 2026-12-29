"""Symbol parity and file structure verification for omega_engine.moscow.operads.domain.prompt_hierarchy.

Verifies:
1. Every domain class is defined in its own dedicated single-class module.
2. Legacy module facades (models, evaluator, parser) re-export identical symbols.
3. Package __init__ re-exports identical symbols via lazy/standard imports.

AuthorityEffect: None.
"""

from __future__ import annotations

import omega_engine.moscow.operads.domain.prompt_hierarchy as pkg
from omega_engine.moscow.operads.domain.prompt_hierarchy import (
    anti_op_binding,
    antibody_binding,
    default_keyword_patterns,
    derivation_map_collector,
    derivation_map_operad_report,
    evaluator,
    immune_fence_binding,
    models,
    operad_dof_evaluator,
    operad_prompt_binding,
    parser,
    prompt_gate_evaluator,
    prompt_gate_receipt,
    prompt_hierarchy_parser,
    prompt_tree_node,
    prompt_uri,
)


def test_prompt_hierarchy_classes_have_dedicated_files() -> None:
    """Each domain class must be declared in its dedicated file, not a multi-class bundle."""
    class_to_module = {
        prompt_uri.PromptUri: "omega_engine.moscow.operads.domain.prompt_hierarchy.prompt_uri",
        anti_op_binding.AntiOpBinding: "omega_engine.moscow.operads.domain.prompt_hierarchy.anti_op_binding",
        antibody_binding.AntibodyBinding: "omega_engine.moscow.operads.domain.prompt_hierarchy.antibody_binding",
        immune_fence_binding.ImmuneFenceBinding: "omega_engine.moscow.operads.domain.prompt_hierarchy.immune_fence_binding",
        operad_prompt_binding.OperadPromptBinding: "omega_engine.moscow.operads.domain.prompt_hierarchy.operad_prompt_binding",
        prompt_tree_node.PromptTreeNode: "omega_engine.moscow.operads.domain.prompt_hierarchy.prompt_tree_node",
        prompt_gate_receipt.PromptGateReceipt: "omega_engine.moscow.operads.domain.prompt_hierarchy.prompt_gate_receipt",
        derivation_map_operad_report.DerivationMapOperadReport: "omega_engine.moscow.operads.domain.prompt_hierarchy.derivation_map_operad_report",
        operad_dof_evaluator.OperadDofEvaluator: "omega_engine.moscow.operads.domain.prompt_hierarchy.operad_dof_evaluator",
        prompt_gate_evaluator.PromptGateEvaluator: "omega_engine.moscow.operads.domain.prompt_hierarchy.prompt_gate_evaluator",
        derivation_map_collector.DerivationMapCollector: "omega_engine.moscow.operads.domain.prompt_hierarchy.derivation_map_collector",
        prompt_hierarchy_parser.PromptHierarchyParser: "omega_engine.moscow.operads.domain.prompt_hierarchy.prompt_hierarchy_parser",
    }

    for cls, expected_mod in class_to_module.items():
        assert cls.__module__ == expected_mod, f"Class {cls.__name__} defined in {cls.__module__}, expected {expected_mod}"


def test_models_legacy_symbol_parity() -> None:
    """models.py must re-export exact class identities."""
    assert models.PromptUri is prompt_uri.PromptUri
    assert models.PROMPT_URI_PATTERN is prompt_uri.PROMPT_URI_PATTERN
    assert models.AntiOpBinding is anti_op_binding.AntiOpBinding
    assert models.AntibodyBinding is antibody_binding.AntibodyBinding
    assert models.ImmuneFenceBinding is immune_fence_binding.ImmuneFenceBinding
    assert models.OperadPromptBinding is operad_prompt_binding.OperadPromptBinding
    assert models.PromptTreeNode is prompt_tree_node.PromptTreeNode
    assert models.PromptGateReceipt is prompt_gate_receipt.PromptGateReceipt
    assert models.DerivationMapOperadReport is derivation_map_operad_report.DerivationMapOperadReport


def test_evaluator_legacy_symbol_parity() -> None:
    """evaluator.py must re-export exact class and function identities."""
    assert evaluator.DEFAULT_KEYWORD_PATTERNS is default_keyword_patterns.DEFAULT_KEYWORD_PATTERNS
    assert evaluator.OperadDofEvaluator is operad_dof_evaluator.OperadDofEvaluator
    assert evaluator.evaluate_operad_dof_locks is operad_dof_evaluator.evaluate_operad_dof_locks
    assert evaluator._evaluate_operad_dof_locks is operad_dof_evaluator.evaluate_operad_dof_locks
    assert evaluator.PromptGateEvaluator is prompt_gate_evaluator.PromptGateEvaluator
    assert evaluator.evaluate_prompt_gates is prompt_gate_evaluator.evaluate_prompt_gates
    assert evaluator.DerivationMapCollector is derivation_map_collector.DerivationMapCollector
    assert evaluator.collect_derivation_map_operads is derivation_map_collector.collect_derivation_map_operads


def test_parser_legacy_symbol_parity() -> None:
    """parser.py must re-export exact class and function identities."""
    assert parser.PromptHierarchyParser is prompt_hierarchy_parser.PromptHierarchyParser
    assert parser.parse_prompt_uri is prompt_hierarchy_parser.parse_prompt_uri
    assert parser.load_prompt_node_from_binding_dict is prompt_hierarchy_parser.load_prompt_node_from_binding_dict


def test_package_init_symbol_parity() -> None:
    """Package __init__ must expose exact identities."""
    assert pkg.PromptUri is prompt_uri.PromptUri
    assert pkg.PROMPT_URI_PATTERN is prompt_uri.PROMPT_URI_PATTERN
    assert pkg.AntiOpBinding is anti_op_binding.AntiOpBinding
    assert pkg.AntibodyBinding is antibody_binding.AntibodyBinding
    assert pkg.ImmuneFenceBinding is immune_fence_binding.ImmuneFenceBinding
    assert pkg.OperadPromptBinding is operad_prompt_binding.OperadPromptBinding
    assert pkg.PromptTreeNode is prompt_tree_node.PromptTreeNode
    assert pkg.PromptGateReceipt is prompt_gate_receipt.PromptGateReceipt
    assert pkg.DerivationMapOperadReport is derivation_map_operad_report.DerivationMapOperadReport
    assert pkg.DEFAULT_KEYWORD_PATTERNS is default_keyword_patterns.DEFAULT_KEYWORD_PATTERNS
    assert pkg.OperadDofEvaluator is operad_dof_evaluator.OperadDofEvaluator
    assert pkg.evaluate_operad_dof_locks is operad_dof_evaluator.evaluate_operad_dof_locks
    assert pkg.PromptGateEvaluator is prompt_gate_evaluator.PromptGateEvaluator
    assert pkg.evaluate_prompt_gates is prompt_gate_evaluator.evaluate_prompt_gates
    assert pkg.DerivationMapCollector is derivation_map_collector.DerivationMapCollector
    assert pkg.collect_derivation_map_operads is derivation_map_collector.collect_derivation_map_operads
    assert pkg.PromptHierarchyParser is prompt_hierarchy_parser.PromptHierarchyParser
    assert pkg.parse_prompt_uri is prompt_hierarchy_parser.parse_prompt_uri
    assert pkg.load_prompt_node_from_binding_dict is prompt_hierarchy_parser.load_prompt_node_from_binding_dict
