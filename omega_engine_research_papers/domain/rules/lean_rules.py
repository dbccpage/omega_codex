"""Lean 4 rules (lake config, pinned toolchain, escape hatches, axiom reports, premises, statement scope). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from typing import Tuple

from .base_rule import BasePaperRule, NativePaperRule


class LeanLakeConfigRule(NativePaperRule):
    RULE_ID = "R_LEAN_LAKE_CONFIG"


class LeanToolchainPinnedRule(NativePaperRule):
    RULE_ID = "R_LEAN_TOOLCHAIN_PINNED"


class LeanNoEscapeHatchesRule(NativePaperRule):
    RULE_ID = "R_LEAN_NO_ESCAPE_HATCHES"


class LeanAxiomReportRule(NativePaperRule):
    RULE_ID = "R_LEAN_AXIOM_REPORT"


class LeanAxiomReportPerDeclarationFidelityRule(NativePaperRule):
    RULE_ID = "R_LEAN_AXIOM_REPORT_FIDELITY"


class LeanNonvacuousCarrierPremisesRule(NativePaperRule):
    RULE_ID = "R_LEAN_NONVACUOUS_PREMISES"


class LeanFormalStatementScopeMatchRule(NativePaperRule):
    RULE_ID = "R_LEAN_STATEMENT_SCOPE_MATCH"


class LeanScaleBoundPremiseBindingRule(NativePaperRule):
    RULE_ID = "R_LEAN_SCALE_BOUND_PREMISE"


LEAN_RULES: Tuple[type[BasePaperRule], ...] = (
    LeanLakeConfigRule,
    LeanToolchainPinnedRule,
    LeanNoEscapeHatchesRule,
    LeanAxiomReportRule,
    LeanAxiomReportPerDeclarationFidelityRule,
    LeanNonvacuousCarrierPremisesRule,
    LeanFormalStatementScopeMatchRule,
    LeanScaleBoundPremiseBindingRule,
)


__all__ = [
    "LeanLakeConfigRule",
    "LeanToolchainPinnedRule",
    "LeanNoEscapeHatchesRule",
    "LeanAxiomReportRule",
    "LeanAxiomReportPerDeclarationFidelityRule",
    "LeanNonvacuousCarrierPremisesRule",
    "LeanFormalStatementScopeMatchRule",
    "LeanScaleBoundPremiseBindingRule",
    "LEAN_RULES",
]
