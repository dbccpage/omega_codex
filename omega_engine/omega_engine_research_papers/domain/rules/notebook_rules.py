"""Companion notebook rules (naming, user paths, execution cleanliness). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from .base_rule import NativePaperRule


class NotebookCanonicalNamingRule(NativePaperRule):
    RULE_ID = "R_NOTEBOOK_NAMING"


class NotebookNoUserPathsRule(NativePaperRule):
    RULE_ID = "R_NOTEBOOK_NO_USER_PATHS"


class NotebookExecutionCleanlinessRule(NativePaperRule):
    RULE_ID = "R_NOTEBOOK_EXECUTION_CLEANLINESS"


__all__ = [
    "NotebookCanonicalNamingRule",
    "NotebookNoUserPathsRule",
    "NotebookExecutionCleanlinessRule",
]
