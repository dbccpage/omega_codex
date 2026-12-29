from __future__ import annotations

import ast
from omega_engine.moscow.operads.application.python_development_office.ast_utils import (
    get_decorator_names,
    has_len_call_in_args,
)
from omega_engine.moscow.operads.application.python_development_office.rules.base import (
    AstRule,
    RuleContext,
)
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES, MUTATING_METHODS


class ExplicitBooleanComparisonRule(AstRule):
    rule_id = 38
    rule_code = "EXPLICIT_BOOLEAN_COMPARISON"
    default_message = "Comparison with boolean constant is redundant"
    default_remediation = "Use `if x:` or `if not x:` directly"

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        if context.is_test_file:
            return
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Eq, ast.NotEq)):
                for side in (node.left, right):
                    if isinstance(side, ast.Constant) and isinstance(side.value, bool):
                        context.make_finding(
                            node,
                            self,
                            f"Comparison '== {side.value}' is redundant",
                            "Use `if x:` or `if not x:` directly",
                        )
