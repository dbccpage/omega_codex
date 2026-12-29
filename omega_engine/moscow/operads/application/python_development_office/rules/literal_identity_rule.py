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


class LiteralIdentityRule(AstRule):
    rule_id = 2
    rule_code = "IS_WITH_LITERAL"
    default_message = "Identity comparison ('is') used with literal value"
    default_remediation = "Use equality operator '==' or '!=' instead of 'is'"

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        from .explicit_boolean_comparison_rule import ExplicitBooleanComparisonRule

        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Is, ast.IsNot)):
                for side in (node.left, right):
                    if isinstance(side, ast.Constant):
                        if isinstance(side.value, bool):
                            if not context.is_test_file:
                                context.make_finding(
                                    node,
                                    ExplicitBooleanComparisonRule(),
                                    f"Identity comparison with boolean constant {side.value}",
                                    "Use truthiness check `if flag:` directly",
                                )
                        elif isinstance(side.value, (int, str, bytes, float)):
                            context.make_finding(
                                node,
                                self,
                                f"Identity comparison ('is') used with literal value {side.value!r}",
                            )
