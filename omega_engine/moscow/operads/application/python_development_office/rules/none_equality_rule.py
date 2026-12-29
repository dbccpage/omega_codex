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


class NoneEqualityRule(AstRule):
    rule_id = 7
    rule_code = "EQUALITY_WITH_NONE"
    default_message = "Comparison '== None' used instead of identity check"
    default_remediation = "Use `is None` or `is not None` for None comparisons"

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Eq, ast.NotEq)):
                for side in (node.left, right):
                    if isinstance(side, ast.Constant) and side.value is None:
                        op_str = "==" if isinstance(op, ast.Eq) else "!="
                        rec_str = "is None" if isinstance(op, ast.Eq) else "is not None"
                        context.make_finding(
                            node,
                            self,
                            f"Comparison '{op_str} None' used instead of identity check",
                            f"Use `{rec_str}` for None comparisons",
                        )
