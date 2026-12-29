from __future__ import annotations

import ast
from python_development_office.use_cases.ast_utils import get_decorator_names, has_len_call_in_args
from python_development_office.use_cases.rules.base import AstRule, RuleContext
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES, MUTATING_METHODS


class TypeCheckRule(AstRule):
    rule_id = 9
    rule_code = "TYPE_EQUALITY_CHECK"
    default_message = "Exact `type(x) == T` used instead of `isinstance()`"
    default_remediation = "Use `isinstance(x, T)` to support polymorphism and subclasses"

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        if isinstance(node.left, ast.Call) and isinstance(node.left.func, ast.Name):
            if node.left.func.id == "type":
                for op in node.ops:
                    if isinstance(op, (ast.Eq, ast.Is)):
                        context.make_finding(node, self)
