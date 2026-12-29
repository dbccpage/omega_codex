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


class MutatingMethodAssignmentRule(AstRule):
    rule_id = 17
    rule_code = "MUTATING_METHOD_ASSIGNMENT"
    default_message = "Assigning return value of in-place mutating method (returns None)"
    default_remediation = (
        "Call method without assignment or use non-mutating alternative (e.g. sorted())"
    )

    def check_assign(self, node: ast.Assign, context: RuleContext) -> None:
        if isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Attribute):
            if node.value.func.attr in MUTATING_METHODS:
                for target in node.targets:
                    if (
                        isinstance(target, ast.Name)
                        and isinstance(node.value.func.value, ast.Name)
                        and (target.id == node.value.func.value.id)
                    ):
                        context.make_finding(
                            node,
                            self,
                            f"Assigning return value of mutating method '{node.value.func.attr}()' on '{target.id}'",
                        )
