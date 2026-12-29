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


class BuiltinShadowingRule(AstRule):
    rule_id = 8
    rule_code = "BUILTIN_SHADOWING"
    default_message = "Variable name shadows Python built-in"
    default_remediation = "Rename variable to avoid shadowing built-in name"

    def check_assign(self, node: ast.Assign, context: RuleContext) -> None:
        for target in node.targets:
            if isinstance(target, ast.Name) and target.id in BUILTIN_SHADOW_NAMES:
                context.make_finding(
                    node,
                    self,
                    f"Variable name '{target.id}' shadows Python built-in",
                    f"Rename variable to avoid shadowing built-in `{target.id}`",
                )
