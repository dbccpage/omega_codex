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


class StaticMethodClsRule(AstRule):
    rule_id = 35
    rule_code = "STATICMETHOD_CLS_MISUSE"
    default_message = "@staticmethod defines 'cls' argument"
    default_remediation = "Use @classmethod when class context is required"

    def check_function(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef, context: RuleContext
    ) -> None:
        dec_names = get_decorator_names(node)
        if "staticmethod" in dec_names:
            if node.args.args and node.args.args[0].arg == "cls":
                context.make_finding(
                    node, self, f"@staticmethod '{node.name}' defines 'cls' argument"
                )
