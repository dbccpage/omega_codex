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


class ComplexLambdaRule(AstRule):
    rule_id = 44
    rule_code = "COMPLEX_LAMBDA"
    default_message = "Overly complex lambda expression"
    default_remediation = "Define a named local function (`def`) for non-trivial logic"

    def check_call(self, node: ast.Call, context: RuleContext) -> None:
        if isinstance(node.func, ast.Lambda):
            if len(list(ast.walk(node.func))) > 15:
                context.make_finding(node, self)
