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


class RaiseStringLiteralRule(AstRule):
    rule_id = 29
    rule_code = "RAISE_STRING_LITERAL"
    default_message = "Raising string literal is invalid Python 3 exception syntax"
    default_remediation = "Raise an instance of Exception (e.g. `raise ValueError('...')`)"

    def check_raise(self, node: ast.Raise, context: RuleContext) -> None:
        if node.exc and isinstance(node.exc, ast.Constant) and isinstance(node.exc.value, str):
            context.make_finding(node, self)
