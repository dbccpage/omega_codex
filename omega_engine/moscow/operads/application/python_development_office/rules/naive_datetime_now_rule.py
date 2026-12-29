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


class NaiveDatetimeNowRule(AstRule):
    rule_id = 49
    rule_code = "NAIVE_DATETIME_NOW"
    default_message = "`datetime.now()` produces naive local timestamp without timezone"
    default_remediation = "Use `datetime.now(timezone.utc)`"

    def check_call(self, node: ast.Call, context: RuleContext) -> None:
        if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
            if (
                node.func.value.id == "datetime"
                and node.func.attr == "now"
                and (not node.args)
                and (not node.keywords)
            ):
                context.make_finding(node, self)
