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


class RangeLenIndexingRule(AstRule):
    rule_id = 23
    rule_code = "RANGE_LEN_INDEXING"
    default_message = (
        "Iterating via `range(len(...))` or `range(0, len(...))` instead of direct iteration"
    )
    default_remediation = "Iterate directly `for item in collection:` or use `enumerate()`"

    def check_for(self, node: ast.For, context: RuleContext) -> None:
        if isinstance(node.iter, ast.Call) and isinstance(node.iter.func, ast.Name):
            if node.iter.func.id == "range" and has_len_call_in_args(node.iter):
                context.make_finding(node, self)
