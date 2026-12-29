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


class DictKeysMembershipRule(AstRule):
    rule_id = 26
    rule_code = "DICT_KEYS_MEMBERSHIP"
    default_message = "Unnecessary `.keys()` call in membership test"
    default_remediation = "Check membership directly with `key in dict`"

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.In, ast.NotIn)):
                if isinstance(right, ast.Call) and isinstance(right.func, ast.Attribute):
                    if right.func.attr == "keys":
                        context.make_finding(node, self)
