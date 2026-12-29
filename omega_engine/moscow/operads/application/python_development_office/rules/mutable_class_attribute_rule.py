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


class MutableClassAttributeRule(AstRule):
    rule_id = 34
    rule_code = "MUTABLE_CLASS_ATTRIBUTE"
    default_message = "Mutable class attribute declared in class body"
    default_remediation = "Initialize mutable collection inside `__init__()` on self"

    def check_class(self, node: ast.ClassDef, context: RuleContext) -> None:
        for item in node.body:
            if isinstance(item, ast.Assign) and isinstance(
                item.value, (ast.List, ast.Dict, ast.Set)
            ):
                context.make_finding(item, self, f"Mutable class attribute in class '{node.name}'")
