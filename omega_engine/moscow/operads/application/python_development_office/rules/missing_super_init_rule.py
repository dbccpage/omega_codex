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


class MissingSuperInitRule(AstRule):
    rule_id = 33
    rule_code = "MISSING_SUPER_INIT"
    default_message = "Subclass `__init__` does not call `super().__init__()`"
    default_remediation = "Add `super().__init__(...)` call in child `__init__`"

    def check_class(self, node: ast.ClassDef, context: RuleContext) -> None:
        if node.bases:
            for item in node.body:
                if (
                    isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef))
                    and item.name == "__init__"
                ):
                    has_super = any(
                        (
                            isinstance(call, ast.Call)
                            and isinstance(call.func, ast.Attribute)
                            and isinstance(call.func.value, ast.Call)
                            and isinstance(call.func.value.func, ast.Name)
                            and (call.func.value.func.id == "super")
                            for call in ast.walk(item)
                        )
                    )
                    is_pass = not item.body or (
                        len(item.body) == 1 and isinstance(item.body[0], ast.Pass)
                    )
                    if not has_super and (not is_pass):
                        context.make_finding(
                            item,
                            self,
                            f"Subclass '{node.name}.__init__' does not call super().__init__()",
                        )
