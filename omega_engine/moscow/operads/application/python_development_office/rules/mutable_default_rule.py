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


class MutableDefaultRule(AstRule):
    rule_id = 1
    rule_code = "MUTABLE_DEFAULT_ARG"
    default_message = "Mutable default argument in function declaration"
    default_remediation = (
        "Use None as default and initialize inside function (e.g. `items = items or []`)"
    )

    def check_function(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef, context: RuleContext
    ) -> None:
        all_defaults = list(node.args.defaults) + list(node.args.kw_defaults)
        for default in all_defaults:
            if default is None:
                continue
            if isinstance(default, (ast.List, ast.Dict, ast.Set)):
                context.make_finding(
                    default, self, f"Mutable literal default argument in function '{node.name}'"
                )
            elif isinstance(default, ast.Call) and isinstance(default.func, ast.Name):
                if default.func.id in ("list", "dict", "set"):
                    context.make_finding(
                        default,
                        self,
                        f"Mutable constructor default argument in function '{node.name}'",
                    )
