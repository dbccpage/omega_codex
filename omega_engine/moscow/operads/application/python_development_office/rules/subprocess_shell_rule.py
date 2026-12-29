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


class SubprocessShellRule(AstRule):
    rule_id = 46
    rule_code = "SUBPROCESS_SHELL_TRUE"
    default_message = "`subprocess` invoked with `shell=True`"
    default_remediation = "Pass list of argument strings and omit `shell=True`"

    def check_call(self, node: ast.Call, context: RuleContext) -> None:
        if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
            if node.func.value.id == "subprocess" and node.func.attr in (
                "run",
                "Popen",
                "call",
                "check_call",
                "check_output",
            ):
                for kw in node.keywords:
                    if (
                        kw.arg == "shell"
                        and isinstance(kw.value, ast.Constant)
                        and bool(kw.value.value)
                    ):
                        context.make_finding(node, self)
