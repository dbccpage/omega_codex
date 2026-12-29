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


class OsSystemDeprecatedRule(AstRule):
    rule_id = 48
    rule_code = "OS_SYSTEM_DEPRECATED"
    default_message = "`os.system()` is insecure and unescaped"
    default_remediation = "Use `subprocess.run([...], check=True)`"

    def check_call(self, node: ast.Call, context: RuleContext) -> None:
        if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
            if node.func.value.id == "os" and node.func.attr == "system":
                context.make_finding(node, self)
