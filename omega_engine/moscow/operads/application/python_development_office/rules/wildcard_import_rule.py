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


class WildcardImportRule(AstRule):
    rule_id = 12
    rule_code = "WILDCARD_IMPORT"
    default_message = "Wildcard import pollutes namespace"
    default_remediation = "Import specific symbols or import the module namespace directly"

    def check_import_from(self, node: ast.ImportFrom, context: RuleContext) -> None:
        if any((alias.name == "*" for alias in node.names)):
            context.make_finding(
                node, self, f"Wildcard import `from {node.module} import *` pollutes namespace"
            )
