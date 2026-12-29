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


class GlobalDeclarationRule(AstRule):
    rule_id = 31
    rule_code = "EXCESSIVE_GLOBAL"
    default_message = "Excessive global variable declarations in function"
    default_remediation = "Refactor state to a class or return state tuples/dataclasses"

    def check_function(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef, context: RuleContext
    ) -> None:
        global_nodes = [stmt for stmt in node.body if isinstance(stmt, ast.Global)]
        total = sum((len(g.names) for g in global_nodes))
        if total >= 3:
            context.make_finding(
                node, self, f"Function '{node.name}' declares {total} global variables"
            )
