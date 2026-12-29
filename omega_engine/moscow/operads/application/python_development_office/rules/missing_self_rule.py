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


class MissingSelfRule(AstRule):
    rule_id = 43
    rule_code = "MISSING_SELF_ARGUMENT"
    default_message = "Instance method has no 'self' parameter"
    default_remediation = (
        "Add 'self' as first parameter or mark method with @staticmethod/@classmethod"
    )

    def check_function(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef, context: RuleContext
    ) -> None:
        if context.current_class_name and context.function_depth == 1:
            dec_names = get_decorator_names(node)
            if "staticmethod" not in dec_names and "classmethod" not in dec_names:
                if not node.args.args and (not node.args.posonlyargs):
                    context.make_finding(
                        node,
                        self,
                        f"Instance method '{node.name}' in class '{context.current_class_name}' has no 'self' parameter",
                    )
