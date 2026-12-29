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


class AssertInProductionRule(AstRule):
    rule_id = 37
    rule_code = "ASSERT_AS_RUNTIME_CHECK"
    default_message = "`assert` can be disabled with Python `-O` optimization flags"
    default_remediation = "Raise explicit exceptions (e.g. ValueError) for runtime input validation"

    def check_assert(self, node: ast.Assert, context: RuleContext) -> None:
        if not context.is_test_file and context.current_function_name != "__eq__":
            context.make_finding(node, self)
