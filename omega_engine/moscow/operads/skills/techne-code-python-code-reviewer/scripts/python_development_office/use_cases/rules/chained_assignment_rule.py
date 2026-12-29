from __future__ import annotations

import ast
from python_development_office.use_cases.ast_utils import get_decorator_names, has_len_call_in_args
from python_development_office.use_cases.rules.base import AstRule, RuleContext
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES, MUTATING_METHODS


class ChainedAssignmentRule(AstRule):
    rule_id = 32
    rule_code = "MUTABLE_CHAIN_ASSIGNMENT"
    default_message = "Chained assignment of mutable collection shares identical reference"
    default_remediation = "Initialize targets separately or use `.copy()`"

    def check_assign(self, node: ast.Assign, context: RuleContext) -> None:
        if len(node.targets) > 1 and isinstance(node.value, (ast.List, ast.Dict, ast.Set)):
            context.make_finding(node, self)
