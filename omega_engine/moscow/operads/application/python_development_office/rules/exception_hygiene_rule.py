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


class ExceptionHygieneRule(AstRule):
    rule_id = 5
    rule_code = "BROAD_EXCEPTION_CATCH"
    default_message = "Catching overly broad exception"
    default_remediation = "Catch narrow domain exception classes whenever possible"

    def check_except(self, node: ast.ExceptHandler, context: RuleContext) -> None:
        if node.type is None:
            context.make_finding(
                node,
                self,
                "Bare `except:` catches SystemExit and KeyboardInterrupt",
                "Catch specific exception types or `except Exception:`",
            )
        elif isinstance(node.type, ast.Name) and node.type.id in ("Exception", "BaseException"):
            is_swallowed = len(node.body) == 1 and isinstance(node.body[0], ast.Pass)
            if is_swallowed:
                context.make_finding(
                    node,
                    self,
                    f"Empty `{node.type.id}: pass` silently swallows failures",
                    "Log the error, handle the specific condition, or re-raise",
                )
            else:
                context.make_finding(
                    node,
                    self,
                    f"Catching overly broad `{node.type.id}`",
                    "Catch narrow domain exception classes whenever possible",
                )
