from __future__ import annotations

import ast
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from pathlib import Path
from typing import Sequence
from omega_engine.moscow.operads.domain.python_development_office import (
    AntipatternFinding,
    ArchitectureConfig,
    ModuleInfo,
    RuleCategory,
)
from .base_rule import BaseRule


class AstRule(BaseRule):
    """Rule inspecting AST nodes during single-file traversal."""

    def check_function(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef, context: RuleContext
    ) -> None:
        pass

    def check_class(self, node: ast.ClassDef, context: RuleContext) -> None:
        pass

    def check_compare(self, node: ast.Compare, context: RuleContext) -> None:
        pass

    def check_assign(self, node: ast.Assign, context: RuleContext) -> None:
        pass

    def check_aug_assign(self, node: ast.AugAssign, context: RuleContext) -> None:
        pass

    def check_call(self, node: ast.Call, context: RuleContext) -> None:
        pass

    def check_import_from(self, node: ast.ImportFrom, context: RuleContext) -> None:
        pass

    def check_except(self, node: ast.ExceptHandler, context: RuleContext) -> None:
        pass

    def check_raise(self, node: ast.Raise, context: RuleContext) -> None:
        pass

    def check_assert(self, node: ast.Assert, context: RuleContext) -> None:
        pass

    def check_for(self, node: ast.For, context: RuleContext) -> None:
        pass


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .rule_context import RuleContext
