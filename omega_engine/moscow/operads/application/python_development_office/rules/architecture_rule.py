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


class ArchitectureRule(BaseRule):
    """Rule inspecting cross-module architecture, layer boundaries, and dependency graph."""

    category: RuleCategory = RuleCategory.CLEAN_ARCH

    @abstractmethod
    def check_project(
        self,
        modules: Sequence[ModuleInfo],
        module_graph: dict[str, ModuleInfo],
        config: ArchitectureConfig,
    ) -> list[AntipatternFinding]:
        """Evaluate architectural invariants across the project module graph."""
        ...
