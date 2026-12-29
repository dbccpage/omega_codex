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


class BaseRule(ABC):
    """Base class for all analyzer rules."""

    rule_id: int = 0
    rule_code: str = "UNKNOWN_RULE"
    category: RuleCategory = RuleCategory.PITFALL
    default_message: str = "Rule violation detected"
    default_remediation: str = "Refactor code to avoid this pattern"
