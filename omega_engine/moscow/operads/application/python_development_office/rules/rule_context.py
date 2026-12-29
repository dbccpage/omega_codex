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


@dataclass
class RuleContext:
    """Context provided to AST rules during single-file analysis."""

    path: Path
    is_test_file: bool
    config: ArchitectureConfig
    suppressions: dict[int, set[str]] = field(default_factory=dict)
    findings: list[AntipatternFinding] = field(default_factory=list)
    current_class_name: str | None = None
    current_function_name: str | None = None
    function_depth: int = 0

    def make_finding(
        self,
        node: ast.AST,
        rule: BaseRule,
        message: str | None = None,
        remediation: str | None = None,
        category: RuleCategory = RuleCategory.PITFALL,
        severity: str = "error",
    ) -> AntipatternFinding | None:
        """Create a finding if not suppressed by inline comment."""
        line = getattr(node, "lineno", 1)
        col = getattr(node, "col_offset", 0)
        if line in self.suppressions:
            allowed = self.suppressions[line]
            if "*" in allowed or rule.rule_code.upper() in allowed:
                return None
        finding = AntipatternFinding(
            path=str(self.path),
            line=line,
            column=col,
            rule_id=rule.rule_id,
            rule_code=rule.rule_code,
            category=category.value,
            message=message or rule.default_message,
            remediation=remediation or rule.default_remediation,
            severity=severity,
        )
        self.findings.append(finding)
        return finding


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .base_rule import BaseRule
