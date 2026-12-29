from __future__ import annotations

from pathlib import PurePath
from typing import Sequence
from omega_engine.moscow.operads.application.python_development_office.rules.base import ArchitectureRule
from omega_engine.moscow.operads.domain.python_development_office import (
    AntipatternFinding,
    ArchitectureConfig,
    ModuleInfo,
    RuleCategory,
)


class ThinControllerRule(ArchitectureRule):
    """Enforces thin controllers in MVC / Web presentation layers."""

    rule_id = 201
    rule_code = "MVC_FAT_CONTROLLER"
    category = RuleCategory.MVC
    default_message = "Controller exceeds lines-of-code threshold (Fat Controller)"
    default_remediation = (
        "Refactor business and persistence logic out of controller into use case services"
    )

    def check_project(
        self,
        modules: Sequence[ModuleInfo],
        module_graph: dict[str, ModuleInfo],
        config: ArchitectureConfig,
    ) -> list[AntipatternFinding]:
        findings: list[AntipatternFinding] = []
        for module in modules:
            if module.is_test:
                continue
            is_controller = (
                "controller" in module.package.lower()
                or "controllers" in PurePath(module.path).parts
            )
            if is_controller and module.loc > config.max_controller_loc:
                findings.append(
                    AntipatternFinding(
                        path=str(module.path),
                        line=1,
                        column=0,
                        rule_id=self.rule_id,
                        rule_code=self.rule_code,
                        category=self.category.value,
                        message=f"Controller module '{module.package}' is {module.loc} lines long (exceeds maximum {config.max_controller_loc} LOC)",
                        remediation="Extract business validation, domain orchestration, and queries into dedicated use case / service interactors.",
                        severity="warning",
                    )
                )
        return findings
