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


class ViewDoesNotImportOrmRule(ArchitectureRule):
    """Enforces that Views and templates do not directly access ORM/database entities."""

    rule_id = 202
    rule_code = "MVC_VIEW_DIRECT_ORM"
    category = RuleCategory.MVC
    default_message = "View module directly imports database or ORM infrastructure"
    default_remediation = "Pass view models / DTOs from controller to view"

    def check_project(
        self,
        modules: Sequence[ModuleInfo],
        module_graph: dict[str, ModuleInfo],
        config: ArchitectureConfig,
    ) -> list[AntipatternFinding]:
        findings: list[AntipatternFinding] = []
        orm_packages = {"sqlalchemy", "django.db", "tortoise", "peewee", "pony", "psycopg2"}
        for module in modules:
            if module.is_test:
                continue
            is_view = "view" in module.package.lower() or "views" in PurePath(module.path).parts
            if not is_view:
                continue
            for imp_symbol in module.imported_symbols:
                for orm in orm_packages:
                    if imp_symbol.module.startswith(orm):
                        findings.append(
                            AntipatternFinding(
                                path=str(module.path),
                                line=imp_symbol.lineno,
                                column=0,
                                rule_id=self.rule_id,
                                rule_code=self.rule_code,
                                category=self.category.value,
                                message=f"View module '{module.package}' directly imports ORM '{imp_symbol.module}'",
                                remediation="Views must only consume presentation DTOs or ViewModels.",
                                severity="error",
                            )
                        )
        return findings
