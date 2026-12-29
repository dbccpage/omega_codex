from __future__ import annotations

"""Model-View-Controller (MVC) architecture and boundary rules."""
from typing import Sequence
from python_development_office.domain import (
    AntipatternFinding,
    ArchitectureConfig,
    ModuleInfo,
    RuleCategory,
)
from python_development_office.use_cases.rules.base import ArchitectureRule
from .thin_controller_rule import ThinControllerRule
from .view_does_not_import_orm_rule import ViewDoesNotImportOrmRule
