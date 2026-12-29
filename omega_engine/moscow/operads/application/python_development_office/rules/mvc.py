from __future__ import annotations

"""Model-View-Controller (MVC) architecture and boundary rules."""
from pathlib import PurePath
from typing import Sequence
from omega_engine.moscow.operads.application.python_development_office.rules.base import ArchitectureRule
from omega_engine.moscow.operads.domain.python_development_office import (
    AntipatternFinding,
    ArchitectureConfig,
    ModuleInfo,
    RuleCategory,
)
from .thin_controller_rule import ThinControllerRule
from .view_does_not_import_orm_rule import ViewDoesNotImportOrmRule
