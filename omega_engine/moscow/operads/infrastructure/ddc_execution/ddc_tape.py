from __future__ import annotations

"""Preserve the implemented workflow DDC parser behind execution-domain ports."""
import json
import os
import re
import tempfile
from dataclasses import asdict
from pathlib import Path
from typing import Any, Sequence
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    IcMigrationRefusal,
    intelligence_path,
    read_activation,
    safe_path,
)
from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    IntelligenceRootUnresolvedError,
    resolve_intelligence_repo_root,
)
from omega_engine.moscow.operads.application.ddc_execution.parse_ddc_tape_use_case import (
    ParseDdcTapeUseCase,
)
from omega_engine.moscow.operads.domain.ddc_execution.errors import OperadDomainError, Refusal
from omega_engine.moscow.operads.domain.ddc_execution.tape import OperadCompositionReceipt
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.skill_operad.ddc_operad_parser import DdcOperadParser
from .ddc_tape_support import _refusal
from .workflow_ddc_tape_parser import WorkflowDdcTapeParser
from .file_ddc_receipt_storage import FileDdcReceiptStorage
from .ddc_tape_support import build_parse_ddc_tape_use_case
