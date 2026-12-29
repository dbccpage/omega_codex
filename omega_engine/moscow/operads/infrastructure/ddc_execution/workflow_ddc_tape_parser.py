from __future__ import annotations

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
from .ddc_tape_support import _refusal, build_parse_ddc_tape_use_case


class WorkflowDdcTapeParser:
    def parse(
        self, source: str | Sequence[dict[str, Any]]
    ) -> Result[OperadCompositionReceipt, OperadDomainError]:
        result = DdcOperadParser(source).parse()
        if result.is_err:
            return Err(_refusal(result.unwrap_err()))
        return Ok(OperadCompositionReceipt(**asdict(result.unwrap())))

    def compress(self, source: str, **kwargs: Any) -> Result[dict[str, Any], OperadDomainError]:
        result = DdcOperadParser(source).compress_to_operad_signature(**kwargs)
        if result.is_err:
            return Err(_refusal(result.unwrap_err()))
        return Ok(result.unwrap())
