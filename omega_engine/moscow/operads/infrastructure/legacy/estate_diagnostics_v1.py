from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
from types import MappingProxyType
from typing import Any
from omega_engine.moscow.operads.domain.value_objects.authority import AuthorityEffect
from .models_support import (
    ADMITTED_COLOURS,
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STATUSES,
    DECLARATION_STRICT_EXPLICIT,
    DIGEST_PATTERN,
    NAME_PATTERN,
    _validate_authority_none,
    _validate_digest,
    _validate_name,
    normalize_estate_path,
)
from .estate_diagnostic_finding_v1 import EstateDiagnosticFindingV1


@dataclass(frozen=True)
class EstateDiagnosticsV1:
    """Diagnostics and refusal container for catalog compilation."""

    status: str
    findings: tuple[EstateDiagnosticFindingV1, ...]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if not isinstance(self.findings, tuple):
            object.__setattr__(self, "findings", tuple(self.findings))
        _validate_authority_none(self.authority_effect, "EstateDiagnosticsV1")

    @property
    def is_ok(self) -> bool:
        return self.status == "OK" and len(self.findings) == 0
