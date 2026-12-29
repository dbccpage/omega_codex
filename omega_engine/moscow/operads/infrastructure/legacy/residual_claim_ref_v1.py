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


@dataclass(frozen=True)
class ResidualClaimRefV1:
    """Reference to a finite residual observation or claim."""

    claim_id: str
    subject_id: str
    residual_kind: str
    observation_digest: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.claim_id, "ResidualClaimRefV1.claim_id")
        _validate_name(self.subject_id, "ResidualClaimRefV1.subject_id")
        _validate_digest(self.observation_digest, "ResidualClaimRefV1.observation_digest")
        _validate_authority_none(self.authority_effect, "ResidualClaimRefV1")
