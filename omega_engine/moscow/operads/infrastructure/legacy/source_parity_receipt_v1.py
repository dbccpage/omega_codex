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
class SourceParityReceiptV1:
    """Witness checking byte agreement across the legacy-current source and 4-host mirrors."""

    receipt_id: str
    estate_root: str
    mirror_hashes: MappingProxyType[str, str]
    verified: bool
    authority_effect: str = "None"

    def __init__(
        self,
        receipt_id: str,
        estate_root: str,
        mirror_hashes: Mapping[str, str],
        verified: bool,
        authority_effect: str = "None",
    ) -> None:
        object.__setattr__(self, "receipt_id", receipt_id)
        object.__setattr__(self, "estate_root", estate_root)
        object.__setattr__(self, "mirror_hashes", MappingProxyType(dict(mirror_hashes)))
        object.__setattr__(self, "verified", verified)
        _validate_authority_none(authority_effect, "SourceParityReceiptV1")
        object.__setattr__(self, "authority_effect", "None")
