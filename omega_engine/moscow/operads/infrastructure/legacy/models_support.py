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

NAME_PATTERN = re.compile("^[a-z0-9_\\-]+$")
DIGEST_PATTERN = re.compile("^sha256:[0-9a-f]{64}$")
ADMITTED_COLOURS = frozenset(
    {"State", "Proof", "Paper", "Code", "Contract", "Receipt", "Ledger", "Diagram", "Audit", "Post"}
)
ADMITTED_RESIDUAL = "unknown"
DECLARATION_STRICT_EXPLICIT = "STRICT_EXPLICIT"
DECLARATION_COMPATIBILITY_DEFAULTED = "COMPATIBILITY_DEFAULTED"
DECLARATION_STATUSES = frozenset({DECLARATION_STRICT_EXPLICIT, DECLARATION_COMPATIBILITY_DEFAULTED})


def normalize_estate_path(raw_path: str) -> str:
    """Return the sole canonical estate-relative path or refuse it."""
    if type(raw_path) is not str or not raw_path:
        raise TypeError("estate path must be a non-empty exact str")
    normalized = raw_path.replace("\\", "/")
    while normalized.startswith("./"):
        normalized = normalized[2:]
    normalized = normalized.removeprefix(".agents/")
    path = PurePosixPath(normalized)
    if (
        not normalized
        or normalized.startswith("/")
        or re.match("^[A-Za-z]:/", normalized)
        or path.is_absolute()
        or (".." in path.parts)
    ):
        raise ValueError(f"snapshot path escapes estate root: {raw_path!r}")
    return path.as_posix()


def _validate_name(val: str, label: str) -> str:
    if type(val) is not str or not NAME_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match ^[a-z0-9_\\-]+$, got {val!r}")
    return val


def _validate_digest(val: str, label: str) -> str:
    if type(val) is not str or not DIGEST_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match sha256:[0-9a-f]{{64}}, got {val!r}")
    return val


def _validate_authority_none(val: str, label: str) -> str:
    if val != AuthorityEffect.NONE.value and val != "None":
        raise ValueError(f"{label} authority_effect must be 'None', got {val!r}")
    return "None"
