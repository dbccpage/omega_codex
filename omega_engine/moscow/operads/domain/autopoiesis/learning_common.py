"""Common functions, constants, and path validation for autopoiesis learning.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass


def canonical(value: object) -> bytes:
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    ).encode("utf-8")


def digest(value: object) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def artifact_text_digest(raw: bytes) -> str:
    """Bind UTF-8 text while tolerating Git's Windows checkout line endings."""
    raw.decode("utf-8")
    return hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()


LEARNER_VERSION = "autop-learning-v1"
KINDS = frozenset({"RULE", "SKILL", "AGENT", "WORKFLOW", "CODE_GATE"})
OUTCOMES = frozenset({"NO_CHANGE", "BLOCKED", "FAILED", "VALIDATED"})


@dataclass(frozen=True)
class EvidenceSource:
    reference: str
    sha256: str


def validate_candidate_path(path: str, required_prefix: str | None = None) -> str:
    """Validate logical candidate path segments and ensure no path traversal."""
    if not isinstance(path, str) or isinstance(path, bool):
        raise TypeError(f"path must be a string, got {type(path).__name__}")
    if "\\" in path:
        raise ValueError(f"PATH_BACKSLASH_FORBIDDEN: {path!r}")
    norm = path.strip()
    if not norm or norm.startswith("/") or ":" in norm:
        raise ValueError(f"Invalid candidate path: {path!r}")
    parts = norm.split("/")
    if ".." in parts:
        raise ValueError(f"PATH_TRAVERSAL_DETECTED: {path!r}")
    if any(p in ("", ".") for p in parts):
        raise ValueError(f"PATH_SEGMENT_EMPTY_OR_DOT: {path!r}")
    if required_prefix:
        req_norm = required_prefix.replace("\\", "/").rstrip("/") + "/"
        if not norm.startswith(req_norm):
            raise ValueError(f"Path {path!r} does not start with required prefix {required_prefix!r}")
    return norm


__all__ = [
    "canonical",
    "digest",
    "artifact_text_digest",
    "LEARNER_VERSION",
    "KINDS",
    "OUTCOMES",
    "EvidenceSource",
    "validate_candidate_path",
]
