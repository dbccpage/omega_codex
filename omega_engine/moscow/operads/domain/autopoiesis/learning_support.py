from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from .ports import ArtifactLocation, HarvestVaultPort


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
