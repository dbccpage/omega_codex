from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest

ALLOWED_FILES = frozenset({"prompt.txt", "workflow.json", "search_policy.py", "context_policy.py"})
PHASE_CAPS = {
    "preflight": 2000000,
    "discovery": 16000000,
    "transfer": 10000000,
    "ablations": 6000000,
    "ignition": 4000000,
    "retry": 2000000,
}


def require_digest(value):
    if (
        type(value) is not str
        or len(value) != 64
        or any((c not in "0123456789abcdef" for c in value))
    ):
        raise ValueError("INVALID_DIGEST")
