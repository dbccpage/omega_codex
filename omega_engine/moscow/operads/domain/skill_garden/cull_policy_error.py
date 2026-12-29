from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from datetime import datetime
from typing import Any, NamedTuple


class CullPolicyError(DomainError, RuntimeError):
    """A malformed or unavailable policy boundary, distinct from refusing nomination."""
