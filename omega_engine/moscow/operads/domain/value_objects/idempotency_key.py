from __future__ import annotations

from dataclasses import dataclass
from ._base_id import _BaseId


@dataclass(frozen=True, slots=True)
class IdempotencyKey(_BaseId):
    pass
