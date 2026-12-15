from __future__ import annotations

from dataclasses import dataclass
from ._base_id import _BaseId


@dataclass(frozen=True, slots=True)
class OperandId(_BaseId):
    pass
