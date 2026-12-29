from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class CompileCatalogResultDTO:
    catalog_id: str
    estate_ref: str
    epoch: int
    total_skills: int
    total_operations: int
    catalog_digest: str
