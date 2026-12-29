from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime
from typing import Any


@dataclass(frozen=True, slots=True)
class CatalogViewDTO:
    catalog_id: str
    estate_ref: str
    epoch: int
    total_skills: int
    total_operations: int
    catalog_digest: str
    compiled_at: datetime
    storage_integrity_valid: bool = True
    skills: dict[Any, Any] = field(default_factory=dict)
    operations: dict[Any, Any] = field(default_factory=dict)
