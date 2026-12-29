from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .obstruction_class import ObstructionClass


@dataclass
class Receipt:
    """Enriched hom-object / verification receipt."""

    receipt_id: str
    status: str
    evidence_scope: str
    obstructions: List[ObstructionClass] = field(default_factory=list)
    metadata: Dict[str, Any] = field(default_factory=dict)

    @property
    def is_pass(self) -> bool:
        return self.status == "PASS" and len(self.obstructions) == 0

    def compose(self, other: "Receipt") -> "Receipt":
        """Fail-closed Kleisli composition of receipts."""
        composite_status = "PASS" if self.is_pass and other.is_pass else "FAIL"
        combined_obs = list(self.obstructions) + list(other.obstructions)
        combined_scope = f"{self.evidence_scope} * {other.evidence_scope}"
        return Receipt(
            receipt_id=f"{self.receipt_id}::compose::{other.receipt_id}",
            status=composite_status,
            evidence_scope=combined_scope,
            obstructions=combined_obs,
            metadata={"left": self.metadata, "right": other.metadata},
        )
