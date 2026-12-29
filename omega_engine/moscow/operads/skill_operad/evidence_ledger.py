from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, Any
from collections import defaultdict
import json
import math
from .quotient_operad_support import congruence_key, load_ledgers_from_trace
from .residual_evidence import ResidualEvidence


@dataclass
class EvidenceLedger:
    """Accumulated residual evidence for one concrete skill."""

    skill_id: str
    entries: List[ResidualEvidence] = field(default_factory=list)

    def add(self, run_id: str, phi_before: float, phi_after: float) -> None:
        from .residual_evidence import ResidualEvidence

        evidence = ResidualEvidence(run_id, phi_before, phi_after)
        matches = [entry for entry in self.entries if entry.run_id == evidence.run_id]
        if matches:
            if len(matches) != 1 or matches[0] != evidence:
                raise ValueError(f"conflicting duplicate run_id {run_id!r}")
            return
        self.entries.append(evidence)

    def __len__(self) -> int:
        return len(self.entries)

    def residual_class(self) -> str:
        """Scalar observations cannot establish a residual behavior class."""
        return "unknown"

    def is_stable(self, min_instances: int = 3) -> bool:
        """No finite count of these observations becomes a semantic certificate."""
        return False
