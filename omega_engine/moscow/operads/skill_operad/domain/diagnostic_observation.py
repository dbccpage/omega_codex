from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple


@dataclass(frozen=True)
class DiagnosticObservation:
    """Observation row recorded in evidence traces without authority promotion."""

    skill_id: str
    run_id: str
    phi_before: float
    phi_after: float
    delta_phi: float
    authority_effect: str = "None"
