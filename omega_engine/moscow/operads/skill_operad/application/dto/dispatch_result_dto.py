from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple


@dataclass(frozen=True)
class DispatchResultDTO:
    """Result of dispatching or resolving an operadic operation."""

    op_id: str
    is_resolved: bool
    source_colours: Tuple[str, ...]
    target_colour: str
    detail: str
    authority_effect: str = "None"
