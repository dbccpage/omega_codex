from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .obstruction_class import ObstructionClass


@dataclass
class OperadSpec:
    """Level 2 Operad O = (C, Sigma, circ, I)."""

    id: str
    domain: str
    colours: Set[str]
    generators: Dict[str, Tuple[Tuple[str, ...], str]]
    ideals: List[str]
    enrichment: str = "Receipt"
    lineage: Dict[str, Any] = field(default_factory=dict)
    obstruction_classes: List[ObstructionClass] = field(default_factory=list)

    def validate_internal_coherence(self) -> None:
        """Verify that all generators reference declared colours."""
        from .operad_management_error import OperadManagementError

        for g_name, (sources, target) in self.generators.items():
            for s in sources:
                if s not in self.colours:
                    raise OperadManagementError(
                        f"Generator '{g_name}' references undeclared source colour '{s}' in operad '{self.id}'"
                    )
            if target not in self.colours:
                raise OperadManagementError(
                    f"Generator '{g_name}' references undeclared target colour '{target}' in operad '{self.id}'"
                )
