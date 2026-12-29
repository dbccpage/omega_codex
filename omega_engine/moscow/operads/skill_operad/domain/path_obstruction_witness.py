from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple
from .witness import Witness


@dataclass(frozen=True)
class PathObstructionWitness(Witness):
    path_source: str
    path_target: str
    fibration_name: str
    detail: str

    def describe(self) -> str:
        return f"Path obstruction in fibration '{self.fibration_name}' along Path({self.path_source} -> {self.path_target}): {self.detail}"
