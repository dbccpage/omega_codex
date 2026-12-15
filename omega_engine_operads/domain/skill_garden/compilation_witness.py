"""Compilation witness certifying operadic quotienting and associativity.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True, slots=True)
class CompilationWitness:
    """Witness certifying raw pipeline reduction and associativity properties."""

    raw_length: int
    reduced_length: int
    is_associative: bool = False
    tree_witness: Any = None
    trace_digest: str = ""
