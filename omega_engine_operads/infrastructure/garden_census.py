from __future__ import annotations
import ast
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Mapping
from .skill_budget_census_support import (
    BASELINE_SCHEMA,
    EVAL_BANK,
    EVAL_BANK_SCHEMA,
    GATE_SOURCE,
    SKILL_ROOT,
    _GOVERNED_NAMES,
    _LIMIT_NAMES,
    _assigned_constant,
    _governed_sequence,
    _literal_limit,
    _static_value,
    format_report,
    load_baseline,
    measure_garden,
    ratchet_violations,
    read_eval_bank_index,
    read_gate_terms,
    render_baseline,
    take_census,
)
from .gate_terms import GateTerms
from .skill_measurement import SkillMeasurement


@dataclass(frozen=True, slots=True)
class GardenCensus:
    """The measured garden, the gate's terms, and what follows from both."""

    terms: GateTerms
    measurements: tuple[SkillMeasurement, ...]

    def coverage(self) -> tuple[int, int]:
        """`(scanned, total)`. The number the gate does not print.

        Returned as a pair rather than a ratio so a caller cannot round away
        the difference between 5-of-110 and 109-of-110.
        """
        names = {m.name for m in self.measurements}
        return (len(names & self.terms.governed), len(names))

    def unscanned(self) -> tuple[str, ...]:
        return tuple(
            sorted((m.name for m in self.measurements if m.name not in self.terms.governed))
        )

    def breaches(self) -> tuple[SkillMeasurement, ...]:
        return tuple(
            (m for m in self.measurements if m.breaches(self.terms.max_lines, self.terms.max_bytes))
        )

    def unenforced_breaches(self) -> tuple[SkillMeasurement, ...]:
        """Breaches the gate cannot see.

        When this is the whole of `breaches()`, the gate passes while the
        invariant is violated -- which is the state this module was written in.
        """
        return tuple((m for m in self.breaches() if m.name not in self.terms.governed))

    def measurement(self, name: str) -> SkillMeasurement | None:
        for entry in self.measurements:
            if entry.name == name:
                return entry
        return None
