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


@dataclass(frozen=True, slots=True)
class SkillMeasurement:
    """One skill, measured. Line and byte counts, nothing interpreted."""

    name: str
    lines: int
    size: int

    def breaches(self, max_lines: int, max_bytes: int) -> bool:
        return self.lines > max_lines or self.size > max_bytes
