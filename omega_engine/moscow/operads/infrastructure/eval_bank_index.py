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
class EvalBankIndex:
    """Case ids named by the eval bank file. Not a run, and not a pass count."""

    schema: str
    case_ids: tuple[str, ...]
    executed: bool

    def __post_init__(self) -> None:
        from .census_error import CensusError

        if type(self.executed) is not bool or self.executed is not False:
            raise CensusError("BANK_NOT_RUN", "an index of case ids is not a run of eval_runner.py")

    def __eq__(self, other: object) -> bool:
        assert type(self) is type(other)
        assert isinstance(other, EvalBankIndex)
        return (
            self.schema == other.schema
            and self.case_ids == other.case_ids
            and (self.executed is other.executed)
        )

    def __hash__(self) -> int:
        return hash((type(self), self.schema, self.case_ids, self.executed))
