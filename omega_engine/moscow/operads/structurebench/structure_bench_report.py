from __future__ import annotations
import hashlib
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any
from .errors import StructureBenchError
from .pass_to_master import inspect_obligations
from .path_bundle_reader import PathBundleReader
from .ports import BundleReader
from .strict_json import decode_json as _decode_json
from .strict_json import jsonl_key_order_findings
from .strict_json import keys_in_order as _keys_in_order
from .evaluator_support import (
    ACT_HEADERS,
    BIJECTION_KEYS,
    BUNDLE_FILES,
    CONSTRAINT_IDS,
    DDC_TAPE,
    GATE_INCIDENCE,
    HASHED_FILES,
    JSON_FILES,
    LEGACY_DDA_TAPE,
    TRUNCATION_MARKERS,
    UTF8_BOM,
    VALID_TERMINAL_VERDICTS,
    audit_gate_incidence,
    build_gate_incidence_matrix,
    evaluate_bundle,
)
from .constraint_result import ConstraintResult


@dataclass(frozen=True, slots=True)
class StructureBenchReport:
    """Every declared constraint, evaluated. Coverage stated, not implied."""

    results: tuple[ConstraintResult, ...]

    def __post_init__(self) -> None:
        seen = [result.constraint_id for result in self.results]
        if sorted(seen) != sorted(CONSTRAINT_IDS):
            missing = sorted(set(CONSTRAINT_IDS) - set(seen))
            extra = sorted(set(seen) - set(CONSTRAINT_IDS))
            raise StructureBenchError(
                "INCOMPLETE_REPORT",
                f"a report must cover every declared constraint; missing={missing} extra={extra}",
            )

    def by_outcome(self, outcome: ConstraintOutcome) -> tuple[ConstraintResult, ...]:
        return tuple((r for r in self.results if r.outcome is outcome))

    def coverage(self) -> tuple[int, int]:
        """`(decided, declared)` -- how many constraints were decided.

        Decided means `SATISFIED` or `VIOLATED`. `UNVERIFIABLE` and
        `NOT_APPLICABLE` are not decisions and are not counted.

        A pair rather than a ratio, for the same reason the skill budget census
        returns one: a percentage lets 3-of-11 and 10-of-11 round together.
        """
        from .evaluator_decided_outcomes_binding import DECIDED_OUTCOMES

        decided = sum((1 for r in self.results if r.outcome in DECIDED_OUTCOMES))
        return (decided, len(self.results))

    def is_clean(self) -> bool:
        """Clean means every constraint was **decided** and every one passed.

        An unverifiable constraint is not a pass. A bundle whose hash binding
        cannot be checked is not a bundle whose hash binding is sound. A
        constraint that holds only vacuously (`NOT_APPLICABLE`) is not a pass
        either.
        """
        from .constraint_outcome import ConstraintOutcome

        return all((r.outcome is ConstraintOutcome.SATISFIED for r in self.results))

    def audit_gate_incidence(self, host: Any = None) -> GateIncidenceAuditReport:
        """Execute linear gate-incidence audit on this report using native lggr_soundness."""
        return audit_gate_incidence(self, host=host)

    def render(self) -> str:
        from .constraint_outcome import ConstraintOutcome

        decided, declared = self.coverage()
        lines = [
            "=== STRUCTUREBENCH RELATIONAL CONTRACT REPORT ===",
            f"constraints declared : {declared}",
            f"constraints decided  : {decided}",
            f"  satisfied          : {len(self.by_outcome(ConstraintOutcome.SATISFIED))}",
            f"  violated           : {len(self.by_outcome(ConstraintOutcome.VIOLATED))}",
            f"not decided          : {declared - decided}",
            f"  unverifiable       : {len(self.by_outcome(ConstraintOutcome.UNVERIFIABLE))}",
            f"  not applicable     : {len(self.by_outcome(ConstraintOutcome.NOT_APPLICABLE))}",
            "",
        ]
        for result in self.results:
            lines.append(f"  [{result.outcome.value:14s}] {result.constraint_id}")
            lines.append(f"                 {result.detail}")
        return "\n".join(lines)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .constraint_outcome import ConstraintOutcome
    from .gate_incidence_audit_report import GateIncidenceAuditReport
