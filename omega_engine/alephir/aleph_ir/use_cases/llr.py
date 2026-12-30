"""Access the independent last-literal report oracle and typed LLR owners.

AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import PurePath
from typing import Any, Sequence

from ..domain import llr_oracle as _oracle

from ..domain import obstruction
from ..domain.rop import DomainError, Err, Ok, Result

# Pure path arithmetic only (no symlink resolution: that is file-system I/O).
ORACLE_MODULE = PurePath(_oracle.__file__)
LLR_DIR = ORACLE_MODULE.parent

CANONICAL_LEAN_OWNERS: dict[str, str] = {
    "finite_report_ir": "fm/lean/Aleph/0.8.1.0.0.FiniteReportIR.lean",
    "finite_report_readouts": "fm/lean/Aleph/0.8.1.0.1.FiniteReportReadouts.lean",
    "last_literal_report": "fm/lean/Aleph/0.8.1.0.2.LastLiteralReport.lean",
    "last_literal_report_laws": "fm/lean/Aleph/0.8.1.0.3.LastLiteralReportLaws.lean",
    "last_literal_report_readout": "fm/lean/Aleph/0.8.1.0.4.LastLiteralReportReadout.lean",
    "last_literal_canonical": "fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean",
    "occurrence_selection": "fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean",
    "last_literal_append": "fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean",
    "partition_append_obstruction": "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
}


def reference_sweep():
    """Return the same oracle module used by the standalone LLR audits."""
    return _oracle


@dataclass(frozen=True, eq=False)
class OccurrenceSelection:
    """Typed Fin-bounded selector mirroring `Aleph.FiniteReport.IR.OccurrenceSelection`.

    Each entry in `indices` names an in-bounds input occurrence `0 <= i < input_size`.
    Repeated indices and reordering are allowed; out-of-bounds indices are refused.
    """
    input_size: int
    indices: tuple[int, ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.input_size, self.indices) == (other.input_size, other.indices)

    def __hash__(self) -> int:
        return hash((type(self), self.input_size, self.indices))

    @classmethod
    def create(cls, input_size: int, indices: Sequence[int]) -> Result[OccurrenceSelection, DomainError]:
        try:
            return Ok(cls(input_size=input_size, indices=tuple(indices)))
        except (TypeError, ValueError) as exc:
            return Err(DomainError(code="invalid-occurrence-selection", detail=str(exc), failure_class="F04"))

    def __post_init__(self) -> None:
        if isinstance(self.input_size, bool) or not isinstance(self.input_size, int) or self.input_size < 0:
            raise ValueError(f"input_size must be a non-negative int, got {self.input_size!r}")
        for pos, idx in enumerate(self.indices):
            if isinstance(idx, bool) or not isinstance(idx, int):
                raise ValueError(f"selector index at {pos} must be int, got {idx!r}")
            if not (0 <= idx < self.input_size):
                raise ValueError(
                    f"selector index {idx} at {pos} out of bounds for input_size={self.input_size}"
                )

    @property
    def output_size(self) -> int:
        return len(self.indices)

    def select(self, xs: Sequence[Any]) -> list[Any]:
        if len(xs) != self.input_size:
            raise ValueError(f"expected sequence length {self.input_size}, got {len(xs)}")
        return [xs[i] for i in self.indices]

    def compose(self, inner: OccurrenceSelection) -> OccurrenceSelection:
        """Mirror `OccurrenceSelection.select_comp`: `(s.select xs)` selected by `inner`."""
        if inner.input_size != self.output_size:
            raise ValueError(
                f"composition mismatch: inner.input_size={inner.input_size} != self.output_size={self.output_size}"
            )
        return OccurrenceSelection(
            input_size=self.input_size,
            indices=tuple(self.indices[j] for j in inner.indices),
        )

    def restrict_normalized(self, xs: Sequence[Any]) -> tuple[list[int], list[Any]]:
        """Mirror `restrictCert_indices`: normalize the selected occurrences canonically."""
        selected = self.select(xs)
        return _oracle.canonical(selected)


def check_append_obstruction(
    xs: Sequence[int],
    ys: Sequence[int],
    suffix: int,
) -> dict[str, Any]:
    """Check whether appending `suffix` separates two sequences merged by last-literal report.

    Reuses `aleph_ir.domain.llr_oracle.canonical` and `aleph_ir.domain.obstruction.find_obstructions`.
    """
    rep_x = tuple(_oracle.canonical(list(xs))[0])
    rep_y = tuple(_oracle.canonical(list(ys))[0])
    app_x = tuple(_oracle.canonical(list(xs) + [suffix])[0])
    app_y = tuple(_oracle.canonical(list(ys) + [suffix])[0])

    # Run finite obstruction check on the two-element carrier {0, 1}.
    res = obstruction.find_obstructions(
        [0, 1],
        {0: rep_x, 1: rep_y},
        protected={"append_word": {0: app_x, 1: app_y}},
    )
    return {
        "lean_owner": CANONICAL_LEAN_OWNERS["partition_append_obstruction"],
        "report_left": list(rep_x),
        "report_right": list(rep_y),
        "appended_left": list(app_x),
        "appended_right": list(app_y),
        "obstructed": res.obstructed,
        "witness": res.counterexamples[0] if res.counterexamples else None,
    }
