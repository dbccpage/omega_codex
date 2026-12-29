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

DDC_TAPE = "ddc.jsonl"
LEGACY_DDA_TAPE = "dda_actions.jsonl"
BUNDLE_FILES = ("receipt.json", "novella.md", DDC_TAPE, "summary.json")
JSON_FILES = ("receipt.json", DDC_TAPE, "summary.json")
HASHED_FILES = ("novella.md", DDC_TAPE, "summary.json")
UTF8_BOM = b"\xef\xbb\xbf"
ACT_HEADERS = (
    "# Act I:",
    "# Act II:",
    "# Act III:",
    "# Act IV:",
    "# Act V:",
    "# Act VI:",
    "# Act VII:",
)
TRUNCATION_MARKERS = (
    "... [truncated] ...",
    "[truncated]",
    "[rest of output omitted]",
    "[output omitted]",
    "... (truncated)",
)
CONSTRAINT_IDS = (
    "C1_FILES_PRESENT",
    "C1_UTF8_NO_BOM",
    "C1_JSON_PARSES",
    "C1_JSON_KEYS_SORTED",
    "C1_JSONL_ONE_OBJECT_PER_LINE",
    "C2_RECEIPT_SUMMARY_BIJECTION",
    "C2_HASH_BINDING",
    "C2_NOVELLA_ACTION_BIJECTION",
    "C3_ACT_SECTIONS_PRESENT",
    "C3_NO_TRUNCATION_MARKERS",
    "C3_PASS_TO_MASTER_OBLIGATIONS",
)
VALID_TERMINAL_VERDICTS = (
    "PASS_TO_MASTER",
    "REFUSED",
    "COMPOSTED",
    "ADMITTED",
    "PROPOSED_FOR_EXTERNAL_ADMISSION",
)
BIJECTION_KEYS = ("task_key", "receipt_id", "selected_candidate_id")
GATE_INCIDENCE: dict[str, tuple[str, ...]] = {
    "C1_FILES_PRESENT": ("receipt.json", "novella.md", DDC_TAPE, "summary.json"),
    "C1_UTF8_NO_BOM": ("receipt.json", "novella.md", DDC_TAPE, "summary.json"),
    "C1_JSON_PARSES": ("receipt.json", "summary.json"),
    "C1_JSON_KEYS_SORTED": ("receipt.json", DDC_TAPE, "summary.json"),
    "C1_JSONL_ONE_OBJECT_PER_LINE": (DDC_TAPE,),
    "C2_RECEIPT_SUMMARY_BIJECTION": ("receipt.json", "summary.json"),
    "C2_HASH_BINDING": ("receipt.json", "novella.md", DDC_TAPE, "summary.json"),
    "C2_NOVELLA_ACTION_BIJECTION": ("novella.md", DDC_TAPE),
    "C3_ACT_SECTIONS_PRESENT": ("novella.md",),
    "C3_NO_TRUNCATION_MARKERS": ("novella.md",),
    "C3_PASS_TO_MASTER_OBLIGATIONS": ("receipt.json", "novella.md", DDC_TAPE, "summary.json"),
}


def build_gate_incidence_matrix() -> tuple[tuple[str, ...], tuple[str, ...], list[list[str]]]:
    """Build the exact rational linear gate-incidence matrix D (gates x artifacts).

    Returns (CONSTRAINT_IDS, BUNDLE_FILES, rows_as_exact_strings).
    """
    rows = []
    for g in CONSTRAINT_IDS:
        rows.append(["1" if f in GATE_INCIDENCE.get(g, ()) else "0" for f in BUNDLE_FILES])
    return (CONSTRAINT_IDS, BUNDLE_FILES, rows)


def audit_gate_incidence(
    report: StructureBenchReport | None = None, host: Any = None
) -> GateIncidenceAuditReport:
    """Audit linear gate incidence using exact LGGR V soundness check rank(Q·D) = rank(D).

    D is the 11x4 gate-artifact incidence matrix over Q.
    Q is the 11x11 diagonal observation projector: Q_ii = 1 if gate i was decided
    (SATISFIED or VIOLATED), and 0 if it was not (UNVERIFIABLE or NOT_APPLICABLE),
    or all 1s if report is None.

    Soundness holds iff rank(Q·D) = rank(D). When soundness fails, returns an unsoundness
    witness vector v with D v != 0 and Q D v = 0.
    """
    from .evaluator_decided_outcomes_binding import DECIDED_OUTCOMES
    from .gate_incidence_audit_report import GateIncidenceAuditReport

    if host is None:
        from omega_engine_pfp.ffi import get_default_host

        host = get_default_host()
    _, _, d_matrix = build_gate_incidence_matrix()
    dim_gates = len(CONSTRAINT_IDS)
    q_matrix = [["0"] * dim_gates for _ in range(dim_gates)]
    if report is None:
        for i in range(dim_gates):
            q_matrix[i][i] = "1"
    else:
        decided_ids = {r.constraint_id for r in report.results if r.outcome in DECIDED_OUTCOMES}
        for i, cid in enumerate(CONSTRAINT_IDS):
            if cid in decided_ids:
                q_matrix[i][i] = "1"
    outcome = host.lggr_soundness(d_matrix, q_matrix)
    if not outcome.is_ok:
        refusal = outcome.unwrap_err()
        raise StructureBenchError("LGGR_SOUNDNESS_FAILED", f"lggr_soundness FFI refused: {refusal}")
    raw_result = outcome.unwrap()["result"]
    witness = tuple(raw_result["witness"]) if raw_result.get("witness") is not None else None
    return GateIncidenceAuditReport(
        sound=bool(raw_result["sound"]),
        d_rank=int(raw_result["d_rank"]),
        qd_rank=int(raw_result["qd_rank"]),
        witness=witness,
        authority_effect=str(raw_result.get("authority_effect", "None")),
    )


def evaluate_bundle(bundle_dir: Path | str) -> StructureBenchReport:
    from .structure_bench_evaluator import StructureBenchEvaluator

    return StructureBenchEvaluator(bundle_dir).evaluate()


_EXPORTS = [
    "ACT_HEADERS",
    "BIJECTION_KEYS",
    "BUNDLE_FILES",
    "DDC_TAPE",
    "CONSTRAINT_IDS",
    "GATE_INCIDENCE",
    "GateIncidenceAuditReport",
    "HASHED_FILES",
    "LEGACY_DDA_TAPE",
    "TRUNCATION_MARKERS",
    "VALID_TERMINAL_VERDICTS",
    "ConstraintOutcome",
    "ConstraintResult",
    "StructureBenchError",
    "StructureBenchEvaluator",
    "StructureBenchReport",
    "audit_gate_incidence",
    "build_gate_incidence_matrix",
    "evaluate_bundle",
]

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .gate_incidence_audit_report import GateIncidenceAuditReport
    from .structure_bench_report import StructureBenchReport
