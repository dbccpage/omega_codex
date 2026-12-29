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


@dataclass(frozen=True, slots=True)
class GateIncidenceAuditReport:
    """Outcome of exact linear gate-incidence audit calling native lggr_soundness."""

    sound: bool
    d_rank: int
    qd_rank: int
    witness: tuple[str, ...] | None
    authority_effect: str = "None"
