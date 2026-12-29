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


class ConstraintOutcome(str, Enum):
    """Four outcomes; only `SATISFIED` and `VIOLATED` are decisions.

    `UNVERIFIABLE` means the evaluator could not reach the evidence -- a field
    the constraint reads does not exist in the artifact schema, or an artifact
    it reads is absent or unparseable. It is not a pass. Collapsing it into
    `SATISFIED` would report a clean bundle for a constraint nothing checked;
    collapsing it into `VIOLATED` would blame a bundle for a gap in the schema
    it was written against.

    `NOT_APPLICABLE` means the constraint was evaluated only far enough to see
    that it would hold vacuously: its antecedent is false (the verdict is not
    `PASS_TO_MASTER`) or its subject is empty (no actions). It is not a pass
    either, and it is not counted as decided.
    """

    SATISFIED = "SATISFIED"
    VIOLATED = "VIOLATED"
    UNVERIFIABLE = "UNVERIFIABLE"
    NOT_APPLICABLE = "NOT_APPLICABLE"
