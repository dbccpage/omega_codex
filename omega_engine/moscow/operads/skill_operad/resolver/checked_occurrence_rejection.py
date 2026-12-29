from __future__ import annotations

import argparse
import hashlib
import inspect
import json
import sys
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any
from omega_engine.moscow.operads.skill_operad.domain.planar import ArityMismatch, ColorMismatch
from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import (
    INVENTORY_PATH,
    AntiOpSpec,
    OpInventory,
    OpSpec,
    Wire,
    load_inventory,
    wire_term,
)
from .resolver_support import (
    DEFAULT_MAX_OPS,
    Detector,
    Executor,
    INTERPRETER_VERSION,
    RECEIPT_SCHEMA,
    _canonical_json,
    _occurrence_binding,
    _parse_input,
    _require_canonical_json,
    _require_digest,
    _require_profile,
    _require_text,
    _wire_leaves,
    _wire_ops,
    all_anti_ops,
    all_ops,
    compose,
    digest,
    execute_step,
    main,
    wire_json,
)


@dataclass(frozen=True)
class CheckedOccurrenceRejection:
    """Host callback decision; data alone never selects or executes a checker."""

    invocation_digest: str
    gate_id: str
    finding_code: str
    evidence_digest: str
    scope_json: str

    def __post_init__(self):
        _require_digest(self.invocation_digest)
        _require_digest(self.evidence_digest)
        _require_text(self.gate_id)
        _require_text(self.finding_code)
        _require_canonical_json(self.scope_json, dict)
