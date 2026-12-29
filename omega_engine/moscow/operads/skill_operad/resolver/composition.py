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
class Composition:
    wire: Wire | str
    goal: str
    ops: tuple[str, ...]
    leaves: tuple[str, ...]
    unused_inputs: tuple[str, ...]
    anti_ops: tuple[str, ...]
    alternatives: int

    def to_json(self) -> dict[str, object]:
        return {
            "status": "COMPOSED",
            "goal": self.goal,
            "wire": wire_json(self.wire),
            "ops": list(self.ops),
            "leaves": list(self.leaves),
            "unused_inputs": list(self.unused_inputs),
            "anti_ops": list(self.anti_ops),
            "alternatives": self.alternatives,
        }
