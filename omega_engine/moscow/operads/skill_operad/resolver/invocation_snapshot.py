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
class InvocationSnapshot:
    """Complete immutable JSON observation of an actually executed occurrence.

    Native validation covers the structural term. These args, result and input
    digest are measured by the invoking host; they are not native evaluation of
    external/PFP effects. Digests use this module's named compact JSON profile.
    """

    ordinal: int
    op_id: str
    args_json: str
    output_json: str
    operation_json: str
    execution_json: str
    inventory_digest: str
    wire_digest: str
    input_digest: str
    root_inputs: tuple[str, ...]
    root_output: str
    input_order: tuple[int, ...] | None = None
    native_term_id: str | None = None

    def __post_init__(self):
        if type(self.ordinal) is not int or self.ordinal < 0:
            raise TypeError("occurrence ordinal must be a nonnegative integer")
        _require_text(self.op_id)
        _require_profile(self.root_inputs, self.root_output)
        for value in (self.inventory_digest, self.wire_digest, self.input_digest):
            _require_digest(value)
        args = _require_canonical_json(self.args_json, list)
        _require_canonical_json(self.output_json)
        operation = _require_canonical_json(self.operation_json, dict)
        _require_canonical_json(self.execution_json, dict)
        if operation.get("op_id") != self.op_id or len(args) != len(operation.get("inputs", ())):
            raise ValueError("snapshot operation/argument binding differs")
        if self.input_order is not None and (
            type(self.input_order) is not tuple
            or any((type(index) is not int for index in self.input_order))
            or sorted(self.input_order) != list(range(len(self.root_inputs)))
        ):
            raise TypeError("snapshot input order must be an exact bijection")
        if self.native_term_id is not None:
            _require_text(self.native_term_id)

    def to_json(self) -> dict:
        self.__post_init__()
        return {"schema": "omega.oewas.invocation-snapshot.v1", **asdict(self)}

    def digest(self) -> str:
        return digest(self.to_json())
