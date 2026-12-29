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
from .null_tree import NullTree
from .refusal import Refusal
from .step import Step


@dataclass(frozen=True)
class RunReceipt:
    wire: Wire | str
    steps: tuple[Step, ...]
    output: object = None
    refusal: Refusal | None = None
    anti_ops_cleared: tuple[str, ...] = field(default=())
    input_digest: str = ""
    inventory_digest: str = ""
    interpreter_version: str = INTERPRETER_VERSION
    native_term_id: str | None = None
    native_plan_digest: str | None = None
    guard_events: tuple[dict, ...] = ()
    input_order: tuple[int, ...] | None = None
    null_tree: NullTree | None = None
    model_binding_json: str | None = None

    def __post_init__(self):
        from .null_tree import NullTree

        if self.model_binding_json is not None:
            from omega_engine.moscow.operads.contracts.operad_realization_v1 import NativeModelBinding

            NativeModelBinding(self.model_binding_json).verify_receipt(self)
        if self.null_tree is not None:
            if (
                type(self.null_tree) is not NullTree
                or self.refusal is None
                or self.refusal.code != "CHECKED_OCCURRENCE_REJECTED"
                or (self.output is not None)
            ):
                raise ValueError("checked bottom requires a stopped receipt with no returned value")
            self.null_tree.__post_init__()
            for snapshot in self.null_tree.invocations:
                if (
                    snapshot.inventory_digest != self.inventory_digest
                    or snapshot.input_digest != self.input_digest
                    or snapshot.input_order != self.input_order
                    or (snapshot.native_term_id != self.native_term_id)
                    or (
                        snapshot.wire_digest
                        != digest({"wire": wire_json(self.wire), "input_order": self.input_order})
                    )
                    or (snapshot.ordinal >= len(self.steps))
                ):
                    raise ValueError("bottom must bind this exact run and recorded occurrence")
                step = self.steps[snapshot.ordinal]
                if (
                    step.op_id != snapshot.op_id
                    or step.input_digest != digest(json.loads(snapshot.args_json))
                    or step.output_digest != digest(json.loads(snapshot.output_json))
                    or (step.operation_digest != digest(json.loads(snapshot.operation_json)))
                    or (_canonical_json(step.execution) != snapshot.execution_json)
                ):
                    raise ValueError("bottom must retain the exact executed step")

    @property
    def completed(self) -> bool:
        return self.refusal is None

    def to_json(self) -> dict[str, object]:
        self.__post_init__()
        return {
            "schema": "omega.oewas.run_receipt.v5"
            if self.model_binding_json is not None
            else "omega.oewas.run_receipt.v4"
            if self.null_tree is not None
            else RECEIPT_SCHEMA
            if self.input_order is None
            else "omega.oewas.run_receipt.v3",
            **(
                {}
                if self.model_binding_json is None
                else {"native_model": json.loads(self.model_binding_json)}
            ),
            **({} if self.null_tree is None else {"null_tree": self.null_tree.to_json()}),
            **({} if self.input_order is None else {"input_order": list(self.input_order)}),
            "guard_events": list(self.guard_events),
            "authority_effect": "None",
            "status": "COMPLETED" if self.completed else "REFUSED",
            "wire": wire_json(self.wire),
            "steps": [dict(asdict(s), op=s.op_id) for s in self.steps],
            "input_digest": self.input_digest,
            "inventory_digest": self.inventory_digest,
            "interpreter_version": self.interpreter_version,
            "native_term_id": self.native_term_id,
            "native_plan_digest": self.native_plan_digest,
            "anti_ops_cleared": list(self.anti_ops_cleared),
            "refusal": self.refusal.to_json() if self.refusal else None,
            "output": self.output if self.completed else None,
        }
