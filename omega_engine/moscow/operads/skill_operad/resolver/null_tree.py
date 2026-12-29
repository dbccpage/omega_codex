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
from .checked_occurrence_rejection import CheckedOccurrenceRejection
from .invocation_snapshot import InvocationSnapshot


@dataclass(frozen=True)
class NullTree:
    """Stopped root profile with retained checked occurrence evidence, not proof."""

    root_inputs: tuple[str, ...]
    root_output: str
    invocations: tuple[InvocationSnapshot, ...]
    rejected_occurrences: tuple[CheckedOccurrenceRejection, ...]

    def __post_init__(self):
        from .checked_occurrence_rejection import CheckedOccurrenceRejection
        from .invocation_snapshot import InvocationSnapshot

        _require_profile(self.root_inputs, self.root_output)
        if (
            type(self.invocations) is not tuple
            or type(self.rejected_occurrences) is not tuple
            or (not self.invocations)
            or (len(self.invocations) != len(self.rejected_occurrences))
        ):
            raise TypeError("bottom requires paired actual snapshots and checked decisions")
        if len(
            {item.ordinal for item in self.invocations if type(item) is InvocationSnapshot}
        ) != len(self.invocations):
            raise ValueError("bottom occurrence ordinals must be unique")
        for snapshot, rejection in zip(self.invocations, self.rejected_occurrences):
            if (
                type(snapshot) is not InvocationSnapshot
                or type(rejection) is not CheckedOccurrenceRejection
            ):
                raise TypeError("bottom requires the checked immutable contracts")
            rejection.__post_init__()
            if (
                snapshot.root_inputs != self.root_inputs
                or snapshot.root_output != self.root_output
                or rejection.invocation_digest != snapshot.digest()
            ):
                raise ValueError("bottom occurrence/profile binding differs")

    def to_json(self) -> dict:
        self.__post_init__()
        return {
            "schema": "omega.oewas.null-tree.v1",
            "root_inputs": list(self.root_inputs),
            "root_output": self.root_output,
            "invocations": [item.to_json() for item in self.invocations],
            "rejected_occurrences": [asdict(item) for item in self.rejected_occurrences],
        }
