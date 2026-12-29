from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[5]))
    __package__ = "omega_engine.moscow.operads.skill_operad.resolver"
"OEWAS resolver: compose a typed op tree from inputs to a goal port, and run it.\n\n``compose`` asks the Rust host (``operad_compose``, ``omega_operads::compose``) for the smallest\nplanar tree of ops from the versioned op inventory (``skill_operad/yaml/op_inventory.yaml``) whose\nleaves are drawn from the given input ports and whose root is the goal port. It returns a\n``Composition`` or a typed ``Refusal`` (``UNKNOWN_PORT``, ``NO_ADMISSIBLE_PATH``).\n\nWirings run through ``native_runtime.run_native``: the Rust operad kernel checks the wiring and\nplans it, and host executors and detectors registered by op id run each step. The Python tree\ninterpreter that used to live here was a test-only oracle and has been removed.\n\nUsage::\n\n    python -m omega_engine.moscow.operads.skill_operad.resolver.resolver compose --inputs Paper,Code --goal Audit\n    python -m omega_engine.moscow.operads.skill_operad.resolver.resolver run \\\n        --skill techne-silent-failure-hunter --input 'Code=[\"path/to/file.py\"]'\n\nAuthorityEffect: None. A receipt records what ran; it grants nothing.\n"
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
from .resolver_support import RECEIPT_SCHEMA
from .resolver_support import INTERPRETER_VERSION
from .resolver_support import DEFAULT_MAX_OPS
from .resolver_support import Executor
from .resolver_support import Detector
from .refusal import Refusal
from .composition import Composition
from .execution_result import ExecutionResult
from .step import Step
from .invocation_snapshot import InvocationSnapshot
from .checked_occurrence_rejection import CheckedOccurrenceRejection
from .null_tree import NullTree
from .run_receipt import RunReceipt
from .resolver_support import wire_json
from .resolver_support import all_ops
from .resolver_support import all_anti_ops
from .resolver_support import _wire_ops
from .resolver_support import _wire_leaves
from .resolver_support import compose
from .resolver_support import digest
from .resolver_support import _require_text
from .resolver_support import _require_digest
from .resolver_support import _require_profile
from .resolver_support import _canonical_json
from .resolver_support import _require_canonical_json
from .resolver_support import _occurrence_binding
from ._stop import _Stop
from .resolver_support import execute_step
from .resolver_support import _parse_input
from .resolver_support import main

if __name__ == "__main__":
    sys.exit(main())
