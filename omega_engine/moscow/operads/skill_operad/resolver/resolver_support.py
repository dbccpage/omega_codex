"""OEWAS resolver: compose a typed op tree in Rust, run a wiring through host executors.

AuthorityEffect: None. A receipt records what ran; it grants nothing.
"""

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

RECEIPT_SCHEMA = "omega.oewas.run_receipt.v2"
INTERPRETER_VERSION = "omega.oewas.python-oracle.v2"
DEFAULT_MAX_OPS = 4
Executor = Callable[..., object]
Detector = Callable[[Any], bool]


def wire_json(node: Wire | str) -> object:
    if isinstance(node, str):
        return node
    return {"op": node.op, "args": [wire_json(arg) for arg in node.args]}


def all_ops(inventory: OpInventory) -> dict[str, OpSpec]:
    return {op.op_id: op for skill in inventory.skills for op in skill.ops}


def all_anti_ops(inventory: OpInventory) -> tuple[AntiOpSpec, ...]:
    return tuple((anti for skill in inventory.skills for anti in skill.anti_ops))


def _wire_ops(node: Wire | str) -> list[str]:
    if isinstance(node, str):
        return []
    return [node.op] + [op for arg in node.args for op in _wire_ops(arg)]


def _wire_leaves(node: Wire | str) -> list[str]:
    if isinstance(node, str):
        return [node]
    return [leaf for arg in node.args for leaf in _wire_leaves(arg)]


COMPOSE_ACTION = "operad_compose"


def _wire_from_json(node: object) -> Wire | str:
    if isinstance(node, str):
        return node
    if not isinstance(node, dict) or set(node) != {"op", "args"}:
        raise ValueError("native wire must be a port or {op, args}")
    return Wire(op=node["op"], args=tuple(_wire_from_json(arg) for arg in node["args"]))


def compose(
    inventory: OpInventory,
    inputs: list[str],
    goal: str,
    *,
    max_ops: int = DEFAULT_MAX_OPS,
    bound_only: bool = False,
    host: Any | None = None,
) -> Composition | Refusal:
    """Return the smallest typed tree from ``inputs`` to ``goal``, or a typed refusal.

    The search runs in Rust (``omega_operads::compose``, host action ``operad_compose``).
    Smallest means fewest ops; ties go to the tree whose JSON sorts first. A tree uses each
    input at most once. A host failure is the refusal ``NATIVE_COMPOSE_UNAVAILABLE``.
    """
    from .composition import Composition
    from .refusal import Refusal

    payload = {
        "inventory_json": json.dumps(
            inventory.model_dump(mode="json"), sort_keys=True, separators=(",", ":"),
            ensure_ascii=False,
        ),
        "inputs": list(inputs),
        "goal": goal,
        "max_ops": max_ops,
        "bound_only": bound_only,
    }
    try:
        if host is None:
            from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost

            host = RustSymbolGameHost()
        response = host.invoke_runtime(COMPOSE_ACTION, payload)
    except Exception as exc:  # the host could not be started at all
        return Refusal("NATIVE_COMPOSE_UNAVAILABLE", type(exc).__name__)
    envelope = getattr(response, "value", None)
    if not isinstance(envelope, Mapping):
        error = getattr(response, "error", response)
        return Refusal(getattr(error, "code", "NATIVE_COMPOSE_UNAVAILABLE"),
                       str(getattr(error, "message", error)))
    result = envelope.get("result")
    if not envelope.get("success") or not isinstance(result, Mapping):
        return Refusal("NATIVE_COMPOSE_UNAVAILABLE", str(envelope.get("error")))
    if result.get("status") == "REFUSED":
        return Refusal(result["code"], result["message"])
    try:
        return Composition(
            wire=_wire_from_json(result["wire"]),
            goal=result["goal"],
            ops=tuple(result["ops"]),
            leaves=tuple(result["leaves"]),
            unused_inputs=tuple(result["unused_inputs"]),
            anti_ops=tuple(result["anti_ops"]),
            alternatives=result["alternatives"],
        )
    except (KeyError, TypeError, ValueError) as exc:
        return Refusal("NATIVE_COMPOSE_UNAVAILABLE", f"unreadable answer: {exc}")


def digest(value: object) -> str:
    payload = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _require_text(value):
    if type(value) is not str or not value.strip():
        raise TypeError("nonempty literal text required")


def _require_digest(value):
    if (
        type(value) is not str
        or len(value) != 64
        or any((c not in "0123456789abcdef" for c in value))
    ):
        raise TypeError("lowercase SHA256 hex required")


def _require_profile(inputs, output):
    if type(inputs) is not tuple:
        raise TypeError("ordered profile must be an immutable tuple")
    for port in (*inputs, output):
        _require_text(port)


def _canonical_json(value):
    text = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    )
    text.encode("utf-8")
    return text


def _require_canonical_json(text, expected=None):
    if type(text) is not str:
        raise TypeError("canonical JSON text required")

    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate JSON key")
            result[key] = value
        return result

    value = json.loads(text, object_pairs_hook=unique)
    if expected is not None and type(value) is not expected or _canonical_json(value) != text:
        raise ValueError("canonical JSON value differs")
    return value


def _occurrence_binding(
    inventory_digest, input_digest, wire, input_order, root_inputs, root_output, native_term_id=None
):
    return {
        "inventory_digest": inventory_digest,
        "input_digest": input_digest,
        "wire_digest": digest({"wire": wire_json(wire), "input_order": input_order}),
        "input_order": input_order,
        "root_inputs": tuple(root_inputs),
        "root_output": root_output,
        "native_term_id": native_term_id,
    }


def execute_step(
    op_id,
    op,
    args,
    guards,
    executors,
    detectors,
    steps,
    cleared,
    guard_events,
    *,
    occurrence_checker=None,
    occurrence_binding=None,
    model_occurrence=None,
):
    from .checked_occurrence_rejection import CheckedOccurrenceRejection
    from .execution_result import ExecutionResult
    from .invocation_snapshot import InvocationSnapshot
    from .null_tree import NullTree
    from .refusal import Refusal
    from .step import Step
    from ._stop import _Stop

    if occurrence_checker is not None and (
        not callable(occurrence_checker) or type(occurrence_binding) is not dict
    ):
        raise _Stop(
            Refusal("OCCURRENCE_CHECK_INVALID", "host callback and invocation binding required")
        )
    for anti in guards:
        try:
            fired = detectors[anti.op_id](args[anti.slot])
            if type(fired) is not bool:
                raise TypeError("detector must return bool")
        except Exception as exc:
            state = getattr(exc, "code", type(exc).__name__)
            guard_events.append(
                {"guard": anti.op_id, "state": state, "subject_digest": digest(args[anti.slot])}
            )
            code = (
                "DETECTOR_UNAVAILABLE"
                if state
                in {
                    "NOT_EXTERNALLY_ADMITTED",
                    "HOST_HEALTH_UNAVAILABLE",
                    "HOST_HEALTH_UNHEALTHY",
                    "HOST_HEALTH_UNVERIFIED",
                }
                else "DETECTOR_FAILED"
            )
            raise _Stop(Refusal(code, f"{anti.op_id}: {state}")) from exc
        activation = getattr(detectors[anti.op_id], "last_activation", None)
        event = {
            "guard": anti.op_id,
            "state": "FIRED" if fired else "CLEAR",
            "subject_digest": digest(args[anti.slot]),
        }
        if activation is not None:
            event["activation"] = (
                asdict(activation) if hasattr(activation, "__dataclass_fields__") else activation
            )
            if isinstance(activation, dict) and "state" in activation:
                event["state"] = activation["state"]
        guard_events.append(event)
        if fired:
            raise _Stop(Refusal(anti.refusal, f"{anti.op_id} fired on slot {anti.slot} of {op_id}"))
        if event["state"] == "CLEAR":
            cleared.append(anti.op_id)
    if occurrence_checker is not None:
        try:
            invocation_args_json = _canonical_json(args)
            invocation_operation_json = _canonical_json(op.model_dump(mode="json"))
            _require_canonical_json(invocation_args_json, list)
            _require_canonical_json(invocation_operation_json, dict)
        except (TypeError, ValueError) as exc:
            raise _Stop(
                Refusal(
                    "OCCURRENCE_CHECK_INVALID", f"invalid invocation input: {type(exc).__name__}"
                )
            ) from exc
    try:
        output = executors[op_id](*args)
    except Exception as exc:
        raise _Stop(Refusal("EXECUTOR_FAILED", f"{op_id}: {type(exc).__name__}")) from exc
    callback = executors[op_id]
    try:
        source = inspect.getsource(callback).encode("utf8")
    except (TypeError, OSError):
        try:
            source = inspect.getsource(type(callback)).encode("utf8")
        except (TypeError, OSError):
            source = repr(type(callback)).encode("utf8")
    execution = {
        "executor_source_digest": hashlib.sha256(source).hexdigest(),
        "cost_micro_usd": None,
    }
    if isinstance(output, ExecutionResult):
        details = asdict(output)
        output = details.pop("value")
        execution.update(details)
    if model_occurrence is not None:
        execution["native_model_occurrence"] = model_occurrence
    try:
        output_digest = digest(output)
    except (TypeError, ValueError) as exc:
        raise _Stop(Refusal("OUTPUT_NOT_JSON", f"{op_id} returned {exc}")) from exc
    steps.append(
        Step(
            op_id,
            op.output,
            output_digest,
            hashlib.sha256(invocation_args_json.encode("utf-8")).hexdigest()
            if occurrence_checker is not None
            else digest(args),
            hashlib.sha256(invocation_operation_json.encode("utf-8")).hexdigest()
            if occurrence_checker is not None
            else digest(op.model_dump(mode="json")),
            execution,
        )
    )
    if occurrence_checker is not None:
        try:
            snapshot = InvocationSnapshot(
                ordinal=len(steps) - 1,
                op_id=op_id,
                args_json=invocation_args_json,
                output_json=_canonical_json(output),
                operation_json=invocation_operation_json,
                execution_json=_canonical_json(execution),
                **occurrence_binding,
            )
            before_digest = snapshot.digest()
        except (TypeError, ValueError) as exc:
            raise _Stop(
                Refusal(
                    "OCCURRENCE_CHECK_INVALID",
                    f"invalid invocation observation: {type(exc).__name__}",
                )
            ) from exc
        try:
            decision = occurrence_checker(snapshot)
        except Exception as exc:
            raise _Stop(
                Refusal(
                    "OCCURRENCE_CHECK_UNAVAILABLE", f"host occurrence check: {type(exc).__name__}"
                )
            ) from exc
        try:
            if snapshot.digest() != before_digest:
                raise ValueError("checker mutated the invocation observation")
            if decision is not None:
                if type(decision) is not CheckedOccurrenceRejection:
                    raise TypeError("host checker must return a typed decision or None")
                decision.__post_init__()
                if decision.invocation_digest != before_digest:
                    raise ValueError("checker decision is for another occurrence")
                bottom = NullTree(
                    snapshot.root_inputs, snapshot.root_output, (snapshot,), (decision,)
                )
        except (TypeError, ValueError) as exc:
            raise _Stop(
                Refusal("OCCURRENCE_CHECK_INVALID", f"invalid host decision: {type(exc).__name__}")
            ) from exc
        if decision is not None:
            raise _Stop(
                Refusal(
                    "CHECKED_OCCURRENCE_REJECTED", f"{decision.gate_id}: {decision.finding_code}"
                ),
                bottom,
            )
    return output


def _parse_input(text: str) -> tuple[str, object]:
    port, sep, payload = text.partition("=")
    if not sep:
        raise argparse.ArgumentTypeError(f"{text!r} is not PORT=JSON")
    return (port, json.loads(payload))


def main(argv: list[str] | None = None) -> int:
    from .composition import Composition
    from .refusal import Refusal
    from .executors import HOST_DETECTORS, HOST_EXECUTORS

    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    sub = parser.add_subparsers(dest="command", required=True)
    comp = sub.add_parser("compose", help="find the smallest typed tree from inputs to a goal")
    comp.add_argument("--inputs", required=True, help="comma-separated input ports")
    comp.add_argument("--goal", required=True)
    comp.add_argument("--max-ops", type=int, default=DEFAULT_MAX_OPS)
    comp.add_argument("--bound-only", action="store_true", help="use only ops bound to code")
    go = sub.add_parser("run", help="run a skill's wiring through the host executors")
    go.add_argument("--skill", required=True)
    go.add_argument("--input", action="append", type=_parse_input, default=[])
    args = parser.parse_args(argv)
    inventory = load_inventory(args.repo_root / INVENTORY_PATH)
    if args.command == "compose":
        result = compose(
            inventory,
            [p for p in args.inputs.split(",") if p],
            args.goal,
            max_ops=args.max_ops,
            bound_only=args.bound_only,
        )
        print(json.dumps(result.to_json(), indent=2, sort_keys=True))
        return 0 if isinstance(result, Composition) else 1
    skill = next((s for s in inventory.skills if s.skill_id == args.skill), None)
    if skill is None:
        print(json.dumps(Refusal("UNKNOWN_SKILL", args.skill).to_json(), indent=2))
        return 1
    from .native_runtime import run_native

    receipt = run_native(inventory, skill.wiring, dict(args.input), HOST_EXECUTORS, HOST_DETECTORS)
    print(json.dumps(receipt.to_json(), indent=2, sort_keys=True, default=str))
    return 0 if receipt.completed else 1


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .checked_occurrence_rejection import CheckedOccurrenceRejection
    from .composition import Composition
    from .invocation_snapshot import InvocationSnapshot
    from .refusal import Refusal
    from .run_receipt import RunReceipt
