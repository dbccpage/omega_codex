"""Persist bounded intergate telemetry through the existing native custody writer.

Diagnostic PASS/BLOCKED/DIVERTED records never authorize a bout. AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Refusal, Result
from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
from omega_engine_woland.domain.native import NativeOperationPort
from omega_engine_woland.use_cases.skill_run_persistence import persist_skill_run

_LOCUS = "omega_engine_woland.use_cases.intergate_transition"


def _json_value(value: Any, depth: int = 0) -> None:
    if depth > 64:
        raise ValueError("Diagnostic input exceeds JSON nesting bound")
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise ValueError("JSON object keys must be exact strings")
            _json_value(item, depth + 1)
    elif type(value) is list:
        for item in value:
            _json_value(item, depth + 1)
    elif value is not None and type(value) not in (str, int, float, bool):
        raise ValueError("Diagnostic input must contain JSON values only")


def _encoded(value: Any) -> bytes:
    # Named Python sorted-key JSON profile; no RFC-8785/JCS claim.
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")


def _capture(intergate_id: str, payload: dict, history_edges: tuple[str, ...]):
    if type(intergate_id) is not str or type(payload) is not dict:
        raise ValueError("Intergate ID and payload must be a string and exact object")
    if type(history_edges) not in (tuple, list) or any(type(edge) is not str for edge in history_edges):
        raise ValueError("History must contain exact edge strings")
    value = {"intergate_id": intergate_id, "payload": payload, "history_edges": list(history_edges)}
    _json_value(value)
    raw = _encoded(value)
    if len(raw) > 65536:
        raise ValueError("Diagnostic input exceeds 65536 UTF-8 bytes")
    return json.loads(raw)


def persist_intergate_transition(
    output_dir: Path, *, task_key: str, intergate_id: str,
    payload: dict, history_edges: tuple[str, ...] = (),
    evaluator: IntergateEvaluator | None = None,
    native_support: NativeOperationPort,
) -> Result[Path, Refusal]:
    """Capture supplied telemetry, evaluate the diagnostic and persist OPEN_RESIDUAL.

    This explicit use case performs no seat dispatch, budget reset, gate admission
    or automatic per-act composition. Supplied metrics are retained observations,
    not independently measured scientific evidence. Missing metrics remain blocked.
    """
    try:
        captured = _capture(intergate_id, payload, history_edges)
        evaluator = evaluator if evaluator is not None else IntergateEvaluator(native_support=native_support)
        captured["specification_sha256"] = evaluator.specification_digests()
        diagnostic = evaluator.evaluate_transition(
            captured["intergate_id"], captured["payload"], captured["history_edges"]
        )
        if evaluator.last_native_result is not None:
            captured["native_intergate_result"] = evaluator.last_native_result
        binding_digest = hashlib.sha256(_encoded(captured)).hexdigest()
    except (OSError, TypeError, ValueError, RecursionError) as exc:
        return Err(Refusal("INTERGATE_DIAGNOSTIC_INVALID", str(exc), _LOCUS))
    novella = """# Woland bounded intergate diagnostic

AuthorityEffect: None. Terminal: OPEN_RESIDUAL.

## Scene 1 — Capture and evaluate

The existing evaluator checks the captured telemetry and prior edge sequence.
The summary binds the exact JSON input profile and captured specification hashes.

## Scene 2 — Retain the boundary

What it supports: one persisted diagnostic over supplied finite observations.
What it does not support: native authorization, independently measured metrics or a theorem.
Narrowest defensible claim: the captured input has a reproducible diagnostic record.
Next test needed: compose trusted checker and per-act policy evidence through their owners.
"""
    return persist_skill_run(
        output_dir, task_key=task_key, objective="Record a bounded intergate diagnostic",
        verdict="OPEN_RESIDUAL", source="woland_skill", novella_md=novella,
        created_utc=datetime.now(timezone.utc).isoformat(),
        dda_steps=(
            {"act": "Scene 1", "actor": "Hella", "letter": "D", "action": "Capture JSON input and evaluate diagnostic"},
            {"act": "Scene 2", "actor": "Woland", "letter": "T", "action": "Retain OPEN_RESIDUAL without authority"},
        ),
        summary={
            "intergate_input": captured, "intergate_input_sha256": binding_digest,
            "canonicalization_profile": "python-sorted-json-utf8-v1",
            "intergate_diagnostic": asdict(diagnostic), "can_authorize": False,
            "provider_calls": 0, "automatic_native_composition": False,
        },
        native_support=native_support,
    )
