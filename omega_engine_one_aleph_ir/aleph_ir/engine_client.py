"""Thin versioned subprocess client for the `aleph-ir` Rust engine.

AuthorityEffect: None.

No mathematical algorithms live here. Calls the compiled `aleph-ir` binary
and decodes its `aleph_ir.engine_result/v1` JSON envelope into typed records,
keeping mathematical outcomes (`accepted`, `obstructed`, `refused`,
`unresolved`, `budget_exhausted`) distinct from infrastructure errors.
"""
from __future__ import annotations

import json
import os
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ENGINE_RESULT_SCHEMA = "aleph_ir.engine_result/v1"
EXPECTED_EXIT_CODES = {
    "accepted": 0,
    "obstructed": 10,
    "refused": 11,
    "unresolved": 12,
    "budget_exhausted": 13,
}


class EngineClientError(RuntimeError):
    """Infrastructure failure invoking or decoding the Rust engine."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}" if detail else code)


@dataclass(frozen=True)
class EngineResponse:
    schema: str
    authority_effect: str
    outcome: str
    payload: dict[str, Any]
    exit_code: int


def locate_engine_binary(explicit: Path | str | None = None) -> Path:
    """Locate the compiled `aleph-ir` executable; never falls back to Python."""
    if explicit is not None:
        candidate = Path(explicit)
        if candidate.is_file():
            return candidate
        raise EngineClientError("missing-binary", str(candidate))
    env_bin = os.environ.get("ALEPH_IR_BIN")
    if env_bin:
        candidate = Path(env_bin)
        if candidate.is_file():
            return candidate
        raise EngineClientError("missing-binary", str(candidate))
    repo_root = Path(__file__).resolve().parents[2]
    exe = "aleph-ir.exe" if os.name == "nt" else "aleph-ir"
    for profile in ("release", "debug"):
        candidate = repo_root / "src" / "aleph" / "ir" / "target" / profile / exe
        if candidate.is_file():
            return candidate
    raise EngineClientError(
        "missing-binary",
        "compiled aleph-ir binary not found; build src/aleph/ir first",
    )


def _invoke(args: list[str], *, binary: Path | str | None = None,
            stdin_bytes: bytes | None = None,
            timeout_s: float = 120.0) -> EngineResponse:
    exe = locate_engine_binary(binary)
    proc = subprocess.run(
        [str(exe), *args],
        input=stdin_bytes,
        capture_output=True,
        timeout=timeout_s,
    )
    raw = proc.stdout.decode("utf-8", errors="replace").strip()
    if not raw:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise EngineClientError("empty-stdout", err[:500])
    try:
        envelope = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise EngineClientError("invalid-json", str(exc)) from exc
    if not isinstance(envelope, dict):
        raise EngineClientError("invalid-envelope", "response is not an object")
    if envelope.get("schema") != ENGINE_RESULT_SCHEMA:
        raise EngineClientError(
            "schema-mismatch",
            f"expected {ENGINE_RESULT_SCHEMA}, got {envelope.get('schema')!r}",
        )
    if "error" in envelope:
        err = envelope["error"] or {}
        raise EngineClientError(
            str(err.get("code") or "engine-error"),
            str(err.get("detail") or ""),
        )
    outcome = envelope.get("outcome")
    if outcome not in EXPECTED_EXIT_CODES:
        raise EngineClientError("unknown-outcome", repr(outcome))
    if proc.returncode != EXPECTED_EXIT_CODES[outcome]:
        raise EngineClientError(
            "exit-code-mismatch",
            f"outcome {outcome!r} returned exit {proc.returncode}",
        )
    payload = envelope.get("payload")
    if not isinstance(payload, dict):
        raise EngineClientError("invalid-payload", f"expected dict, got {type(payload).__name__}")
    return EngineResponse(
        schema=envelope["schema"],
        authority_effect=str(envelope.get("authority_effect") or ""),
        outcome=outcome,
        payload=payload,
        exit_code=proc.returncode,
    )


def dag_stats(path: Path | str | None = None, *,
              jsonl_bytes: bytes | None = None,
              max_nodes: int | None = None,
              max_decls: int | None = None,
              check_view_injective: bool = False,
              emit_node_keys: bool = False,
              binary: Path | str | None = None,
              timeout_s: float = 120.0) -> EngineResponse:
    """Run Rust `aleph-ir dag-stats` on a JSONL path or in-memory bytes."""
    if (path is None) == (jsonl_bytes is None):
        raise ValueError("supply exactly one of path or jsonl_bytes")
    args = ["dag-stats"]
    if max_nodes is not None:
        args.extend(["--max-nodes", str(max_nodes)])
    if max_decls is not None:
        args.extend(["--max-decls", str(max_decls)])
    if check_view_injective:
        args.append("--check-view-injective")
    if emit_node_keys:
        args.append("--emit-node-keys")
    args.append("-" if path is None else str(path))
    return _invoke(args, binary=binary, stdin_bytes=jsonl_bytes, timeout_s=timeout_s)


def component_witness(*, binary: Path | str | None = None,
                      timeout_s: float = 30.0) -> EngineResponse:
    """Run Rust `aleph-ir component-witness`."""
    return _invoke(["component-witness"], binary=binary, timeout_s=timeout_s)

