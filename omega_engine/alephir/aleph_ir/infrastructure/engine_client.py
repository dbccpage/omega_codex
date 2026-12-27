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
    payload: dict[str, Any] | list[Any]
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
    repo_root = Path(__file__).resolve().parents[4]
    exe = "aleph-ir.exe" if os.name == "nt" else "aleph-ir"
    for profile in ("release", "debug"):
        candidate = repo_root / "src" / "alephir" / "target" / profile / exe
        if candidate.is_file():
            return candidate
    raise EngineClientError(
        "missing-binary",
        "compiled aleph-ir binary not found; build src/alephir first",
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
    if not isinstance(payload, (dict, list)):
        raise EngineClientError(
            "invalid-payload",
            f"expected dict or list, got {type(payload).__name__}",
        )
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
              max_input_bytes: int | None = None,
              max_record_bytes: int | None = None,
              max_expr_visits: int | None = None,
              max_expr_depth: int | None = None,
              max_scalar_bytes: int | None = None,
              max_output_bytes: int | None = None,
              max_time_ms: int | None = None,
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
    if max_input_bytes is not None:
        args.extend(["--max-input-bytes", str(max_input_bytes)])
    if max_record_bytes is not None:
        args.extend(["--max-record-bytes", str(max_record_bytes)])
    if max_expr_visits is not None:
        args.extend(["--max-expr-visits", str(max_expr_visits)])
    if max_expr_depth is not None:
        args.extend(["--max-expr-depth", str(max_expr_depth)])
    if max_scalar_bytes is not None:
        args.extend(["--max-scalar-bytes", str(max_scalar_bytes)])
    if max_output_bytes is not None:
        args.extend(["--max-output-bytes", str(max_output_bytes)])
    if max_time_ms is not None:
        args.extend(["--max-time-ms", str(max_time_ms)])
    if check_view_injective:
        args.append("--check-view-injective")
    if emit_node_keys:
        args.append("--emit-node-keys")
    args.append("-" if path is None else str(path))
    return _invoke(args, binary=binary, stdin_bytes=jsonl_bytes, timeout_s=timeout_s)


def verify_witness(input_path: Path | str, witness_path: Path | str, *,
                   max_record_bytes: int | None = None,
                   binary: Path | str | None = None,
                   timeout_s: float = 120.0) -> EngineResponse:
    """Independently replay a structural fiber-collision witness via Rust."""
    args = ["verify-witness", "--input", str(input_path), "--witness", str(witness_path)]
    if max_record_bytes is not None:
        args.extend(["--max-record-bytes", str(max_record_bytes)])
    return _invoke(args, binary=binary, timeout_s=timeout_s)


def ingest(db_path: Path | str, input_path: Path | str | None = None, *,
           jsonl_bytes: bytes | None = None,
           compiler: str = "",
           exporter: str = "ExportIR",
           proof_body_policy: str = "omitted",
           package: str = "",
           source_sha256: str = "",
           owner: str = "",
           batch_size: int = 25,
           resume: bool = True,
           max_decls: int | None = None,
           max_record_bytes: int | None = None,
           max_input_bytes: int | None = None,
           max_nodes: int | None = None,
           max_time_ms: int | None = None,
           binary: Path | str | None = None,
           timeout_s: float = 300.0) -> EngineResponse:
    """Persist ExportIR JSONL into SQLite via the Rust engine."""
    if (input_path is None) == (jsonl_bytes is None):
        raise ValueError("supply exactly one of input_path or jsonl_bytes")
    args = [
        "ingest", "--db", str(db_path),
        "--input", "-" if input_path is None else str(input_path),
        "--exporter", exporter,
        "--proof-body-policy", proof_body_policy,
        "--batch-size", str(batch_size),
    ]
    if compiler:
        args.extend(["--compiler", compiler])
    if package:
        args.extend(["--package", package])
    if source_sha256:
        args.extend(["--source-sha256", source_sha256])
    if owner:
        args.extend(["--owner", owner])
    if not resume:
        args.append("--no-resume")
    if max_decls is not None:
        args.extend(["--max-decls", str(max_decls)])
    if max_record_bytes is not None:
        args.extend(["--max-record-bytes", str(max_record_bytes)])
    if max_input_bytes is not None:
        args.extend(["--max-input-bytes", str(max_input_bytes)])
    if max_nodes is not None:
        args.extend(["--max-nodes", str(max_nodes)])
    if max_time_ms is not None:
        args.extend(["--max-time-ms", str(max_time_ms)])
    return _invoke(args, binary=binary, stdin_bytes=jsonl_bytes, timeout_s=timeout_s)


def query(db_path: Path | str, *,
          name: str | None = None,
          module: str | None = None,
          contains: str | None = None,
          exact_key: str | None = None,
          type_key: str | None = None,
          kind: str | None = None,
          limit: int = 50,
          binary: Path | str | None = None,
          timeout_s: float = 30.0) -> EngineResponse:
    """Exact bounded retrieval over active declarations in SQLite."""
    args = ["query", "--db", str(db_path), "--limit", str(limit)]
    if name is not None:
        args.extend(["--name", name])
    if module is not None:
        args.extend(["--module", module])
    if contains is not None:
        args.extend(["--contains", contains])
    if exact_key is not None:
        args.extend(["--exact-key", exact_key])
    if type_key is not None:
        args.extend(["--type-key", type_key])
    if kind is not None:
        args.extend(["--kind", kind])
    return _invoke(args, binary=binary, timeout_s=timeout_s)


def inspect_declaration(db_path: Path | str, *,
                        decl_id: int | None = None,
                        name: str | None = None,
                        module: str | None = None,
                        binary: Path | str | None = None,
                        timeout_s: float = 30.0) -> EngineResponse:
    """Inspect one declaration and verify DAG round-trip reconstruction."""
    args = ["inspect", "--db", str(db_path)]
    if decl_id is not None:
        args.extend(["--id", str(decl_id)])
    if name is not None:
        args.extend(["--name", name])
    if module is not None:
        args.extend(["--module", module])
    return _invoke(args, binary=binary, timeout_s=timeout_s)


def analyze_families(db_path: Path | str, *,
                     min_cluster: int = 2,
                     limit: int = 50,
                     binary: Path | str | None = None,
                     timeout_s: float = 60.0) -> EngineResponse:
    """Analyze structural clusters, conclusion-head coverage, coercion depth, and dep hubs."""
    args = [
        "analyze-families",
        "--db", str(db_path),
        "--min-cluster", str(min_cluster),
        "--limit", str(limit),
    ]
    return _invoke(args, binary=binary, timeout_s=timeout_s)


def backfill(db_path: Path | str, *,
             binary: Path | str | None = None,
             timeout_s: float = 120.0) -> EngineResponse:
    """Idempotently ensure and backfill `decl_dep` and `decl_structural_sig` tables."""
    return _invoke(["backfill", "--db", str(db_path)], binary=binary, timeout_s=timeout_s)


def query_deps(db_path: Path | str, name: str, *,
               direction: str = "forward",
               depth: int = 2,
               max_nodes: int = 500,
               package: str | None = None,
               toolchain: str | None = None,
               decl_id: int | None = None,
               binary: Path | str | None = None,
               timeout_s: float = 30.0) -> EngineResponse:
    """Bounded environment-qualified forward or reverse dependency traversal over `decl_dep`."""
    args = [
        "deps",
        "--db", str(db_path),
        "--name", name,
        "--direction", direction,
        "--depth", str(depth),
        "--max-nodes", str(max_nodes),
    ]
    if package is not None:
        args.extend(["--package", package])
    if toolchain is not None:
        args.extend(["--toolchain", toolchain])
    if decl_id is not None:
        args.extend(["--decl-id", str(decl_id)])
    return _invoke(args, binary=binary, timeout_s=timeout_s)


def component_witness(*, binary: Path | str | None = None,
                      timeout_s: float = 30.0) -> EngineResponse:
    """Run Rust `aleph-ir component-witness`."""
    return _invoke(["component-witness"], binary=binary, timeout_s=timeout_s)


def run_checked(
    args: list[str],
    *,
    binary: Path | str | None = None,
    stdin_bytes: bytes | None = None,
    timeout_s: float = 120.0,
):
    """ROP wrapper returning `Result[EngineResponse, EngineClientError]`."""
    from ..domain.rop import Err, Ok

    try:
        return Ok(_invoke(args, binary=binary, stdin_bytes=stdin_bytes, timeout_s=timeout_s))
    except (EngineClientError, OSError, subprocess.TimeoutExpired) as exc:
        err = exc if isinstance(exc, EngineClientError) else EngineClientError("subprocess-error", str(exc))
        return Err(err)

