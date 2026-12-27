"""Subprocess adapter for the compiled Lean `aleph-demand-check` executable.

AuthorityEffect: None.

Implements `aleph_ir.domain.ports.LeanDemandCheckerPort` outside the domain
and use-case layers.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Any, Mapping, Sequence


def default_native_lean_binary() -> Path | None:
    root = Path(__file__).resolve().parents[4] / "fm" / "lean" / ".lake" / "build" / "bin"
    for name in ("aleph-demand-check.exe", "aleph-demand-check"):
        cand = root / name
        if cand.is_file():
            return cand
    return None


def run_native_demand_check(
    carrier: Sequence[Any],
    report: Mapping[Any, Any],
    demands: Mapping[str, Mapping[Any, Any]],
    transitions: Mapping[str, Mapping[Any, Any]] | None = None,
    *,
    binary: Path | str | None = None,
    timeout_s: float = 30.0,
) -> dict[str, Any]:
    """Run the compiled Lean `aleph-demand-check` binary on a finite instance."""
    exe = Path(binary) if binary is not None else default_native_lean_binary()
    if exe is None or not exe.is_file():
        return {"status": "unavailable", "detail": "aleph-demand-check binary not found"}
    idx_of = {x: i for i, x in enumerate(carrier)}
    payload = {
        "carrier": list(carrier),
        "report": [report[x] for x in carrier],
        "demands": [
            {"name": name, "values": [fn[x] for x in carrier]}
            for name, fn in demands.items()
        ],
        "transitions": [
            {"name": name, "map": [idx_of[fn[x]] for x in carrier]}
            for name, fn in (transitions or {}).items()
        ],
    }
    proc = subprocess.run(
        [str(exe)],
        input=json.dumps(payload).encode("utf-8"),
        capture_output=True,
        timeout=timeout_s,
    )
    stdout = proc.stdout.decode("utf-8", errors="replace").strip()
    if not stdout:
        return {
            "status": "error",
            "exit_code": proc.returncode,
            "detail": proc.stderr.decode("utf-8", errors="replace")[:300],
        }
    decoded = json.loads(stdout)
    decoded["exit_code"] = proc.returncode
    return decoded


class SubprocessLeanDemandChecker:
    """Adapter binding `LeanDemandCheckerPort` to the native Lean executable."""

    def __init__(self, binary: Path | str | None = None, timeout_s: float = 30.0) -> None:
        self._binary = binary
        self._timeout_s = timeout_s

    def check_demand(
        self,
        carrier: Sequence[Any],
        report: Mapping[Any, Any],
        demands: Mapping[str, Mapping[Any, Any]],
        transitions: Mapping[str, Mapping[Any, Any]] | None = None,
    ) -> dict[str, Any]:
        return run_native_demand_check(
            carrier,
            report,
            demands,
            transitions,
            binary=self._binary,
            timeout_s=self._timeout_s,
        )
