"""Opaque-box CLI and Cargo subprocess runners with OMEGA_CODEX_ROOT isolation."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from typing import Any, Mapping, Sequence


@dataclass(frozen=True, slots=True)
class CliResult:
    """Captured result from a subprocess CLI invocation."""

    command: tuple[str, ...]
    cwd: Path
    returncode: int
    stdout: str
    stderr: str
    duration_s: float

    def json(self) -> Any:
        """Parse stdout as JSON, raising AssertionError on invalid output."""
        try:
            return json.loads(self.stdout)
        except json.JSONDecodeError as exc:
            raise AssertionError(
                f"Expected JSON on stdout from {list(self.command)} (rc={self.returncode}): {exc}\n"
                f"STDOUT:\n{self.stdout[:1000]}\nSTDERR:\n{self.stderr[:1000]}"
            ) from exc

    def require_ok(self, context: str = "CLI invocation") -> CliResult:
        """Fail closed if returncode != 0."""
        if self.returncode != 0:
            raise AssertionError(
                f"{context} failed (rc={self.returncode}) for command {list(self.command)} in {self.cwd}\n"
                f"STDOUT:\n{self.stdout[:1500]}\nSTDERR:\n{self.stderr[:1500]}"
            )
        return self


def _build_env(
    workspace_root: Path,
    env_overrides: Mapping[str, str] | None = None,
    *,
    cargo_target_dir: Path | None = None,
) -> dict[str, str]:
    env = dict(os.environ)
    env["OMEGA_CODEX_ROOT"] = str(workspace_root)
    env["PYTHONUTF8"] = "1"
    if cargo_target_dir is not None:
        env["CARGO_TARGET_DIR"] = str(cargo_target_dir)
    if env_overrides:
        env.update(env_overrides)
    return env


def _exec_subprocess(
    cmd: tuple[str, ...],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout_s: float,
) -> CliResult:
    """Execute subprocess via Popen so host sitecustomize.subprocess.run hook cannot wipe scratch/pytest_tmp."""
    t0 = time.monotonic()
    with subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    ) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=timeout_s)
        except subprocess.TimeoutExpired:
            proc.kill()
            stdout, stderr = proc.communicate()
            raise
        returncode = proc.returncode
    return CliResult(
        command=cmd,
        cwd=cwd,
        returncode=returncode,
        stdout=stdout,
        stderr=stderr,
        duration_s=time.monotonic() - t0,
    )


def run_python_module(
    module: str,
    args: Sequence[str] = (),
    *,
    cwd: Path,
    workspace_root: Path | None = None,
    env_overrides: Mapping[str, str] | None = None,
    timeout_s: float = 60.0,
) -> CliResult:
    """Invoke `py -3.12 -m <module> ...` cleanly without bare `python`."""
    if shutil.which("py") is None:
        raise AssertionError("Windows Python launcher `py` not found on PATH; cannot invoke `py -3.12`")

    cmd = ("py", "-3.12", "-m", module, *args)
    env = _build_env(workspace_root or cwd, env_overrides)
    return _exec_subprocess(cmd, cwd=cwd, env=env, timeout_s=timeout_s)


def run_cargo_bin(
    bin_name: str,
    args: Sequence[str] = (),
    *,
    package: str = "checks_g03",
    repo_root: Path,
    workspace_root: Path | None = None,
    cargo_target_dir: Path | None = None,
    timeout_s: float = 180.0,
) -> CliResult:
    """Invoke `cargo run --offline --manifest-path code/rust/Cargo.toml ...`."""
    manifest_path = repo_root / "code" / "rust" / "Cargo.toml"
    if not manifest_path.exists():
        raise AssertionError(f"Cargo workspace manifest missing: {manifest_path}")

    cmd = (
        "cargo",
        "run",
        "--offline",
        "--manifest-path",
        str(manifest_path),
        "-p",
        package,
        "--bin",
        bin_name,
        "--",
        *args,
    )
    env = _build_env(workspace_root or repo_root, cargo_target_dir=cargo_target_dir)
    return _exec_subprocess(cmd, cwd=repo_root, env=env, timeout_s=timeout_s)


def run_dag_v2_gate(
    dag_v2_root: Path,
    *,
    repo_root: Path,
    workspace_root: Path | None = None,
    extra_args: Sequence[str] = (),
    cargo_target_dir: Path | None = None,
) -> CliResult:
    """Invoke the M1 Rust `dag_v2_gate` verifier binary."""
    bin_path = repo_root / "code" / "rust" / "src" / "checks" / "checks_g03" / "src" / "bin" / "dag_v2_gate.rs"
    if not bin_path.exists():
        raise AssertionError(
            f"M1 Rust gate binary source missing ({bin_path}); cannot verify dag_v2_gate"
        )
    return run_cargo_bin(
        "dag_v2_gate",
        ("verify", "--root", str(dag_v2_root), *extra_args),
        repo_root=repo_root,
        workspace_root=workspace_root or dag_v2_root.parent.parent,
        cargo_target_dir=cargo_target_dir,
    )


def run_paper_compiler_cli(
    dag_ids: Sequence[str],
    out_dir: Path,
    *,
    repo_root: Path,
    workspace_root: Path | None = None,
    extra_args: Sequence[str] = (),
) -> CliResult:
    """Invoke M3 `apps.codex_papers.controllers.cli compile-from-dag`."""
    return run_python_module(
        "apps.codex_papers.controllers.cli",
        ("compile-from-dag", "--dag-ids", ",".join(dag_ids), "--out", str(out_dir), *extra_args),
        cwd=repo_root,
        workspace_root=workspace_root or repo_root,
    )


def run_ingest_cli(
    source: str,
    attach_to: str,
    *,
    repo_root: Path,
    workspace_root: Path | None = None,
    extra_args: Sequence[str] = (),
) -> CliResult:
    """Invoke M3 `apps.codex_papers.controllers.cli ingest-source`."""
    return run_python_module(
        "apps.codex_papers.controllers.cli",
        ("ingest-source", "--source", source, "--attach-to", attach_to, *extra_args),
        cwd=repo_root,
        workspace_root=workspace_root or repo_root,
    )
