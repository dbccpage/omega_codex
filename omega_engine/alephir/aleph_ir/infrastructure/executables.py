"""Executable names and default locations on POSIX and Windows (infrastructure).

AuthorityEffect: None.

One owner for the platform rule "a binary named `x` is `x.exe` on Windows":
the Rust engine (`aleph-ir`, `aleph-ir-subst-verify`), the Lake executables
(`aleph-export-ir`, `aleph-demand-check`) and the Lean toolchain tools
(`lean`, `lake`).  Callers pass `platform_name` only in tests.
"""
from __future__ import annotations

import os
from pathlib import Path

LEAN_TOOLCHAIN_DIR = "leanprover--lean4---v4.35.0"
CARGO_PROFILES = ("release", "debug")


def exe_filename(stem: str, platform_name: str | None = None) -> str:
    name = os.name if platform_name is None else platform_name
    return stem + (".exe" if name == "nt" else "")


def tool_path(bindir: Path, stem: str, platform_name: str | None = None) -> Path:
    """`bindir/stem`, with `.exe` on Windows."""
    return Path(bindir) / exe_filename(stem, platform_name)


def default_elan_bindir(home: Path | None = None) -> Path:
    """`~/.elan/toolchains/<pinned 4.35.0>/bin` (may not exist)."""
    base = Path.home() if home is None else Path(home)
    return base / ".elan" / "toolchains" / LEAN_TOOLCHAIN_DIR / "bin"


def cargo_binary(crate_dir: Path, stem: str, profiles: tuple[str, ...] = CARGO_PROFILES,
                 platform_name: str | None = None) -> Path | None:
    """First built `<crate_dir>/target/<profile>/<stem>[.exe]`, else None."""
    for profile in profiles:
        candidate = Path(crate_dir) / "target" / profile / exe_filename(stem, platform_name)
        if candidate.is_file():
            return candidate
    return None


def lake_build_bin(fm_lean: Path, stem: str, platform_name: str | None = None) -> Path:
    """`fm/lean/.lake/build/bin/<stem>[.exe]` (may not exist)."""
    return tool_path(Path(fm_lean) / ".lake" / "build" / "bin", stem, platform_name)
