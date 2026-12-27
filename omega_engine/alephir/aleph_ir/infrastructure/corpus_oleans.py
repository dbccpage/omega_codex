"""Thin multi-toolchain corpus orchestration pipeline for Aleph IR.

AuthorityEffect: None.

Responsibilities:
- Separate live source-matched `.olean` artifacts from stale pre-rename orphan `.olean`s.
- Dispatch `fm/lean/AlephIR/ExportIR.lean` under each package's pinned `elan` toolchain (`v4.33.0`,
  `v4.36.0`, etc.) without cross-toolchain `.olean` mixing.
- Stream validated JSONL into the compiled Rust `aleph-ir` engine with peak RSS measurement.
- Run read-only `Inventory.scan` shards over `fm/lean/Math/` (`v4.34.1`, `source_inventory_only`).
- Record receipts, SQLite integrity checks, `analyze-families`, and sample `deps` outputs.
"""
from __future__ import annotations

import ctypes
import ctypes.wintypes as wintypes
import hashlib
import json
import os
import sqlite3
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from ..infrastructure import engine_client
from ..infrastructure.inventory_store import Inventory

REPO_ROOT = Path(__file__).resolve().parents[4]


EXPORT_IR_LEAN = REPO_ROOT / "fm" / "lean" / "AlephIR" / "ExportIR.lean"


@dataclass(frozen=True)
class OleanPair:
    module: str
    olean_path: Path
    source_path: Path


@dataclass(frozen=True)
class OleanPartition:
    live_pairs: list[OleanPair]
    orphan_oleans: list[str]
    uncompiled_sources: list[str]


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def classify_olean_artifacts(
    src_roots: Sequence[Path],
    olean_root: Path,
    *,
    provenance_manifest: dict[str, dict[str, Any]] | None = None,
    expected_toolchain: str | None = None,
    rel_prefix: str = "",
) -> dict[str, list[dict[str, Any]]]:
    """Classify `.olean` artifacts into `orphan`, `source_matched`, and `build_verified`.

    Path co-existence alone only yields `source_matched`. `build_verified` requires a
    matching `provenance_manifest` entry with non-stale mtime, matching source/artifact
    SHA-256 digests, and matching toolchain (when `expected_toolchain` is supplied).
    """
    src_map: dict[str, Path] = {}
    for src_root in src_roots:
        src_base = src_root / rel_prefix if rel_prefix else src_root
        if src_base.is_dir():
            for p in src_base.rglob("*.lean"):
                key = p.relative_to(src_root).with_suffix("").as_posix()
                src_map.setdefault(key, p)

    olean_base = olean_root / rel_prefix if rel_prefix else olean_root
    olean_map: dict[str, Path] = {}
    if olean_base.is_dir():
        for p in olean_base.rglob("*.olean"):
            key = p.relative_to(olean_root).with_suffix("").as_posix()
            olean_map[key] = p

    buckets: dict[str, list[dict[str, Any]]] = {
        "orphan": [],
        "source_matched": [],
        "build_verified": [],
    }
    manifest = provenance_manifest or {}
    for rel in sorted(olean_map.keys()):
        olean_path = olean_map[rel]
        src_path = src_map.get(rel)
        if src_path is None:
            buckets["orphan"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": None,
                "state": "orphan",
                "reason": "no-corresponding-source",
            })
            continue
        entry = manifest.get(rel)
        if entry is None:
            buckets["source_matched"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": str(src_path),
                "state": "source_matched",
                "reason": "no-build-provenance-manifest",
            })
            continue
        if src_path.stat().st_mtime_ns > olean_path.stat().st_mtime_ns:
            buckets["source_matched"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": str(src_path),
                "state": "source_matched",
                "reason": "source-newer-than-olean",
            })
            continue
        if _sha256_file(src_path) != entry.get("source_sha256"):
            buckets["source_matched"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": str(src_path),
                "state": "source_matched",
                "reason": "source-sha256-mismatch",
            })
            continue
        if _sha256_file(olean_path) != entry.get("olean_sha256"):
            buckets["source_matched"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": str(src_path),
                "state": "source_matched",
                "reason": "olean-sha256-mismatch",
            })
            continue
        if expected_toolchain is not None and entry.get("toolchain") != expected_toolchain:
            buckets["source_matched"].append({
                "module_rel": rel,
                "olean": str(olean_path),
                "source": str(src_path),
                "state": "source_matched",
                "reason": "toolchain-mismatch",
            })
            continue
        buckets["build_verified"].append({
            "module_rel": rel,
            "olean": str(olean_path),
            "source": str(src_path),
            "state": "build_verified",
            "reason": "provenance-and-digests-verified",
        })
    return buckets


def partition_live_and_orphan_oleans(
    src_root: Path,
    olean_root: Path,
    rel_prefix: str = "",
    *,
    provenance_manifest: dict[str, dict[str, Any]] | None = None,
    expected_toolchain: str | None = None,
) -> OleanPartition:
    """Match compiled `.olean` files to live `.lean` sources under `src_root / rel_prefix`."""
    buckets = classify_olean_artifacts(
        [src_root],
        olean_root,
        provenance_manifest=provenance_manifest,
        expected_toolchain=expected_toolchain,
        rel_prefix=rel_prefix,
    )
    src_base = src_root / rel_prefix if rel_prefix else src_root
    src_keys: set[str] = set()
    if src_base.is_dir():
        for p in src_base.rglob("*.lean"):
            src_keys.add(p.relative_to(src_root).with_suffix("").as_posix())

    matched_entries = sorted(
        [*buckets["build_verified"], *buckets["source_matched"]],
        key=lambda item: item["module_rel"],
    )
    matched_keys = {item["module_rel"] for item in matched_entries}
    live_pairs = [
        OleanPair(
            module=item["module_rel"].replace("/", "."),
            olean_path=Path(item["olean"]),
            source_path=Path(item["source"]),
        )
        for item in matched_entries
    ]
    orphan_keys = [item["module_rel"] for item in buckets["orphan"]]
    uncompiled_keys = sorted(src_keys - matched_keys)
    return OleanPartition(
        live_pairs=live_pairs,
        orphan_oleans=orphan_keys,
        uncompiled_sources=uncompiled_keys,
    )
