"""Thin multi-toolchain corpus orchestration pipeline for Aleph IR.

AuthorityEffect: None.

Responsibilities:
- Separate live source-matched `.olean` artifacts from stale pre-rename orphan `.olean`s.
- Dispatch `lean/ExportIR.lean` under each package's pinned `elan` toolchain (`v4.33.0`,
  `v4.36.0`, etc.) without cross-toolchain `.olean` mixing.
- Stream validated JSONL into the compiled Rust `aleph-ir` engine with peak RSS measurement.
- Run read-only `Inventory.scan` shards over `fm/lean/Math/` (`v4.34.1`, `source_inventory_only`).
- Record receipts, SQLite integrity checks, `analyze-families`, and sample `deps` outputs.
"""
from __future__ import annotations

import ctypes
import ctypes.wintypes as wintypes
import json
import os
import sqlite3
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from . import engine_client
from .inventory import Inventory

REPO_ROOT = Path(__file__).resolve().parents[2]
EXPORT_IR_LEAN = Path(__file__).resolve().parents[1] / "lean" / "ExportIR.lean"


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


def partition_live_and_orphan_oleans(
    src_root: Path,
    olean_root: Path,
    rel_prefix: str = "",
) -> OleanPartition:
    """Match compiled `.olean` files to live `.lean` sources under `src_root / rel_prefix`."""
    src_base = src_root / rel_prefix if rel_prefix else src_root
    olean_base = olean_root / rel_prefix if rel_prefix else olean_root

    src_map: dict[str, Path] = {}
    if src_base.is_dir():
        for p in src_base.rglob("*.lean"):
            key = p.relative_to(src_root).with_suffix("").as_posix()
            src_map[key] = p

    olean_map: dict[str, Path] = {}
    if olean_base.is_dir():
        for p in olean_base.rglob("*.olean"):
            key = p.relative_to(olean_root).with_suffix("").as_posix()
            olean_map[key] = p

    live_keys = sorted(src_map.keys() & olean_map.keys())
    orphan_keys = sorted(olean_map.keys() - src_map.keys())
    uncompiled_keys = sorted(src_map.keys() - olean_map.keys())

    live_pairs = [
        OleanPair(
            module=key.replace("/", "."),
            olean_path=olean_map[key],
            source_path=src_map[key],
        )
        for key in live_keys
    ]
    return OleanPartition(
        live_pairs=live_pairs,
        orphan_oleans=orphan_keys,
        uncompiled_sources=uncompiled_keys,
    )


class _ProcessMemoryCounters(ctypes.Structure):
    _fields_ = [
        ("cb", wintypes.DWORD),
        ("PageFaultCount", wintypes.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def _peak_rss_bytes_win32(proc: subprocess.Popen[bytes]) -> int | None:
    if os.name != "nt":
        return None
    try:
        counters = _ProcessMemoryCounters()
        counters.cb = ctypes.sizeof(_ProcessMemoryCounters)
        handle = wintypes.HANDLE(int(proc._handle))
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        ok = psapi.GetProcessMemoryInfo(
            handle,
            ctypes.byref(counters),
            counters.cb,
        )
        if not ok:
            kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
            ok = kernel32.K32GetProcessMemoryInfo(
                handle,
                ctypes.byref(counters),
                counters.cb,
            )
        return int(counters.PeakWorkingSetSize) if ok else None
    except Exception:
        return None


def _run_ingest_with_peak_rss(
    db_path: Path,
    jsonl_path: Path,
    *,
    compiler: str,
    package: str,
    proof_body_policy: str,
    batch_size: int = 100,
    exporter: str = "ExportIR",
) -> tuple[dict[str, Any], int | None, float]:
    exe = engine_client.locate_engine_binary()
    args = [
        str(exe),
        "ingest",
        "--db", str(db_path),
        "--input", str(jsonl_path),
        "--compiler", compiler,
        "--exporter", exporter,
        "--proof-body-policy", proof_body_policy,
        "--package", package,
        "--batch-size", str(batch_size),
    ]
    t0 = time.perf_counter()
    proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out_bytes, err_bytes = proc.communicate()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    peak_rss = _peak_rss_bytes_win32(proc)
    stdout_text = out_bytes.decode("utf-8", errors="replace").strip()
    if not stdout_text:
        raise RuntimeError(
            f"aleph-ir ingest failed (rc={proc.returncode}): {err_bytes.decode('utf-8', errors='replace')[:500]}"
        )
    envelope = json.loads(stdout_text)
    if proc.returncode != 0 or envelope.get("outcome") != "accepted":
        raise RuntimeError(f"aleph-ir ingest non-accepted (rc={proc.returncode}): {envelope}")
    return envelope["payload"], peak_rss, elapsed_ms


def _check_sqlite_integrity(db_path: Path) -> dict[str, Any]:
    conn = sqlite3.connect(str(db_path))
    try:
        quick = conn.execute("PRAGMA quick_check").fetchone()[0]
        fks = conn.execute("PRAGMA foreign_key_check").fetchall()
        user_ver = conn.execute("PRAGMA user_version").fetchone()[0]
        return {
            "quick_check": quick,
            "fk_violations": len(fks),
            "user_version": user_ver,
            "db_bytes": db_path.stat().st_size,
        }
    finally:
        conn.close()


def export_oleans_batched(
    pairs: Sequence[OleanPair],
    out_jsonl: Path,
    *,
    toolchain: str,
    include_proofs: bool = False,
    max_body_nodes: int = 0,
    max_decls_per_module: int = 100_000,
    chunk_size: int = 50,
    timeout_s: float = 600.0,
) -> dict[str, Any]:
    """Export `.olean` files in bounded `elan run <toolchain> lean --run ExportIR.lean` batches.

    Validates each JSON line, fixes `module` from the exact `OleanPair` path mapping
    (since `ExportIR.lean --module` is single-valued per invocation), and isolates any
    failing batch by skipping truncated lines and recording the failure explicitly.
    """
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    receipts: list[dict[str, Any]] = []
    failed_modules: list[dict[str, Any]] = []
    records_total = 0
    malformed_lines_dropped = 0
    zero_emitted_modules = 0
    truncated_modules = 0
    t0 = time.perf_counter()

    def _run_batch(batch: Sequence[OleanPair]) -> tuple[list[bytes], list[dict[str, Any]], int, str]:
        mod_by_path: dict[str, str] = {}
        cmd = ["elan", "run", toolchain, "lean", "--run", str(EXPORT_IR_LEAN)]
        if include_proofs:
            cmd.append("--include-proofs")
        if max_body_nodes > 0:
            cmd.extend(["--max-body-nodes", str(max_body_nodes)])
        cmd.extend(["--max", str(max_decls_per_module)])
        if len(batch) == 1:
            cmd.extend(["--module", batch[0].module])
        for pair in batch:
            p_str = str(pair.olean_path)
            cmd.append(p_str)
            mod_by_path[p_str] = pair.module
            mod_by_path[p_str.replace("\\", "/")] = pair.module
        proc = subprocess.run(cmd, capture_output=True, timeout=timeout_s)
        valid_lines: list[bytes] = []
        nonlocal malformed_lines_dropped
        for raw_line in proc.stdout.splitlines():
            s = raw_line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except Exception:
                malformed_lines_dropped += 1
                continue
            sf = obj.get("source_file", "")
            if sf in mod_by_path:
                obj["module"] = mod_by_path[sf]
            elif sf.replace("\\", "/") in mod_by_path:
                obj["module"] = mod_by_path[sf.replace("\\", "/")]
            valid_lines.append((json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8"))
        stderr_text = proc.stderr.decode("utf-8", errors="replace")
        batch_recs: list[dict[str, Any]] = []
        for line in stderr_text.splitlines():
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            if rec.get("schema") == "aleph_ir.export_receipt/v1":
                batch_recs.append(rec)
        return valid_lines, batch_recs, proc.returncode, stderr_text

    with out_jsonl.open("wb") as out_f:
        for i in range(0, len(pairs), chunk_size):
            batch = pairs[i : i + chunk_size]
            valid_lines, batch_recs, rc, stderr_text = _run_batch(batch)
            if rc != 0:
                failed_modules.append({
                    "batch_start": i,
                    "batch_size": len(batch),
                    "rc": rc,
                    "valid_lines_recovered": len(valid_lines),
                    "stderr_tail": stderr_text[-400:],
                })
            for line_b in valid_lines:
                out_f.write(line_b)
                records_total += 1
            for rec in batch_recs:
                receipts.append(rec)
                em = int(rec.get("records_emitted") or 0)
                if em == 0:
                    zero_emitted_modules += 1
                if rec.get("truncation"):
                    truncated_modules += 1

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "toolchain": toolchain,
        "modules_requested": len(pairs),
        "receipts_seen": len(receipts),
        "records_emitted": records_total,
        "malformed_lines_dropped": malformed_lines_dropped,
        "zero_emitted_modules": zero_emitted_modules,
        "truncated_modules": truncated_modules,
        "failed_batches": failed_modules,
        "jsonl_bytes": out_jsonl.stat().st_size if out_jsonl.exists() else 0,
        "export_elapsed_ms": round(elapsed_ms, 2),
    }


def export_and_ingest_corpus(
    name: str,
    pairs: Sequence[OleanPair],
    work_dir: Path,
    *,
    toolchain: str,
    package: str,
    include_proofs: bool = False,
    max_body_nodes: int = 0,
    batch_size: int = 100,
    chunk_size: int = 50,
    orphan_oleans: Sequence[str] = (),
    uncompiled_sources: Sequence[str] = (),
    min_cluster: int = 2,
    family_limit: int = 25,
) -> dict[str, Any]:
    """Run batched export, Rust ingest with Peak RSS, integrity check, and family analysis."""
    work_dir.mkdir(parents=True, exist_ok=True)
    jsonl_path = work_dir / f"{name}.jsonl"
    db_path = work_dir / f"{name}.sqlite"
    if db_path.exists():
        db_path.unlink()

    export_summary = export_oleans_batched(
        pairs,
        jsonl_path,
        toolchain=toolchain,
        include_proofs=include_proofs,
        max_body_nodes=max_body_nodes,
        chunk_size=chunk_size,
    )
    proof_policy = "included" if include_proofs else "omitted"
    ingest_payload, peak_rss_bytes, ingest_wall_ms = _run_ingest_with_peak_rss(
        db_path,
        jsonl_path,
        compiler=toolchain,
        package=package,
        proof_body_policy=proof_policy,
        batch_size=batch_size,
    )
    integrity = _check_sqlite_integrity(db_path)
    fam_resp = engine_client.analyze_families(db_path, min_cluster=min_cluster, limit=family_limit)
    summary = {
        "corpus": name,
        "toolchain": toolchain,
        "package": package,
        "proof_body_policy": proof_policy,
        "max_body_nodes": max_body_nodes,
        "orphan_oleans_excluded": len(orphan_oleans),
        "uncompiled_sources_count": len(uncompiled_sources),
        "export": export_summary,
        "ingest": ingest_payload,
        "ingest_wall_ms": round(ingest_wall_ms, 2),
        "peak_rss_mb": round(peak_rss_bytes / (1024 * 1024), 2) if peak_rss_bytes is not None else None,
        "integrity": integrity,
        "families": fam_resp.payload,
        "db_path": str(db_path),
        "jsonl_path": str(jsonl_path),
    }
    (work_dir / f"{name}_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )
    return summary


def run_math_inventory_shard(
    name: str,
    roots: Sequence[Path],
    work_dir: Path,
    *,
    pinned_toolchain: str = "leanprover/lean4:v4.34.1",
    package: str = "math",
    batch_size: int = 500,
) -> dict[str, Any]:
    """Run read-only `Inventory.scan` over selected `fm/lean/Math/` subdirectories.

    Uses one SQLite DB per root to obey `inventory.py`'s one-root-per-DB invariant
    (preventing cross-root deletion reconciliation).
    """
    work_dir.mkdir(parents=True, exist_ok=True)
    math_root = REPO_ROOT / "fm" / "lean" / "Math"
    t0 = time.perf_counter()
    per_root_stats: list[dict[str, Any]] = []
    total_files = 0
    total_complete_closures = 0
    total_db_bytes = 0
    total_resolved = 0
    total_external = 0
    total_ambiguous = 0
    total_duplicate_modules = 0
    total_by_class: dict[str, int] = {}

    for r in roots:
        if not r.is_dir():
            continue
        sub_name = r.name.lower()
        db_path = work_dir / f"{name}_{sub_name}.sqlite"
        if db_path.exists():
            db_path.unlink()
        inv = Inventory(str(db_path))
        batches = 0
        last: dict[str, Any] = {}
        try:
            while True:
                st = inv.scan(
                    str(r),
                    package=package,
                    pinned_toolchain=pinned_toolchain,
                    checked_toolchain=pinned_toolchain,
                    module_root=str(math_root),
                    batch=batch_size,
                )
                batches += 1
                last = st
                if st.get("remaining_estimate", 0) == 0:
                    break
            res_counts = inv.resolution_counts()
        finally:
            inv.close()

        conn = sqlite3.connect(str(db_path))
        try:
            rows = conn.execute("SELECT COUNT(*) FROM inventory_state").fetchone()[0]
            by_class = dict(
                conn.execute(
                    "SELECT classification, COUNT(*) FROM inventory_state GROUP BY classification"
                ).fetchall()
            )
            closures = conn.execute(
                "SELECT COUNT(*) FROM inventory_state WHERE json_extract(record_json, '$.closure_status') = 'complete'"
            ).fetchone()[0]
        finally:
            conn.close()

        db_b = db_path.stat().st_size
        total_files += rows
        total_complete_closures += closures
        total_db_bytes += db_b
        for k, v in by_class.items():
            total_by_class[k] = total_by_class.get(k, 0) + v
        total_resolved += int(res_counts.get("resolved_import_edges") or 0)
        total_external += int(res_counts.get("unresolved_import_edges") or 0)
        total_ambiguous += int(res_counts.get("ambiguous_import_edges") or 0)
        total_duplicate_modules += int(res_counts.get("duplicate_module_identities") or 0)

        per_root_stats.append({
            "root": str(r.relative_to(REPO_ROOT)).replace("\\", "/"),
            "batches": batches,
            "files": rows,
            "classifications": by_class,
            "complete_closures": closures,
            "resolution_counts": res_counts,
            "db_bytes": db_b,
            "last_stats": last,
        })

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    summary = {
        "shard": name,
        "status": "source_inventory_only",
        "toolchain": pinned_toolchain,
        "total_files": total_files,
        "classifications": total_by_class,
        "complete_closures": total_complete_closures,
        "resolution_totals": {
            "resolved": total_resolved,
            "external_or_unresolved": total_external,
            "ambiguous": total_ambiguous,
            "duplicate_module_identities": total_duplicate_modules,
        },
        "per_root": per_root_stats,
        "elapsed_ms": round(elapsed_ms, 2),
        "files_per_sec": round(total_files / (elapsed_ms / 1000.0), 1) if elapsed_ms > 0 else None,
        "total_db_bytes": total_db_bytes,
    }
    (work_dir / f"{name}_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )
    return summary
