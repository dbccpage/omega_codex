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
import hashlib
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


def _current_process_peak_rss_bytes_win32() -> int | None:
    if os.name != "nt":
        return None
    try:
        counters = _ProcessMemoryCounters()
        counters.cb = ctypes.sizeof(_ProcessMemoryCounters)
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.GetCurrentProcess.restype = wintypes.HANDLE
        handle = kernel32.GetCurrentProcess()
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        ok = psapi.GetProcessMemoryInfo(
            handle,
            ctypes.byref(counters),
            counters.cb,
        )
        if not ok:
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
    expected_decl_counts: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Export `.olean` files in bounded `elan run <toolchain> lean --run ExportIR.lean` batches.

    Validates each JSON line, fixes `module` from the exact `OleanPair` path mapping
    (since `ExportIR.lean --module` is single-valued per invocation), reconciles per-module
    expected/receipt/accepted/omitted-body/failed counts, and emits explicit
    `incomplete_module_receipts` whenever a batch fails, times out, drops malformed lines,
    or fails reconciliation.
    """
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    receipts: list[dict[str, Any]] = []
    failed_modules: list[dict[str, Any]] = []
    incomplete_module_receipts: list[dict[str, Any]] = []
    records_total = 0
    omitted_body_total = 0
    malformed_lines_dropped = 0
    zero_emitted_modules = 0
    truncated_modules = 0
    max_batch_peak_rss_bytes: int | None = None
    expected_map = expected_decl_counts or {}
    t0 = time.perf_counter()

    module_stats: dict[str, dict[str, Any]] = {
        pair.module: {
            "olean": str(pair.olean_path),
            "expected_declarations": expected_map.get(pair.module),
            "receipt_records_seen": 0,
            "receipts_seen": 0,
            "accepted_records": 0,
            "omitted_body_records": 0,
            "failed_records": 0,
            "batch_index": None,
            "batch_returncode": None,
            "truncated": False,
        }
        for pair in pairs
    }

    def _run_batch(
        batch: Sequence[OleanPair],
    ) -> tuple[list[tuple[str, bytes, bool]], list[dict[str, Any]], int, str, int | None, int, bool]:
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
        timed_out = False
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                out_bytes, err_bytes = proc.communicate(timeout=timeout_s)
                rc = proc.returncode
                batch_rss = _peak_rss_bytes_win32(proc)
            except subprocess.TimeoutExpired:
                proc.kill()
                out_bytes, err_bytes = proc.communicate()
                rc = -1
                timed_out = True
                batch_rss = _peak_rss_bytes_win32(proc)
        except OSError as exc:
            return [], [], -1, str(exc), None, 0, False

        valid_lines: list[tuple[str, bytes, bool]] = []
        batch_dropped = 0
        for raw_line in out_bytes.splitlines():
            s = raw_line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except Exception:
                batch_dropped += 1
                continue
            sf = obj.get("source_file", "")
            if sf in mod_by_path:
                obj["module"] = mod_by_path[sf]
            elif sf.replace("\\", "/") in mod_by_path:
                obj["module"] = mod_by_path[sf.replace("\\", "/")]
            mod_name = str(obj.get("module") or "")
            body_omitted = obj.get("body_tree") is None
            valid_lines.append((
                mod_name,
                (json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8"),
                body_omitted,
            ))
        stderr_text = err_bytes.decode("utf-8", errors="replace")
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
        return valid_lines, batch_recs, rc, stderr_text, batch_rss, batch_dropped, timed_out

    with out_jsonl.open("wb") as out_f:
        for batch_index, i in enumerate(range(0, len(pairs), chunk_size)):
            batch = pairs[i : i + chunk_size]
            batch_mod_by_path: dict[str, str] = {}
            for pair in batch:
                p_str = str(pair.olean_path)
                batch_mod_by_path[p_str] = pair.module
                batch_mod_by_path[p_str.replace("\\", "/")] = pair.module
                st = module_stats[pair.module]
                st["batch_index"] = batch_index

            valid_lines, batch_recs, rc, stderr_text, batch_rss, batch_dropped, timed_out = _run_batch(batch)
            malformed_lines_dropped += batch_dropped
            if batch_rss is not None:
                if max_batch_peak_rss_bytes is None or batch_rss > max_batch_peak_rss_bytes:
                    max_batch_peak_rss_bytes = batch_rss
            if rc != 0:
                failed_modules.append({
                    "batch_index": batch_index,
                    "batch_start": i,
                    "batch_size": len(batch),
                    "rc": rc,
                    "timed_out": timed_out,
                    "valid_lines_recovered": len(valid_lines),
                    "receipts_recovered": len(batch_recs),
                    "malformed_lines_dropped": batch_dropped,
                    "stderr_tail": stderr_text[-400:],
                })
            for mod_name, line_b, body_omitted in valid_lines:
                out_f.write(line_b)
                records_total += 1
                if body_omitted:
                    omitted_body_total += 1
                if mod_name in module_stats:
                    module_stats[mod_name]["accepted_records"] += 1
                    if body_omitted:
                        module_stats[mod_name]["omitted_body_records"] += 1
            for rec in batch_recs:
                receipts.append(rec)
                em = int(rec.get("records_emitted") or 0)
                if em == 0:
                    zero_emitted_modules += 1
                is_trunc = bool(rec.get("truncation"))
                if is_trunc:
                    truncated_modules += 1
                rec_mod = str(rec.get("module") or "")
                rec_src = str(rec.get("source_file") or "")
                mapped_mod = (
                    rec_mod
                    if rec_mod in module_stats
                    else batch_mod_by_path.get(rec_src) or batch_mod_by_path.get(rec_src.replace("\\", "/"))
                )
                if mapped_mod and mapped_mod in module_stats:
                    module_stats[mapped_mod]["receipts_seen"] += 1
                    module_stats[mapped_mod]["receipt_records_seen"] += em
                    if is_trunc:
                        module_stats[mapped_mod]["truncated"] = True

            for pair in batch:
                st = module_stats[pair.module]
                st["batch_returncode"] = rc
                if batch_dropped > 0:
                    st["failed_records"] += batch_dropped
                reasons: list[str] = []
                if timed_out:
                    reasons.append("batch-timeout")
                elif rc != 0:
                    reasons.append(f"batch-returncode-{rc}")
                if batch_dropped > 0:
                    reasons.append(f"malformed-lines-dropped-{batch_dropped}")
                if st["truncated"]:
                    reasons.append("module-receipt-truncated")
                if st["accepted_records"] == 0:
                    reasons.append("zero-accepted-records")
                exp = st["expected_declarations"]
                if exp is not None and st["accepted_records"] != exp:
                    reasons.append(f"expected-count-mismatch-{st['accepted_records']}-of-{exp}")
                if reasons:
                    incomplete_module_receipts.append({
                        "module": pair.module,
                        "olean": st["olean"],
                        "batch_index": batch_index,
                        "status": "incomplete",
                        "reason": ";".join(reasons),
                        "expected_declarations": exp,
                        "receipt_records_seen": st["receipt_records_seen"],
                        "accepted_records": st["accepted_records"],
                        "omitted_body_records": st["omitted_body_records"],
                        "failed_records": st["failed_records"],
                    })

    incomplete_mods = {r["module"] for r in incomplete_module_receipts}
    module_reconciliation = {
        mod: {
            "expected_declarations": st["expected_declarations"],
            "receipt_records_seen": st["receipt_records_seen"],
            "accepted_records": st["accepted_records"],
            "omitted_body_records": st["omitted_body_records"],
            "failed_records": st["failed_records"],
            "complete": mod not in incomplete_mods and st["receipts_seen"] > 0,
        }
        for mod, st in sorted(module_stats.items())
    }
    modules_exported = [mod for mod, st in module_stats.items() if st["accepted_records"] > 0]

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    modules_missing_receipt = max(0, len(pairs) - len(receipts))
    export_complete = (
        len(failed_modules) == 0
        and malformed_lines_dropped == 0
        and truncated_modules == 0
        and modules_missing_receipt == 0
        and len(incomplete_module_receipts) == 0
        and len(modules_exported) == len(pairs)
    )
    completeness_status = "complete" if export_complete else "partial"
    return {
        "toolchain": toolchain,
        "modules_requested": len(pairs),
        "modules_exported": len(modules_exported),
        "receipts_seen": len(receipts),
        "modules_missing_receipt": modules_missing_receipt,
        "records_emitted": records_total,
        "omitted_body_records": omitted_body_total,
        "malformed_lines_dropped": malformed_lines_dropped,
        "failed_records": malformed_lines_dropped,
        "records_unaccounted_from_failed_batches": "unknown" if failed_modules else 0,
        "zero_emitted_modules": zero_emitted_modules,
        "truncated_modules": truncated_modules,
        "completeness_status": completeness_status,
        "complete": export_complete,
        "export_complete": export_complete,
        "failed_batches": failed_modules,
        "module_reconciliation": module_reconciliation,
        "incomplete_module_receipts": incomplete_module_receipts,
        "export_max_batch_peak_rss_mb": (
            round(max_batch_peak_rss_bytes / (1024 * 1024), 2)
            if max_batch_peak_rss_bytes is not None
            else None
        ),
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
    artifact_state_counts: dict[str, int] | None = None,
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
    rust_rss_mb = round(peak_rss_bytes / (1024 * 1024), 2) if peak_rss_bytes is not None else None
    export_rss_mb = export_summary.get("export_max_batch_peak_rss_mb")
    py_rss_bytes = _current_process_peak_rss_bytes_win32()
    py_rss_mb = round(py_rss_bytes / (1024 * 1024), 2) if py_rss_bytes is not None else None
    states = artifact_state_counts or {
        "orphan": len(orphan_oleans),
        "source_matched": len(pairs),
        "build_verified": 0,
    }
    freshness_claim = (
        "build_verified"
        if states.get("source_matched", 0) == 0 and states.get("build_verified", 0) > 0
        else "source_matched_only_not_build_verified"
    )
    summary = {
        "corpus": name,
        "toolchain": toolchain,
        "package": package,
        "proof_body_policy": proof_policy,
        "max_body_nodes": max_body_nodes,
        "orphan_oleans_excluded": len(orphan_oleans),
        "uncompiled_sources_count": len(uncompiled_sources),
        "artifact_states": states,
        "corpus_freshness_claim": freshness_claim,
        "export": export_summary,
        "completeness": {
            "modules_requested": export_summary["modules_requested"],
            "modules_exported": export_summary["modules_exported"],
            "receipts_seen": export_summary["receipts_seen"],
            "modules_missing_receipt": export_summary["modules_missing_receipt"],
            "records_emitted_valid": export_summary["records_emitted"],
            "omitted_body_records": export_summary["omitted_body_records"],
            "malformed_lines_dropped": export_summary["malformed_lines_dropped"],
            "failed_records": export_summary["failed_records"],
            "records_unaccounted_from_failed_batches": export_summary["records_unaccounted_from_failed_batches"],
            "incomplete_module_receipts_count": len(export_summary["incomplete_module_receipts"]),
            "completeness_status": export_summary["completeness_status"],
            "export_complete": export_summary["export_complete"],
        },
        "ingest": ingest_payload,
        "ingest_wall_ms": round(ingest_wall_ms, 2),
        "peak_rss_mb": rust_rss_mb,
        "rust_ingest_peak_rss_mb": rust_rss_mb,
        "export_max_batch_peak_rss_mb": export_rss_mb,
        "python_orchestrator_peak_rss_mb": py_rss_mb,
        "pipeline_peak_rss_scope": "separate-per-process: rust_ingest_peak_rss_mb (aleph-ir.exe), export_max_batch_peak_rss_mb (max lean --run batch), python_orchestrator_peak_rss_mb (current Python process)",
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
