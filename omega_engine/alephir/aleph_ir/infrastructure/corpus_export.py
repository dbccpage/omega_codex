"""Corpus export execution (infrastructure). Layer: infrastructure. Owns batched ExportIR runs over oleans and ingest into the corpus store, with process-memory accounting. Does NOT classify artifacts or own shard receipts.

AuthorityEffect: None.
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

from ..domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA
from ..infrastructure import engine_client
from ..infrastructure.inventory_store import Inventory


from .corpus_oleans import OleanPair
from ..domain.export_paths import normalize_path
from .export_ir_exe import exporter_command, provenance_problems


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
    lean_bin: Path | str | None = None,
    build_provenance: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Export `.olean` files in bounded `aleph-export-ir --pairs` batches.

    Foreign toolchains (not `fm/lean/lean-toolchain`) run
    `elan run <toolchain> lean --run ExportIR.lean`; `lean_bin` selects the
    interpreted exporter explicitly.

    Validates each JSON line, fixes `module` from the exact `OleanPair` path mapping
    (since `ExportIR.lean --module` is single-valued per invocation), reconciles per-module
    expected/receipt/accepted/omitted-body/failed counts, and emits explicit
    `incomplete_module_receipts` whenever a batch fails, times out, drops malformed lines,
    or fails reconciliation.
    """
    if chunk_size < 1 or max_decls_per_module < 1:
        raise ValueError("chunk_size and max_decls_per_module must be positive")
    if len({pair.module for pair in pairs}) != len(pairs):
        raise ValueError("duplicate module identity in one export environment")
    if len({pair.olean_path.resolve() for pair in pairs}) != len(pairs):
        raise ValueError("one artifact cannot supply multiple module identities")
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

    def _run_batch(batch, out_f):
        mod_by_path = {normalize_path(pair.olean_path): pair.module for pair in batch}
        # Native aleph-export-ir unless the caller names a lean binary or the
        # pairs belong to a foreign toolchain (ALEPHIR_REFACTOR_002).
        cmd = exporter_command(interpreted=lean_bin is not None, lean_bin=lean_bin,
                               toolchain=toolchain)
        cmd.append("--pairs")
        if include_proofs:
            cmd.append("--include-proofs")
        if max_body_nodes > 0:
            cmd.extend(["--max-body-nodes", str(max_body_nodes)])
        cmd.extend(["--max", str(max_decls_per_module)])
        for pair in batch:
            cmd.extend([pair.module, str(pair.olean_path)])

        timed_out = False
        batch_dropped = 0
        seen = 0
        omitted = 0
        batch_recs = []
        with tempfile.TemporaryFile(dir=out_jsonl.parent) as stdout, \
                tempfile.TemporaryFile(dir=out_jsonl.parent) as stderr:
            try:
                proc = subprocess.Popen(cmd, stdout=stdout, stderr=stderr)
                try:
                    rc = proc.wait(timeout=timeout_s)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                    rc = -1
                    timed_out = True
                batch_rss = _peak_rss_bytes_win32(proc)
            except OSError as exc:
                return 0, 0, [], -1, str(exc), None, 0, False

            stdout.seek(0)
            for raw_line in stdout:
                if not raw_line.strip():
                    continue
                try:
                    obj = json.loads(raw_line)
                    mod = mod_by_path[normalize_path(obj["source_file"])]
                    if obj["module"] != mod or not isinstance(obj["name"], str):
                        raise ValueError("inconsistent declaration identity")
                except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
                    batch_dropped += 1
                    continue
                if build_provenance is not None:
                    obj["build_provenance"] = build_provenance[mod]
                out_f.write(json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8") + b"\n")
                seen += 1
                module_stats[mod]["accepted_records"] += 1
                if obj.get("body_tree") is None:
                    omitted += 1
                    module_stats[mod]["omitted_body_records"] += 1
            stderr.seek(0)
            stderr_tail = ""
            for raw_line in stderr:
                line = raw_line.decode("utf-8", errors="replace").strip()
                stderr_tail = (stderr_tail + "\n" + line)[-400:]
                if not line.startswith("{"):
                    continue
                try:
                    rec = json.loads(line)
                except ValueError:
                    # EPIC000 A3 follow-up (b): a truncated/malformed
                    # receipt line is not stderr noise — count it as a
                    # dropped line so the batch reports incompleteness
                    # instead of silently losing the receipt.
                    if "export_receipt" in line:
                        batch_dropped += 1
                    continue
                if isinstance(rec, dict) and rec.get("schema") == EXPORT_RECEIPT_SCHEMA:
                    batch_recs.append(rec)
        return seen, omitted, batch_recs, rc, stderr_tail, batch_rss, batch_dropped, timed_out

    with out_jsonl.open("wb") as out_f:
        for batch_index, i in enumerate(range(0, len(pairs), chunk_size)):
            batch = pairs[i : i + chunk_size]
            batch_mod_by_path: dict[str, str] = {}
            for pair in batch:
                batch_mod_by_path[normalize_path(pair.olean_path)] = pair.module
                st = module_stats[pair.module]
                st["batch_index"] = batch_index

            accepted, omitted, batch_recs, rc, stderr_text, batch_rss, batch_dropped, timed_out = _run_batch(batch, out_f)
            records_total += accepted
            omitted_body_total += omitted
            malformed_lines_dropped += batch_dropped
            if batch_rss is not None:
                max_batch_peak_rss_bytes = max(max_batch_peak_rss_bytes or 0, batch_rss)
            if rc != 0:
                failed_modules.append({
                    "batch_index": batch_index,
                    "batch_start": i,
                    "batch_size": len(batch),
                    "rc": rc,
                    "timed_out": timed_out,
                    "valid_lines_recovered": accepted,
                    "receipts_recovered": len(batch_recs),
                    "malformed_lines_dropped": batch_dropped,
                    "stderr_tail": stderr_text,
                })
            invalid_receipts = 0
            for rec in batch_recs:
                receipts.append(rec)
                emitted = rec.get("records_emitted")
                artifact = rec.get("requested_artifact")
                mapped_mod = batch_mod_by_path.get(normalize_path(artifact)) if isinstance(artifact, str) else None
                if (mapped_mod is None or rec.get("module_identity") != mapped_mod
                        or rec.get("module_identity_complete") is not True
                        or rec.get("process_outcome") != "emitted"
                        # EPIC000 A3 follow-up (a): the receipt's declared
                        # proof-body policy must match what this run
                        # requested from the exporter.
                        or rec.get("proof_body_policy")
                            != ("included" if include_proofs else "omitted")
                        or rec.get("theorem_body_is_extracted_proof")
                            is not include_proofs
                        or type(emitted) is not int or emitted < 0
                        # SHA-256 provenance recomputed here, not trusted.
                        or provenance_problems(rec, mapped_mod, artifact,
                                               allow_truncated=True)):
                    invalid_receipts += 1
                    continue
                is_trunc = rec.get("truncation") is not False
                zero_emitted_modules += emitted == 0
                truncated_modules += is_trunc
                st = module_stats[mapped_mod]
                st["receipts_seen"] += 1
                st["receipt_records_seen"] += emitted
                st["truncated"] |= is_trunc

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
                if invalid_receipts:
                    reasons.append(f"invalid-batch-receipts-{invalid_receipts}")
                if st["receipts_seen"] != 1:
                    reasons.append(f"expected-one-receipt-got-{st['receipts_seen']}")
                if st["accepted_records"] != st["receipt_records_seen"]:
                    reasons.append("receipt-record-count-mismatch")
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
    modules_exported = [mod for mod, st in module_stats.items() if st["receipts_seen"] > 0 or st["accepted_records"] > 0]

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    modules_missing_receipt = sum(st["receipts_seen"] == 0 for st in module_stats.values())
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
