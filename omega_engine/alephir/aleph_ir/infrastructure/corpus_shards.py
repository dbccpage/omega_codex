"""Corpus shard builds (infrastructure). Layer: infrastructure. Owns per-shard inventory runs, build records and export-receipt checks. Hashes here are indexes, not proof.

AuthorityEffect: None.
"""
from __future__ import annotations

import ctypes
import ctypes.wintypes as wintypes
import hashlib
import json
import os
from contextlib import closing
import sqlite3
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from ..infrastructure import engine_client
from ..infrastructure.inventory_store import Inventory


from .corpus_export import export_oleans_batched
from .corpus_oleans import EXPORT_IR_LEAN, OleanPair, REPO_ROOT, _sha256_file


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


def _canonical_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def _digest(value: Any) -> str:
    return hashlib.sha256(_canonical_json(value).encode("utf-8")).hexdigest()


def _artifact_hash(path: Path) -> str:
    # Private/server data can affect proof export and kernel replay.
    return _digest({
        suffix: _sha256_file(part) if part.is_file() else None
        for suffix in ("", ".server", ".private")
        for part in (Path(str(path) + suffix),)
    })


def _module_pairs(spec: dict[str, Any]) -> list[OleanPair]:
    from ..infrastructure.verify_env import _module_relpath
    from ..infrastructure.verify_names import validate_name

    sources = Path(spec["source_root"]).resolve()
    artifacts = Path(spec["artifact_root"]).resolve()
    modules = spec["modules"]
    if not modules or len(modules) != len(set(modules)):
        raise ValueError("modules must be a nonempty list of unique names")
    pairs = []
    for module in modules:
        validate_name(module, "module")
        source = (sources / _module_relpath(module, ".lean")).resolve()
        artifact = (artifacts / _module_relpath(module, ".olean")).resolve()
        if not source.is_relative_to(sources) or not artifact.is_relative_to(artifacts):
            raise ValueError(f"module path escapes its root: {module}")
        pairs.append(OleanPair(module, artifact, source))
    return pairs


def _environment(spec: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    lean = Path(spec["lean_bin"]).resolve(strict=True)
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    expected = spec["toolchain"].rsplit(":v", 1)[-1]
    if not version.startswith(f"Lean (version {expected},"):
        raise ValueError(f"expected Lean {expected}, received {version}")
    prefix = Path(subprocess.check_output([str(lean), "--print-prefix"], text=True).strip())
    runtime = prefix / "lib" / "lean" / ("libleanshared.dll" if os.name == "nt" else "libleanshared.so")
    info = {
        "compiler": version,
        "compiler_sha256": _sha256_file(lean),
        "runtime_sha256": _sha256_file(runtime) if runtime.is_file() else None,
        "snapshot": spec["snapshot"],
        "dependency_snapshot": spec.get("dependency_snapshot", {}),
        "lean_path": [str(Path(root).resolve()) for root in spec.get("lean_path", [])],
    }
    return _digest(info), info


def record_build(spec: dict[str, Any], evidence: str) -> dict[str, Any]:
    """Seal source and artifact bytes from a caller-identified build or release."""
    if not evidence.strip():
        raise ValueError("build evidence is required")
    environment, info = _environment(spec)
    modules = {}
    for pair in _module_pairs(spec):
        if pair.source_path.is_file() and pair.olean_path.is_file():
            modules[pair.module] = {
                "source_sha256": _sha256_file(pair.source_path),
                "artifact_sha256": _artifact_hash(pair.olean_path),
            }
    return {
        "environment_sha256": environment,
        "environment": info,
        "evidence": evidence,
        "modules": modules,
    }


def _ensure_export_receipts(db: sqlite3.Connection) -> None:
    # Older receipts did not identify policy membership at declaration level.
    # Keep those receipts as history and certify membership by re-ingesting.
    db.executescript("""
        CREATE TABLE IF NOT EXISTS corpus_module_export_receipt(
            environment_sha256 TEXT, package TEXT, module TEXT, source_sha256 TEXT,
            artifact_sha256 TEXT, policy_sha256 TEXT, status TEXT, receipt_json TEXT,
            PRIMARY KEY(environment_sha256,package,module,source_sha256,artifact_sha256,policy_sha256)
        );
        CREATE TABLE IF NOT EXISTS corpus_declaration_export(
            decl_id INTEGER NOT NULL REFERENCES declaration(id),
            policy_sha256 TEXT NOT NULL,
            PRIMARY KEY(decl_id, policy_sha256)
        );
    """)


def _export_member_count(db, environment, package, module, source, artifact, policy):
    if db.execute("SELECT 1 FROM sqlite_master WHERE name='declaration'").fetchone() is None:
        return 0
    return db.execute("""
        SELECT count(*) FROM declaration d JOIN module_build m ON m.id=d.module_build_id
        JOIN corpus_declaration_export e ON e.decl_id=d.id
        WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.module=? AND m.package=?
        AND m.source_sha256=? AND m.import_closure_digest=? AND e.policy_sha256=?
    """, (module, package, source, f"build/v1:{environment}:{artifact}", policy)).fetchone()[0]


def ingest_shard(
    db_path: Path, spec: dict[str, Any], build: dict[str, Any], work_dir: Path,
    *, include_proofs: bool = False, max_body_nodes: int = 0, chunk_size: int = 8,
) -> dict[str, Any]:
    """Resume ingestion with a receipt per verified artifact and export policy."""
    if chunk_size < 1 or max_body_nodes < 0:
        raise ValueError("chunk_size must be positive and max_body_nodes must be nonnegative")
    work_dir.mkdir(parents=True, exist_ok=True)
    db_path.parent.mkdir(parents=True, exist_ok=True)
    environment, info = _environment(spec)
    if build.get("environment_sha256") != environment or not build.get("evidence"):
        raise ValueError("build manifest does not match the selected Lean environment")
    pairs = _module_pairs(spec)
    export_policy = {
        "exporter_sha256": _sha256_file(EXPORT_IR_LEAN),
        "include_theorem_proofs": include_proofs,
        "max_body_nodes": max_body_nodes,
    }
    policy = _digest(export_policy)
    with closing(sqlite3.connect(db_path, timeout=30)) as db, db:
        _ensure_export_receipts(db)
        entries = {}
        pending = []
        for pair in pairs:
            evidence = build["modules"].get(pair.module)
            row = {"module": pair.module, "source": str(pair.source_path),
                   "artifact": str(pair.olean_path), "stages": ["DISCOVERED"]}
            entries[pair.module] = row
            if not pair.source_path.is_file():
                row.update(status="BLOCKED", reason="source-missing")
                continue
            source = _sha256_file(pair.source_path)
            row.update(source_sha256=source)
            row["stages"].append("SOURCE_INVENTORIED")
            if not pair.olean_path.is_file() or evidence is None:
                row.update(status="BLOCKED", reason="artifact-or-build-receipt-missing")
                continue
            artifact = _artifact_hash(pair.olean_path)
            if evidence != {"source_sha256": source, "artifact_sha256": artifact}:
                row.update(status="BLOCKED", reason="source-or-artifact-digest-mismatch")
                continue
            row.update(artifact_sha256=artifact, environment_sha256=environment)
            row["stages"].append("BUILD_VERIFIED")
            prior = db.execute(
                """SELECT receipt_json FROM corpus_module_export_receipt WHERE
                   environment_sha256=? AND package=? AND module=? AND source_sha256=?
                   AND artifact_sha256=? AND policy_sha256=? AND status='INGESTED'""",
                (environment, spec["package"], pair.module, source, artifact, policy),
            ).fetchone()
            if prior is not None:
                cached = json.loads(prior[0])
                if _export_member_count(db, environment, spec["package"], pair.module,
                                        source, artifact, policy) == cached["export"]["accepted_records"]:
                    entries[pair.module] = {**cached, "resumed": True}
                    continue
            pending.append(pair)

        def run_batch(batch):
            provenance = {
                pair.module: {
                    **{key: entries[pair.module][key]
                       for key in ("source_sha256", "environment_sha256", "artifact_sha256")},
                    "export_policy_sha256": policy,
                }
                for pair in batch
            }
            with tempfile.TemporaryDirectory(dir=work_dir) as tmp:
                output = Path(tmp) / "export.jsonl"
                export = export_oleans_batched(
                    batch, output, toolchain=spec["toolchain"], lean_bin=spec["lean_bin"],
                    include_proofs=include_proofs, max_body_nodes=max_body_nodes,
                    chunk_size=chunk_size, build_provenance=provenance,
                )
                if not export["export_complete"] and len(batch) > 1:
                    # Retry independent artifacts so one broken artifact cannot hide siblings.
                    for pair in batch:
                        run_batch([pair])
                    return
                ingest = None
                ingest_error = None
                if export["export_complete"] and all(
                    _artifact_hash(pair.olean_path) == provenance[pair.module]["artifact_sha256"]
                    and _sha256_file(pair.source_path) == provenance[pair.module]["source_sha256"]
                    for pair in batch
                ):
                    if export["records_emitted"]:
                        try:
                            response = engine_client.ingest(
                                db_path, output, compiler=info["compiler"], package=spec["package"],
                                exporter=f"ExportIR:{export_policy['exporter_sha256']}",
                                proof_body_policy=_canonical_json(export_policy), timeout_s=900,
                            )
                        except (engine_client.EngineClientError, subprocess.TimeoutExpired, OSError) as exc:
                            ingest_error = str(exc)
                        else:
                            if response.outcome == "accepted":
                                ingest = response.payload
                            else:
                                ingest_error = response.payload
                    else:
                        response = engine_client.backfill(db_path)
                        if response.outcome == "accepted":
                            ingest = {"declarations_seen": 0}
                        else:
                            ingest_error = response.payload
                if ingest_error is not None and len(batch) > 1:
                    for pair in batch:
                        run_batch([pair])
                    return
                for pair in batch:
                    row = entries[pair.module]
                    rec = export["module_reconciliation"][pair.module]
                    row["export"] = rec
                    row["export_batch_elapsed_ms"] = export["export_elapsed_ms"]
                    if export["failed_batches"]:
                        row["failed_export_batches"] = export["failed_batches"]
                    if ingest_error is not None:
                        row["ingest_error"] = ingest_error
                    if rec["complete"]:
                        row["stages"].append("EXPORTED")
                    member_count = _export_member_count(db, environment, spec["package"], pair.module,
                                                        row["source_sha256"], row["artifact_sha256"], policy)
                    if (ingest and ingest["declarations_seen"] == export["records_emitted"]
                            and member_count == rec["accepted_records"]):
                        row["stages"].append("INGESTED")
                        row["status"] = "INGESTED"
                        row["ingest_batch"] = ingest
                    else:
                        row.update(status="PARTIAL", reason=export["incomplete_module_receipts"]
                                   or "ingest-incomplete-or-input-changed")
                    with db:
                        db.execute(
                            """INSERT INTO corpus_module_export_receipt VALUES (?,?,?,?,?,?,?,?)
                               ON CONFLICT DO UPDATE SET status=excluded.status,receipt_json=excluded.receipt_json
                               WHERE corpus_module_export_receipt.status!='INGESTED' OR excluded.status='INGESTED'""",
                            (environment, spec["package"], pair.module, row["source_sha256"],
                             row["artifact_sha256"], policy, row["status"], _canonical_json(row)),
                        )

        for start in range(0, len(pending), chunk_size):
            run_batch(pending[start:start + chunk_size])
    return {
        "package": spec["package"], "environment_sha256": environment,
        "environment": info, "proof_policy": export_policy, "policy_sha256": policy,
        "build_evidence": build["evidence"], "modules": list(entries.values()),
    }
