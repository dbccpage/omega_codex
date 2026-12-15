"""Read-only live PostgreSQL baseline census and infrastructure audit.

Connects strictly read-only via ``library_reader.connect_read_only``. Never prints
credentials or connection strings. Never substitutes historical document counts
for live database counts: if PostgreSQL is unreachable, emits a fail-closed
``PG_UNAVAILABLE`` receipt with service status and re-run instructions.
"""

from __future__ import annotations

import argparse
import json
import sqlite3
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import normalize_pg_uri
from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader import (
    PINNED_MODEL,
    connect_read_only,
    resolve_uri,
)

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_OUT = Path(__file__).resolve().parent / "receipts" / "baseline_census_receipt.json"
LOCAL_SQLITE_CACHE = REPO_ROOT / "apps" / "codex_search" / "omega_memory.sqlite3"


def _git_head(root: Path = REPO_ROOT) -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout.strip() or "unknown"


def _safe_target_info(uri: str | None) -> dict[str, Any]:
    try:
        raw = normalize_pg_uri(resolve_uri(uri, root=REPO_ROOT))
        parsed = urlparse(raw)
        return {
            "configured": True,
            "scheme": parsed.scheme,
            "host": parsed.hostname,
            "port": parsed.port or 5432,
            "database": (parsed.path or "").lstrip("/"),
        }
    except Exception as exc:
        return {"configured": False, "error": type(exc).__name__}


def _windows_pg_service_status() -> dict[str, Any]:
    if sys.platform != "win32":
        return {"platform": sys.platform, "checked": False}
    proc = subprocess.run(
        [
            "powershell",
            "-NoProfile",
            "-Command",
            "Get-Service *postgres* -ErrorAction SilentlyContinue | Select-Object Name, Status, StartType | ConvertTo-Json -Compress",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    raw = proc.stdout.strip()
    if not raw:
        return {"platform": "win32", "services": []}
    try:
        parsed = json.loads(raw)
        services = parsed if isinstance(parsed, list) else [parsed]
        normalized = []
        for svc in services:
            status_val = svc.get("Status")
            status_map = {1: "Stopped", 2: "StartPending", 3: "StopPending", 4: "Running"}
            start_map = {2: "Automatic", 3: "Manual", 4: "Disabled"}
            normalized.append(
                {
                    "name": svc.get("Name"),
                    "status": status_map.get(status_val, str(status_val)),
                    "start_type": start_map.get(svc.get("StartType"), str(svc.get("StartType"))),
                }
            )
        return {"platform": "win32", "services": normalized}
    except json.JSONDecodeError:
        return {"platform": "win32", "raw": raw}


def _sqlite_cache_summary(db_path: Path = LOCAL_SQLITE_CACHE) -> dict[str, Any]:
    if not db_path.is_file():
        return {"present": False, "path": str(db_path.relative_to(REPO_ROOT)).replace("\\", "/")}
    uri = f"file:{db_path.as_posix()}?mode=ro"
    conn = sqlite3.connect(uri, uri=True)
    try:
        tables = [
            r[0]
            for r in conn.execute(
                "SELECT name FROM sqlite_master WHERE type IN ('table', 'view') ORDER BY name"
            ).fetchall()
        ]
        snapshots: list[dict[str, Any]] = []
        if "snapshots" in tables:
            cols = [r[1] for r in conn.execute("PRAGMA table_info(snapshots)").fetchall()]
            rows = conn.execute("SELECT * FROM snapshots ORDER BY rowid DESC LIMIT 5").fetchall()
            snapshots = [dict(zip(cols, row)) for row in rows]
        counts: dict[str, int] = {}
        for tbl in ("snapshots", "result_cards", "term_versions", "claim_versions"):
            if tbl in tables:
                counts[tbl] = int(conn.execute(f"SELECT count(*) FROM {tbl}").fetchone()[0])
        return {
            "present": True,
            "path": str(db_path.relative_to(REPO_ROOT)).replace("\\", "/"),
            "byte_size": db_path.stat().st_size,
            "tables": tables,
            "counts": counts,
            "recent_snapshots": snapshots,
            "note": "Offline SQLite DAG cache only; not a substitute for live PostgreSQL omega_library/omega_memory.",
        }
    finally:
        conn.close()


def collect_live_census(*, uri: str | None = None) -> dict[str, Any]:
    """Run read-only live PostgreSQL baseline census across omega_library and omega_memory."""
    target = _safe_target_info(uri)
    receipt: dict[str, Any] = {
        "schema": "aleph_baseline_census_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": _git_head(),
        "pinned_expected_model": PINNED_MODEL,
        "postgres_target": target,
        "windows_postgres_services": _windows_pg_service_status(),
        "offline_sqlite_cache": _sqlite_cache_summary(),
    }

    try:
        with connect_read_only(uri) as conn:
            db_name = conn.execute("SELECT current_database()").fetchone()[0]
            db_bytes = int(conn.execute("SELECT pg_database_size(current_database())").fetchone()[0])
            extensions = [
                {"name": r[0], "version": r[1]}
                for r in conn.execute(
                    "SELECT extname, extversion FROM pg_extension ORDER BY extname"
                ).fetchall()
            ]
            schemas = [
                r[0]
                for r in conn.execute(
                    "SELECT schema_name FROM information_schema.schemata "
                    "WHERE schema_name IN ('omega_library', 'omega_memory') ORDER BY schema_name"
                ).fetchall()
            ]

            omega_library: dict[str, Any] = {"present": "omega_library" in schemas}
            if omega_library["present"]:
                works_by_kind = [
                    {"kind": r[0], "count": int(r[1])}
                    for r in conn.execute(
                        "SELECT kind, count(*) FROM omega_library.work GROUP BY kind ORDER BY kind"
                    ).fetchall()
                ]
                counts_row = conn.execute(
                    """
                    SELECT
                        (SELECT count(*) FROM omega_library.work),
                        (SELECT count(*) FROM omega_library.span),
                        (SELECT count(*) FROM omega_library.text_body),
                        (SELECT count(*) FROM omega_library.embedding),
                        (SELECT count(*) FROM omega_library.embed_job),
                        (SELECT count(*) FROM omega_library.embed_claim)
                    """
                ).fetchone()
                models = [
                    {"model_id": int(r[0]), "model_name": r[1], "dim": int(r[2])}
                    for r in conn.execute(
                        "SELECT model_id, model_name, dim FROM omega_library.model ORDER BY model_id"
                    ).fetchall()
                ]
                emb_by_model = [
                    {"model_id": int(r[0]), "count": int(r[1])}
                    for r in conn.execute(
                        "SELECT model_id, count(*) FROM omega_library.embedding GROUP BY model_id ORDER BY model_id"
                    ).fetchall()
                ]
                indexes = [
                    {"table": r[0], "index": r[1], "definition": r[2]}
                    for r in conn.execute(
                        "SELECT tablename, indexname, indexdef FROM pg_indexes "
                        "WHERE schemaname = 'omega_library' ORDER BY tablename, indexname"
                    ).fetchall()
                ]
                sizes = [
                    {
                        "relation": r[0],
                        "total_bytes": int(r[1]),
                        "table_bytes": int(r[2]),
                        "index_bytes": int(r[3]),
                    }
                    for r in conn.execute(
                        """
                        SELECT
                            c.relname,
                            pg_total_relation_size(c.oid),
                            pg_relation_size(c.oid),
                            pg_indexes_size(c.oid)
                        FROM pg_class c
                        JOIN pg_namespace n ON n.oid = c.relnamespace
                        WHERE n.nspname = 'omega_library' AND c.relkind IN ('r', 'p')
                        ORDER BY pg_total_relation_size(c.oid) DESC
                        """
                    ).fetchall()
                ]
                omega_library.update(
                    {
                        "works_total": int(counts_row[0]),
                        "works_by_kind": works_by_kind,
                        "spans_total": int(counts_row[1]),
                        "distinct_text_hashes": int(counts_row[2]),
                        "embeddings_total": int(counts_row[3]),
                        "embeddings_by_model": emb_by_model,
                        "pending_embed_jobs": int(counts_row[4]),
                        "pending_embed_claims": int(counts_row[5]),
                        "installed_models": models,
                        "model_matches_pinned": any(
                            m["model_name"] == PINNED_MODEL and m["dim"] == 384 for m in models
                        ),
                        "indexes": indexes,
                        "relation_sizes": sizes,
                    }
                )

            omega_memory: dict[str, Any] = {"present": "omega_memory" in schemas}
            if omega_memory["present"]:
                mem_tables = [
                    r[0]
                    for r in conn.execute(
                        "SELECT table_name FROM information_schema.tables "
                        "WHERE table_schema = 'omega_memory' ORDER BY table_name"
                    ).fetchall()
                ]
                mem_indexes = [
                    {"table": r[0], "index": r[1], "definition": r[2]}
                    for r in conn.execute(
                        "SELECT tablename, indexname, indexdef FROM pg_indexes "
                        "WHERE schemaname = 'omega_memory' ORDER BY tablename, indexname"
                    ).fetchall()
                ]
                mem_sizes = [
                    {"relation": r[0], "total_bytes": int(r[1])}
                    for r in conn.execute(
                        """
                        SELECT c.relname, pg_total_relation_size(c.oid)
                        FROM pg_class c
                        JOIN pg_namespace n ON n.oid = c.relnamespace
                        WHERE n.nspname = 'omega_memory' AND c.relkind IN ('r', 'p')
                        ORDER BY pg_total_relation_size(c.oid) DESC
                        """
                    ).fetchall()
                ]
                snapshots: list[dict[str, Any]] = []
                if "snapshots" in mem_tables:
                    rows = conn.execute(
                        "SELECT * FROM omega_memory.snapshots ORDER BY 1 DESC LIMIT 10"
                    ).fetchall()
                    cols = [desc[0] for desc in conn.execute("SELECT * FROM omega_memory.snapshots LIMIT 0").description]
                    snapshots = [
                        {c: (v.isoformat() if hasattr(v, "isoformat") else v) for c, v in zip(cols, r)}
                        for r in rows
                    ]
                omega_memory.update(
                    {
                        "tables": mem_tables,
                        "indexes": mem_indexes,
                        "relation_sizes": mem_sizes,
                        "recent_dag_snapshots": snapshots,
                    }
                )

            active_processes = [
                {
                    "pid": int(r[0]),
                    "application_name": r[1],
                    "state": r[2],
                    "wait_event_type": r[3],
                    "query_prefix": (r[4] or "")[:160],
                }
                for r in conn.execute(
                    """
                    SELECT pid, application_name, state, wait_event_type, query
                    FROM pg_stat_activity
                    WHERE datname = current_database()
                      AND pid <> pg_backend_pid()
                      AND state <> 'idle'
                    ORDER BY pid
                    """
                ).fetchall()
            ]

        receipt.update(
            {
                "status": "PASS",
                "database": db_name,
                "database_bytes": db_bytes,
                "extensions": extensions,
                "omega_library": omega_library,
                "omega_memory": omega_memory,
                "active_db_processes": active_processes,
            }
        )
    except Exception as exc:
        receipt.update(
            {
                "status": "PG_UNAVAILABLE",
                "error_type": type(exc).__name__,
                "error_message": str(exc),
                "omega_library": None,
                "omega_memory": None,
                "rerun_instructions": (
                    "Start local PostgreSQL service (`Start-Service postgresql-x64-19` as Administrator) "
                    "and re-run: py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.census "
                    "--out omega_engine_applications/omega_codex_apps/codex_search/discovery/receipts/baseline_census_receipt.json"
                ),
            }
        )
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Live read-only PostgreSQL baseline census")
    parser.add_argument("--postgres-uri", default=None)
    parser.add_argument("--out", default=str(DEFAULT_OUT))
    args = parser.parse_args(argv)

    receipt = collect_live_census(uri=args.postgres_uri)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"status": receipt["status"], "out": str(out_path)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

