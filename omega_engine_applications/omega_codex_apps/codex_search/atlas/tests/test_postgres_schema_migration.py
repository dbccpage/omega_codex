"""Tests for PostgreSQL schema upgrade, database isolation, and repeat-application idempotency."""

from __future__ import annotations

import importlib.util
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import MagicMock, patch

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import build_memory_parser
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import SnapshotRevision
from omega_engine_applications.omega_codex_apps.codex_search.atlas.verify_postgres_schema_migration import (
    CURRENT_SCHEMA_PATH,
    PRE_TAXONOMY_SCHEMA_PATH,
    run_migration_verification_on_uri,
    run_negative_control_mutations_on_uri,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.verify_postgres_schema_migration import (
    main as verifier_cli_main,
)

VERIFIER_SCRIPT = Path(__file__).resolve().parents[1] / "verify_postgres_schema_migration.py"
WORKFLOW_DOC = Path(__file__).resolve().parents[2] / "GEMINI_RESEARCH_MEMORY_WORKFLOW.md"
REPO_ROOT = Path(__file__).resolve().parents[5]


def _has_pgserver_and_psycopg() -> bool:
    return importlib.util.find_spec("pgserver") is not None and importlib.util.find_spec("psycopg") is not None


class PostgresSchemaMigrationTests(unittest.TestCase):
    def test_pinned_pre_taxonomy_fixture_and_current_schema_invariants(self) -> None:
        self.assertTrue(PRE_TAXONOMY_SCHEMA_PATH.is_file(), f"Missing fixture: {PRE_TAXONOMY_SCHEMA_PATH}")
        pre_sql = PRE_TAXONOMY_SCHEMA_PATH.read_text(encoding="utf-8")
        cur_sql = CURRENT_SCHEMA_PATH.read_text(encoding="utf-8")

        self.assertNotIn("primary_subject_code", pre_sql)
        self.assertNotIn("claim_subjects", pre_sql)

        self.assertIn("ROW_NUMBER() OVER (ORDER BY created_at ASC, snapshot_revision ASC) AS assigned_seq", cur_sql)
        self.assertIn("ORDER BY s.created_at DESC, s.snapshot_seq DESC, s.snapshot_revision DESC", cur_sql)
        self.assertIn("CREATE OR REPLACE FUNCTION omega_memory.hybrid_search_claims_filtered(", cur_sql)
        self.assertIn("GRANT ALL PRIVILEGES ON ALL SEQUENCES IN SCHEMA omega_memory TO service_role", cur_sql)
        self.assertIn("CREATE POLICY service_role_all_%I ON omega_memory.%I FOR ALL TO service_role", cur_sql)

    def test_direct_target_mode_refuses_existing_omega_memory_without_dropping(self) -> None:
        """PR #572 review regression 1 (mocked connection check, runs in every environment):
        When `--use-empty-target-db` is passed against a database whose `information_schema.schemata`
        reports `omega_memory` exists, the verifier MUST refuse with `RuntimeError` before issuing ANY `DROP`.
        """
        fake_conn = MagicMock()
        executed_sql: list[str] = []

        def fake_execute(query: object, *args: object, **kwargs: object) -> MagicMock:
            del args, kwargs
            q_str = str(query)
            executed_sql.append(q_str)
            res = MagicMock()
            res.fetchone.return_value = (True,)
            return res

        fake_conn.execute.side_effect = fake_execute
        fake_ctx = MagicMock()
        fake_ctx.__enter__.return_value = fake_conn
        fake_ctx.__exit__.return_value = False

        fake_psycopg = MagicMock()
        fake_psycopg.connect.return_value = fake_ctx

        with (
            patch.dict("sys.modules", {"psycopg": fake_psycopg}),
            self.assertRaisesRegex(RuntimeError, "Refusing to run destructive fixture verification"),
        ):
            verifier_cli_main(["--postgres-uri", "postgresql://localhost/existing_db", "--use-empty-target-db"])

        self.assertEqual(len(executed_sql), 1)
        self.assertIn("information_schema.schemata", executed_sql[0])
        self.assertFalse(any("DROP" in s.upper() for s in executed_sql))

    def test_workflow_doc_commands_and_licensing_match_repository(self) -> None:
        """PR #572 review regressions 3, 4, and Round-2 P3 nits:
        - `GEMINI_RESEARCH_MEMORY_WORKFLOW.md` must never pass `--snapshot HEAD` to `omega_memory.py`.
        - Its documented `embedding-delta` command must parse cleanly with valid hex `--from-snapshot`.
        - It must cite Apache License 2.0 (`../../LICENSE`) for `omega_codex` separately from `anomalon`'s
          `PolyForm-Noncommercial-1.0.0`, and every relative Markdown link in `omega_engine_applications/omega_codex_apps/codex_search` docs must resolve.
        - It must document four negative-control schema mutations matching the verifier's mutation suite.
        """
        doc = WORKFLOW_DOC.read_text(encoding="utf-8")
        self.assertNotIn("--snapshot HEAD", doc)
        self.assertNotIn("--snapshot <HEAD>", doc)
        self.assertIn("Apache License 2.0", doc)
        self.assertIn("PolyForm-Noncommercial-1.0.0", doc)
        self.assertIn("[LICENSE](../../LICENSE)", doc)
        self.assertNotIn("[LICENSE](../LICENSE)", doc)
        self.assertIn("four negative-control schema mutations", doc)
        self.assertNotIn("three negative-control", doc)

        link_pattern = re.compile(r"(?<!!)\[[^\]]+\]\(([^)]+)\)")
        for md_path in (
            WORKFLOW_DOC,
            WORKFLOW_DOC.parent / "README.md",
            WORKFLOW_DOC.parent / "atlas" / "README.md",
        ):
            md_text = md_path.read_text(encoding="utf-8")
            for raw_target in link_pattern.findall(md_text):
                target = raw_target.strip().split()[0]
                if target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                rel_path = target.split("#", 1)[0]
                if not rel_path:
                    continue
                resolved = (md_path.parent / rel_path).resolve()
                self.assertTrue(
                    resolved.exists(),
                    f"Broken relative link in {md_path.relative_to(REPO_ROOT)}: {raw_target!r} -> {resolved}",
                )

        parser = build_memory_parser()
        args = parser.parse_args(["embedding-delta", "--from-snapshot", "d023168a7", "--limit", "50"])
        self.assertTrue(SnapshotRevision.parse(args.from_snapshot).is_ok)
        self.assertIsNone(args.snapshot)

    def test_live_postgres_upgrade_isolation_reapply_and_negative_controls(self) -> None:
        pg_uri = os.environ.get("OMEGA_TEST_POSTGRES_URI", "").strip()
        if pg_uri:
            report = run_migration_verification_on_uri(pg_uri, use_target_db_directly=False)
            report["negative_controls_caught"] = run_negative_control_mutations_on_uri(
                pg_uri, use_target_db_directly=False
            )
        elif _has_pgserver_and_psycopg():
            import pgserver
            import psycopg

            tmp_dir = Path(tempfile.mkdtemp(prefix="omega_pg_unit_"))
            try:
                with pgserver.get_server(tmp_dir) as server:
                    base_uri = server.get_uri()
                    # Seed a sentinel `omega_memory` schema in the base URI to prove URI mode leaves it untouched
                    with psycopg.connect(base_uri, autocommit=True) as conn:
                        conn.execute("CREATE SCHEMA omega_memory;")
                        conn.execute("CREATE TABLE omega_memory.sentinel (tag TEXT PRIMARY KEY);")
                        conn.execute("INSERT INTO omega_memory.sentinel VALUES ('do_not_erase');")

                    # Direct mode on populated DB must refuse without touching sentinel
                    with self.assertRaisesRegex(RuntimeError, "Refusing to run destructive fixture verification"):
                        run_migration_verification_on_uri(base_uri, use_target_db_directly=True)

                    # Default isolated URI mode + negative controls must succeed while preserving sentinel
                    report = run_migration_verification_on_uri(base_uri, use_target_db_directly=False)
                    report["negative_controls_caught"] = run_negative_control_mutations_on_uri(
                        base_uri, use_target_db_directly=False
                    )

                    with psycopg.connect(base_uri, autocommit=True) as conn:
                        sentinel_rows = conn.execute("SELECT tag FROM omega_memory.sentinel").fetchall()
                        self.assertEqual(sentinel_rows, [("do_not_erase",)])

                    # Also verify direct mode on an empty DB cleans up `omega_memory` after negative-control mutations
                    from omega_engine_applications.omega_codex_apps.codex_search.atlas.verify_postgres_schema_migration import (
                        _create_temp_database,
                        _drop_temp_database,
                    )

                    empty_db, empty_uri = _create_temp_database(base_uri, "omega_pg_empty_direct")
                    try:
                        caught_direct = run_negative_control_mutations_on_uri(
                            empty_uri, use_target_db_directly=True
                        )
                        self.assertEqual(len(caught_direct), 4)
                        with psycopg.connect(empty_uri, autocommit=True) as conn:
                            leftover = conn.execute(
                                "SELECT EXISTS (SELECT 1 FROM information_schema.schemata WHERE schema_name = 'omega_memory')"
                            ).fetchone()[0]
                            self.assertFalse(leftover, "Mutated omega_memory schema must not remain after direct check")
                    finally:
                        _drop_temp_database(base_uri, empty_db)
            finally:
                shutil.rmtree(tmp_dir, ignore_errors=True)
        else:
            uv_bin = shutil.which("uv")
            if uv_bin is None:
                self.skipTest("Neither pgserver/psycopg nor uv is installed on this host")
            # Run this same unittest file inside `uv` so BOTH the sentinel isolation test AND all 4 mutations execute!
            cmd = [
                uv_bin,
                "run",
                "--offline",
                "--python",
                "3.12",
                "--with",
                "pgserver",
                "--with",
                "psycopg[binary]",
                "python",
                "-m",
                "unittest",
                "omega_engine_applications.omega_codex_apps.codex_search.atlas.tests.test_postgres_schema_migration",
                "-v",
            ]
            proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)
            if proc.returncode != 0:
                cmd_online = [arg for arg in cmd if arg != "--offline"]
                proc = subprocess.run(cmd_online, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
            self.assertIn("OK", proc.stderr + proc.stdout)
            return

        self.assertEqual(report["status"], "PASS")
        self.assertNotEqual(report["pre_upgrade_fts_attnum"], report["pass1_fts_attnum"])
        self.assertEqual(report["pass1_fts_attnum"], report["pass2_fts_attnum"])
        self.assertTrue(report["tracked_index_oids_stable_across_reapply"])
        self.assertTrue(report["planner_index_capable_with_seqscan_off"])
        self.assertEqual(
            report["legacy_snapshot_preserved_after_pre_upgrade_update"],
            "ffffffffffffffffffffffffffffffffffffffff",
        )
        self.assertEqual(report["post_migration_snapshot_resolved"], "16be518603589ed8c2fe41f70e364b0760d57b91")
        self.assertEqual(report["lexical_branch_subject_filtered_hit"], "DER-206")
        self.assertEqual(report["vector_branch_subject_filtered_hits"], ["DER-39", "DER-206"])
        self.assertTrue(report["role_attributes_verified_non_bypass"])
        self.assertEqual(
            sorted(report["negative_controls_caught"].keys()),
            [
                "missing_fts_upgrade_guard",
                "missing_snapshot_seq_tiebreaker",
                "unbackfilled_legacy_heap_order",
                "unconditional_reapply_drop",
            ],
        )


if __name__ == "__main__":
    unittest.main()
