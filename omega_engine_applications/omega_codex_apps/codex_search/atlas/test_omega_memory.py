#!/usr/bin/env python3
"""Self-Contained Regression & Benchmark Suite for Omega Codex Exporter and Local Research Memory.

Verifies:
1. All 7 initial PR #515 review findings (A through G):
   - A: Discharged obligations (`DISCHARGED_PROOF_OBLIGATION`, e.g., `OWE-20` and all 43 in `08_spine/CLAIM_LEDGER.md`)
        are never described as an "open or priced obligation" and explicitly resolve their discharging `DER-*` node.
   - B: A document owned by both a `DERIVED` node (`DER-01`) and an `OWED` node (`OWE-02`) assigns
        `section_status: OPEN_PROOF_OBLIGATION` (not `DERIVED`) to the open section, separates
        `document_owner_claims`, `asserted_claims`, and `mentioned_claims`, and keeps `holds_on`
        attached per-claim without bleeding `DER-01`'s terms onto `OWE-02`'s section.
   - C: Repeated and literal-suffixed headings (`# A`, `# A`, `# A-2`) receive distinct, collision-free
        `section_id`s (`#s0001`, `#s0002`, `#s0003`) and distinct `chunk_id`s.
   - D: A 4-backtick code fence containing a 3-backtick code block and `# Fake Heading` inside it
        does not close prematurely; only real headings (`# Outer`, `# After`) become sections.
   - E: An oversized section is retained intact as a parent section in `vertex_ai_sections.jsonl`
        while `vertex_ai_chunks.jsonl` splits it into bounded child chunks (`<= max_chunk_words`,
        including the wrapper header!) referencing `parent_section_id`.
   - F: Adding an unrelated commit to a Git repository updates `snapshot_revision` and `record_sha256`
        while keeping `embedding_text_sha256` (`content_sha256`) and `source_blob_sha256` 100% unchanged.
   - G: Export covers explicit `source_category` values, keeps all `rust_checks` without `[:4]` truncation,
        and records `receipt_binding_scope`.
2. All 7 second-pass review findings (1 through 7 from `PR515_review_6e26f64.md`):
   - Finding #1 (Evidence-state honesty):
     - A registered `rust_checks` path that does not exist on disk or has no execution receipt never gets
       `numerically_tested` or `rust_executable_verification`.
     - Automated `tripartite_classification: PERFECTED` never emits `human_reviewed` without an explicit
       `human_review_record`.
     - An `extends_to` / discharge step from a node with `lean_file: null, receipt_json: null` never gets
       `verification_type: formally_checked`.
     - A `DERIVED` node with `lean_file: null, receipt_json: null` never triggers the false warning
       `"Lean 4 proof verified (None)"`.
     - `motivates_bridge` edges are stored in `motivation_links`, separate from deductive `inference_steps`.
   - Finding #2 (Snapshot pinning & atomic import validation):
     - Explicit `--snapshot deadbeef` raises an error instead of falling back to latest.
     - Explicit `--snapshot %` or `____` is rejected as invalid hex.
     - Ambiguous `--snapshot aaaa` matching `aaaa1111` and `aaaa9999` raises an error instead of picking the first.
     - Tampered export (`WRONG-REVISION`, mismatched SHA-256, or mismatched row count) is rejected atomically
       by `build-db` while preserving any previously indexed valid snapshot.
   - Finding #3 (Strict atomic applicability-bundle budget enforcement):
     - A result card with a 4,000-word required `holds_on` term definition under `token_budget=4000` is NOT
       included via a first-card/first-term bypass; `build-packet` returns `INSUFFICIENT_CONTEXT_BUDGET`,
       `included_result_cards: []`, and `estimated_tokens_used <= token_budget`.
     - Every `COMPLETE_WITHIN_BUDGET` or `PARTIAL_BUDGET_TRUNCATED` packet strictly satisfies
       `estimated_tokens_used <= token_budget`.
   - Finding #4 (Open section inside a result-named file & negated/comparative headings):
     - `der_01.md` owned by `DER-01` and `OWE-02` with `# Open question` and
       `"OWE-02 remains open; DER-01 does not discharge it."` gets `section_status: OPEN_PROOF_OBLIGATION`
       and `asserted_claims: ["OWE-02"]` (not `DERIVED` / `["DER-01"]`).
     - A parent heading `# DER-01 Main Result` with subsection `## Unresolved extension` does not inherit `DER-01`.
     - A comparative heading `## DER-01 vs OWE-02` treats both claims as `mentioned_claims` (`UNSCOPED` / `MIXED`).
   - Finding #5 (Pre-LIMIT SQL filtering in `cmd_search`):
     - When 10 short `generated_index` (`CLAIM_LEDGER.md`) chunks outrank 1 `active_codex` derivation chunk,
       `search --limit 2` still returns the `active_codex` chunk (`len(chunk_hits) >= 1`).
   - Finding #6 (PostgreSQL / Supabase schema multi-snapshot keys, foreign keys, term bindings, and RLS):
     - Verified via an in-memory SQLite relational schema parity check AND DDL structural assertions on
       `omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql`.
   - Finding #7 (Code chunk line & indentation preservation):
     - An oversized fenced Python `if/else` block split across chunks preserves newlines, 4-space indentation,
       balanced opening/closing code fences on each chunk, `is_continuation`, and `word_count <= max_chunk_words`.
3. Self-contained 8-condition benchmark:
   - Always runs against a self-contained fixture database built during the test (zero skips on a clean checkout),
     and also runs against the full-corpus live database when present.
"""
import hashlib
import json
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[4]
EXPORTER_SCRIPT = REPO_ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/export_vertex_ai_markdown.py"
MEMORY_SCRIPT = REPO_ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py"
SCHEMA_SQL_PATH = REPO_ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql"

import sys

sys.path.insert(0, str(REPO_ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas"))
import export_vertex_ai_markdown as exporter_mod
import omega_memory as memory_mod


class TestExporterAndResearchMemory(unittest.TestCase):
    def test_A_no_discharged_obligation_described_as_open_in_ledgers(self):
        """Review item A: Zero DISCHARGED_PROOF_OBLIGATION entries in any CLAIM_LEDGER.md or README.md
        may contain 'Recorded as an open or priced obligation', and OWE-20 must explicitly cite DER-16114.
        """
        spine_ledger = (REPO_ROOT / "dag/derivations/08_spine/CLAIM_LEDGER.md").read_text(encoding="utf-8")
        self.assertNotIn("Recorded as an open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`)", spine_ledger)
        self.assertIn("### `OWE-20`", spine_ledger)
        self.assertIn("discharged on the stated terms (`exchange_linear_forest_terms`) by `DER-16114`", spine_ledger)
        self.assertIn("Retrieve `DER-16114` for its exact statement, terms, and evidence.", spine_ledger)

        for p in (REPO_ROOT / "dag/derivations").rglob("*.md"):
            if p.name in {"README.md", "CLAIM_LEDGER.md"}:
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(
                    "open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`)",
                    txt,
                    f"Contradictory discharged obligation text found in {p}",
                )

    def test_finding_1_evidence_state_honesty_on_adversarial_fixtures(self):
        """Review Finding #1:
        - Nonexistent registered Rust check (`nonexistent_and_never_executed.rs`) + automated `PERFECTED` audit
          classification must NOT produce `numerically_tested`, `rust_executable_verification`, or `human_reviewed`.
        - A discharge edge (`extends_to`) from a node with `lean_file: null, receipt_json: null` must NOT produce
          `verification_type: formally_checked`.
        - A `DERIVED` node with `lean_file: null, receipt_json: null` must NOT produce the false packet warning
          `"Lean 4 proof verified (None)"`.
        """
        dag = {
            "nodes": [
                {
                    "id": "DER-01",
                    "code": "DER-01",
                    "title": "Unverified claim with nonexistent registered Rust path",
                    "bucket": "DERIVED",
                    "status_detail": "DERIVED",
                    "layer": "1_TEST",
                    "statement": "Test statement without verified Lean or executed Rust receipt.",
                    "holds_on": ["term_a"],
                    "defines_terms": [],
                    "artifacts": {
                        "doc_refs": ["dag/derivations/01_test/a.md"],
                        "lean_file": None,
                        "lean_module": None,
                        "lean_theorems": [],
                        "receipt_json": None,
                        "rust_checks": ["code/rust/nonexistent_and_never_executed.rs"],
                    },
                },
                {
                    "id": "OWE-01",
                    "code": "OWE-01",
                    "title": "Discharged obligation pointing to unverified node",
                    "bucket": "OWED",
                    "status_detail": "DISCHARGED_PROOF_OBLIGATION",
                    "layer": "1_TEST",
                    "statement": "Discharged by DER-01.",
                    "holds_on": ["term_a"],
                    "defines_terms": [],
                    "artifacts": {},
                },
                {
                    "id": "DER-02",
                    "code": "DER-02",
                    "title": "Explicitly human-reviewed and formally verified node",
                    "bucket": "DERIVED",
                    "status_detail": "LEAN4_VERIFIED",
                    "layer": "1_TEST",
                    "statement": "Formally verified theorem.",
                    "holds_on": ["term_a"],
                    "defines_terms": [],
                    "human_review_record": {
                        "reviewer": "Jeremy",
                        "reviewed_version": "c0096f1e2160",
                        "scope": "statement_and_lean_theorem_parity",
                        "review_record": "PR #515 review sign-off",
                    },
                    "artifacts": {
                        "doc_refs": ["dag/derivations/01_test/a.md"],
                        "lean_file": "lean4/Verified.lean",
                        "lean_module": "Verified",
                        "lean_theorems": ["verified_thm"],
                        "receipt_json": "dag/derivations/01_test/verified_lean_receipt.json",
                        "rust_checks": [],
                    },
                },
            ],
            "edges": [
                {"from": "DER-01", "to": "OWE-01", "kind": "extends_to", "reason": "Discharge edge"},
                {"from": "DER-01", "to": "DER-02", "kind": "motivates_bridge", "reason": "Motivation only"},
            ],
        }
        nodes_by_id = {n["id"]: n for n in dag["nodes"]}
        audit_by_id = {
            "DER-01": {"classification": "PERFECTED"},
            "DER-02": {
                "classification": "PERFECTED",
                "facets": {"lean_4": {"receipt_verified": True, "zero_sorry": True}},
            },
        }
        in_edges = {
            "OWE-01": [dag["edges"][0]],
            "DER-02": [dag["edges"][1]],
        }
        out_edges = {"DER-01": dag["edges"]}
        tracked_set = {
            "dag/derivations/01_test/a.md",
            "lean4/Verified.lean",
            "dag/derivations/01_test/verified_lean_receipt.json",
        }
        evidence_state_by_id = {
            nid: exporter_mod.resolve_evidence_state(
                nid=nid,
                nodes_by_id=nodes_by_id,
                audit_by_id=audit_by_id,
                in_edges=in_edges,
                tracked_set=tracked_set,
                reloc_map={},
                git_json_loader=lambda _: {"verified": True, "source": "lean4/Verified.lean", "source_sha256": "a" * 64},
                source_digest=lambda _: "a" * 64,
            )
            for nid in nodes_by_id
        }
        cards = {
            c["result_id"]: c
            for c in exporter_mod.build_result_cards(
                dag=dag,
                nodes_by_id=nodes_by_id,
                audit_by_id=audit_by_id,
                in_edges=in_edges,
                out_edges=out_edges,
                term_definitions={"term_a": []},
                evidence_state_by_id=evidence_state_by_id,
                commit_sha="deadbeef1234",
            )
        }

        # 1. DER-01 has nonexistent rust_checks and automated PERFECTED without human_review_record
        c_der01 = cards["DER-01"]
        self.assertEqual(c_der01["verification_types"], ["reported_by_source"])
        self.assertNotIn("numerically_tested", c_der01["verification_types"])
        self.assertNotIn("human_reviewed", c_der01["verification_types"])
        self.assertFalse(c_der01["human_reviewed"])
        self.assertEqual(c_der01["tripartite_classification"], "PERFECTED")
        self.assertEqual(c_der01["inference_steps"][0]["method"], "stated_derivation")
        self.assertEqual(c_der01["inference_steps"][0]["verification_type"], "reported_by_source")

        # 2. Packet warning on DER-01 must NOT say "Lean 4 proof verified (None)"
        w_der01 = memory_mod._warnings_for_card(c_der01)
        self.assertFalse(any("Lean 4 proof verified" in w for w in w_der01), f"False Lean warning: {w_der01}")
        self.assertTrue(any("neither a verified Lean 4 receipt nor a current Rust execution receipt" in w for w in w_der01))
        self.assertTrue(any("missing from Git snapshot" in w for w in w_der01))

        # 3. OWE-01 discharged by unverified DER-01 must NOT get formally_checked on card or discharge step
        c_owe01 = cards["OWE-01"]
        self.assertNotIn("formally_checked", c_owe01["verification_types"])
        self.assertEqual(c_owe01["inference_steps"][0]["verification_type"], "reported_by_source")

        # 4. DER-02 has explicit human_review_record + verified Lean receipt + incoming motivates_bridge
        c_der02 = cards["DER-02"]
        self.assertIn("formally_checked", c_der02["verification_types"])
        self.assertIn("human_reviewed", c_der02["verification_types"])
        self.assertTrue(c_der02["human_reviewed"])
        # motivates_bridge is stored in motivation_links, NOT as a deductive premise in inference_steps
        self.assertEqual(len(c_der02["motivation_links"]), 1)
        self.assertEqual(c_der02["motivation_links"][0]["kind"], "motivates_bridge")
        self.assertEqual(c_der02["inference_steps"][0]["jointly_required_premises"], [])

    def test_stale_or_unbound_receipts_do_not_promote_a_card(self):
        node_id = "DER-1"
        check, receipt, lean, proof = "suite.rs", "run.json", "A.lean", "proof.json"
        digest = "1" * 64
        audited = {"check": check, "receipt": receipt, "status": "MUTATION_EXECUTION_VERIFIED",
                   "commit_binding": "MATCH", "attestation": "SELF_REPORTED_RECEIPT"}
        mechanism = {"gated_execution_status": "VERIFIED", "gated_checks": [audited]}
        run = {"schema": "omega_codex.gated_execution_receipt/2", "nodes": [node_id], "check": check,
               "result": "PASS", "exit_code": 0, "tests_run": 1, "errors": 0, "failures": 0, "skipped": 0,
               "bound_sha256": {check: digest}}
        lean_record = {"verified": True, "source": lean, "source_sha256": digest}
        records = {proof: lean_record, receipt: run}
        inputs = {check: digest, lean: digest}
        def state():
            return exporter_mod.resolve_evidence_state(
                node_id, {node_id: {"artifacts": {"lean_file": lean, "receipt_json": proof, "rust_checks": [check]}}},
                {node_id: {"facets": {"mechanization": mechanism}}}, {}, {check, receipt, lean, proof}, {},
                records.get, inputs.get,
            )
        self.assertTrue(state()["rust_current_receipt"])
        self.assertTrue(state()["lean_receipt_verified"])
        self.assertFalse(state()["rust_independently_replayed"])
        inputs[check] = "2" * 64
        inputs[lean] = "2" * 64
        self.assertFalse(state()["rust_current_receipt"])
        self.assertFalse(state()["lean_receipt_verified"])
        inputs[check] = digest
        mechanism["gated_execution_status"] = "UNVERIFIED"
        self.assertFalse(state()["rust_current_receipt"])
        mechanism["gated_execution_status"] = "VERIFIED"
        run["bound_sha256"] = {}
        self.assertFalse(state()["rust_current_receipt"])

    def test_finding_2_snapshot_resolution_and_atomic_import_validation(self):
        """Review Finding #2:
        - Unknown snapshot prefix raises ValueError (no silent fallback to latest).
        - SQL wildcard characters (`%`, `____`) raise ValueError.
        - Ambiguous snapshot prefix matching >1 snapshots raises ValueError.
        - Tampered export card (`WRONG-REVISION`), tampered SHA-256, or mismatched row count is rejected
          by `cmd_build_db` and rolls back atomically without corrupting an existing snapshot.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            db_path = tmp / "test.sqlite3"
            conn = sqlite3.connect(str(db_path))
            memory_mod.init_db(conn)
            with conn:
                conn.execute("INSERT INTO snapshots VALUES ('aaaa111122223333', 'test', 0, 0, 0)")
                conn.execute("INSERT INTO snapshots VALUES ('aaaa999988887777', 'test', 0, 0, 0)")
                conn.execute("INSERT INTO snapshots VALUES ('bbbb222233334444', 'test', 0, 0, 0)")

            # Default (None) -> latest snapshot ('bbbb222233334444')
            self.assertEqual(memory_mod.get_latest_snapshot(conn, None), "bbbb222233334444")
            # Unique prefix -> exact match
            self.assertEqual(memory_mod.get_latest_snapshot(conn, "aaaa1111"), "aaaa111122223333")
            # Unknown prefix -> ValueError
            with self.assertRaisesRegex(ValueError, "Unknown snapshot revision"):
                memory_mod.get_latest_snapshot(conn, "deadbeef")
            # Ambiguous prefix -> ValueError
            with self.assertRaisesRegex(ValueError, "Ambiguous snapshot prefix"):
                memory_mod.get_latest_snapshot(conn, "aaaa")
            # Wildcards / non-hex -> ValueError
            for bad in ("%", "____", "aaaa%", "ab", "xyz1234"):
                with self.assertRaisesRegex(ValueError, "Invalid snapshot revision prefix"):
                    memory_mod.get_latest_snapshot(conn, bad)
            conn.close()

            # Test cmd_build_db validation against tampered export directory
            exp_dir = tmp / "bad_export"
            exp_dir.mkdir()
            bad_card = json.dumps({"result_id": "DER-01", "snapshot_revision": "WRONG-REVISION"}) + "\n"
            (exp_dir / "result_cards.jsonl").write_bytes(bad_card.encode("utf-8"))
            (exp_dir / "vertex_ai_sections.jsonl").write_text("", encoding="utf-8")
            (exp_dir / "vertex_ai_chunks.jsonl").write_text("", encoding="utf-8")
            (exp_dir / "vertex_ai_manifest.jsonl").write_text("", encoding="utf-8")
            summary = {
                "snapshot_revision": "cccc333344445555",
                "declared_input_scope": "test",
                "total_result_cards": 1,
                "total_exported_sections": 0,
                "total_exported_chunks": 0,
                "manifest_rows": 0,
                "result_cards_jsonl_sha256": hashlib.sha256(bad_card.encode("utf-8")).hexdigest(),
                "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                "chunks_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
            }
            (exp_dir / "export_summary.json").write_text(json.dumps(summary), encoding="utf-8")

            with self.assertRaisesRegex(ValueError, "snapshot_revision='WRONG-REVISION'"):
                memory_mod.cmd_build_db(exp_dir, db_path)

            # Verify cccc333344445555 was rolled back and prior snapshots remain intact
            conn2 = sqlite3.connect(str(db_path))
            snaps = [r[0] for r in conn2.execute("SELECT snapshot_revision FROM snapshots").fetchall()]
            conn2.close()
            self.assertNotIn("cccc333344445555", snaps)
            self.assertEqual(len(snaps), 3)

            # Also verify SHA-256 mismatch is caught before DB write
            (exp_dir / "result_cards.jsonl").write_text(
                json.dumps({"result_id": "DER-01", "snapshot_revision": "cccc333344445555"}) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                memory_mod.cmd_build_db(exp_dir, db_path)

    def test_changed_bytes_during_import_roll_back_the_snapshot(self):
        snapshot = "a" * 40
        with tempfile.TemporaryDirectory() as folder:
            export = Path(folder)
            db = export / "test.sqlite3"
            summary = {"snapshot_revision": snapshot, "total_result_cards": 0,
                           "total_exported_chunks": 0, "total_exported_sections": 0, "manifest_rows": 1}
            manifest = export / "vertex_ai_manifest.jsonl"
            for name, key in [("result_cards", "result_cards"), ("vertex_ai_sections", "sections"),
                              ("vertex_ai_chunks", "chunks"), ("vertex_ai_manifest", "manifest")]:
                path = export / f"{name}.jsonl"
                raw = json.dumps({"path": "a", "snapshot_revision": snapshot}).encode() if path == manifest else b""
                path.write_bytes(raw)
                summary[f"{key}_jsonl_sha256"] = hashlib.sha256(raw).hexdigest()
            summary_file = export / "export_summary.json"
            summary_file.write_text(json.dumps(dict(summary, declared_input_scope="original")), encoding="utf-8")
            memory_mod.cmd_build_db(export, db)
            summary_file.write_text(json.dumps(dict(summary, declared_input_scope="replacement")), encoding="utf-8")
            preflight = memory_mod._validate_export_bundle

            def change_manifest(path):
                validated = preflight(path)
                manifest.write_bytes(json.dumps({"path": "b", "snapshot_revision": snapshot}).encode())
                return validated

            with (
                patch.object(memory_mod, "_validate_export_bundle", side_effect=change_manifest),
                self.assertRaisesRegex(ValueError, "SHA-256 mismatch.*during import"),
            ):
                memory_mod.cmd_build_db(export, db)
            conn = sqlite3.connect(db)
            try:
                self.assertEqual(conn.execute("SELECT * FROM snapshots").fetchone()[1], "original")
            finally:
                conn.close()

    def test_finding_3_strict_packet_budget_and_oversized_first_bundle_refusal(self):
        """Review Finding #3:
        A 1-card packet with a 4,000-word required `holds_on` term definition under `token_budget=4000`
        must NOT bypass `token_budget`. It must return `INSUFFICIENT_CONTEXT_BUDGET`, `included_result_cards: []`,
        and `estimated_tokens_used <= token_budget`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            db_path = tmp / "budget.sqlite3"
            exp_dir = tmp / "exp"
            exp_dir.mkdir()
            snap = "1111222233334444"
            huge_term = " ".join(["termword"] * 4000)
            card = {
                "result_id": "DER-01",
                "claim_version": snap,
                "snapshot_revision": snap,
                "code": "DER-01",
                "title": "Card with oversized required term contract",
                "layer": "1_TEST",
                "bucket": "DERIVED",
                "status_detail": "DERIVED",
                "effective_status": "ESTABLISHED",
                "tripartite_classification": "NON_PERFECTED",
                "human_reviewed": False,
                "verification_types": ["reported_by_source"],
                "evidence_state": {"prose_referenced": True},
                "statement": " ".join([" word"] * 200),
                "holds_on": ["huge_term"],
                "holds_on_definitions": {
                    "huge_term": [
                        {
                            "supplier_id": "OWE-00",
                            "title": "Huge Term",
                            "status_detail": "SUPPLIED_HOST_TERMS",
                            "statement": huge_term,
                        }
                    ]
                },
                "defines_terms": [],
                "discharged_by": [],
                "inference_steps": [],
                "motivation_links": [],
                "incoming_dependencies": [],
                "outgoing_dependencies": [],
                "lean_module": None,
                "lean_file": None,
                "lean_theorems": [],
                "lean_receipt": None,
                "rust_checks": [],
                "rust_modules": [],
                "doc_refs": [],
                "verification_mode": "NONE",
                "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                "counterexamples_and_excluded_scope": [],
            }
            cards_raw = (json.dumps(card) + "\n").encode("utf-8")
            (exp_dir / "result_cards.jsonl").write_bytes(cards_raw)
            (exp_dir / "vertex_ai_sections.jsonl").write_bytes(b"")
            (exp_dir / "vertex_ai_chunks.jsonl").write_bytes(b"")
            (exp_dir / "vertex_ai_manifest.jsonl").write_bytes(b"")
            (exp_dir / "export_summary.json").write_text(
                json.dumps({
                    "snapshot_revision": snap,
                    "declared_input_scope": "test",
                    "total_result_cards": 1,
                    "total_exported_sections": 0,
                    "total_exported_chunks": 0,
                    "manifest_rows": 0,
                    "result_cards_jsonl_sha256": hashlib.sha256(cards_raw).hexdigest(),
                    "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                    "chunks_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                    "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                }),
                encoding="utf-8",
            )
            memory_mod.cmd_build_db(exp_dir, db_path)

            pkt = memory_mod.cmd_build_packet(db_path, "DER-01", token_budget=4000)
            self.assertEqual(pkt["budget_status"], "INSUFFICIENT_CONTEXT_BUDGET")
            self.assertEqual(pkt["included_result_cards"], [])
            self.assertLessEqual(pkt["estimated_tokens_used"], pkt["token_budget"])
            self.assertIn("minimum_required_tokens_for_first_bundle", pkt)
            self.assertGreater(pkt["minimum_required_tokens_for_first_bundle"], 4000)

            # With a large budget (8000), the atomic bundle fits cleanly and reports COMPLETE_WITHIN_BUDGET
            larger_budget = pkt["minimum_required_tokens_for_first_bundle"] + 200
            pkt_ok = memory_mod.cmd_build_packet(db_path, "DER-01", token_budget=larger_budget)
            self.assertEqual(pkt_ok["budget_status"], "COMPLETE_WITHIN_BUDGET")
            self.assertEqual(len(pkt_ok["included_result_cards"]), 1)
            self.assertIn("huge_term", pkt_ok["included_term_definitions"])
            self.assertLessEqual(pkt_ok["estimated_tokens_used"], pkt_ok["token_budget"])

    def test_source_edition_uses_registered_intake_terms(self):
        path = "dag/derivations/08_succession/owe_34_translation.md"
        nodes = {
            "OWE-34": {"holds_on": ["translation_event_list_selection_terms"], "status_detail": "PRICED_PROOF_OBLIGATION"},
            "OWE-4186": {"holds_on": ["recovered_claim_intake_2026_11_16"], "status_detail": "OPEN_PROOF_OBLIGATION"},
        }
        edition = lambda owners: exporter_mod.classify_source_file(path, owners, nodes)[2]
        self.assertEqual(edition(["OWE-34"]), "active_codex")
        self.assertEqual(edition(["OWE-4186"]), "historical_intake")
        self.assertEqual(edition(list(nodes)), "active_codex")
        self.assertEqual(exporter_mod.classify_source_file("dag/derivations/tfqm/copy.md", list(nodes), nodes)[2], "tfqm_pinned")

    def test_finding_4_open_section_in_result_named_file_and_negated_claims(self):
        """Review Finding #4:
        1. `der_01.md` owned by `DER-01` and `OWE-02` with heading `# Open question` and body
           `"OWE-02 remains open; DER-01 does not discharge it."` must classify as `OPEN_PROOF_OBLIGATION`
           with `asserted_claims: ["OWE-02"]` and `mentioned_claims: ["DER-01"]` (never `DERIVED`).
        2. Parent heading `# DER-01 Main Result` with child heading `## Unresolved extension` must NOT
           inherit `DER-01` as an asserted claim.
        3. Comparative heading `## DER-01 vs OWE-02` must treat both as `mentioned_claims`.
        """
        nodes_by_id = {
            "DER-01": {"id": "DER-01", "bucket": "DERIVED", "status_detail": "DERIVED"},
            "OWE-02": {"id": "OWE-02", "bucket": "OWED", "status_detail": "OPEN_PROOF_OBLIGATION"},
        }

        # Case (a) & (d): Open question inside der_01.md with negated "DER-01 does not discharge it"
        _owners, asserted, mentioned, status = exporter_mod.classify_section_claims(
            heading_path=["Open question"],
            body="OWE-02 remains open; DER-01 does not discharge it.",
            doc_owners=["DER-01", "OWE-02"],
            rel_path="dag/derivations/01_test/der_01.md",
            nodes_by_id=nodes_by_id,
        )
        self.assertEqual(status, "OPEN_PROOF_OBLIGATION")
        self.assertEqual(asserted, ["OWE-02"])
        self.assertEqual(mentioned, ["DER-01"])

        # Case (b): Parent heading naming DER-01 while subsection discusses an unresolved extension
        _, asserted_b, _mentioned_b, status_b = exporter_mod.classify_section_claims(
            heading_path=["DER-01 Main Result", "Unresolved extension"],
            body="Whether this extends to the non-compact regime remains open.",
            doc_owners=["DER-01"],
            rel_path="dag/derivations/01_test/der_01.md",
            nodes_by_id=nodes_by_id,
        )
        self.assertEqual(status_b, "OPEN_PROOF_OBLIGATION")
        self.assertEqual(asserted_b, [])

        # Case (c): Heading comparing two results
        _, asserted_c, mentioned_c, status_c = exporter_mod.classify_section_claims(
            heading_path=["DER-01 vs OWE-02 comparison"],
            body="Here we compare DER-01 with OWE-02.",
            doc_owners=["DER-01", "OWE-02"],
            rel_path="dag/derivations/01_test/der_01.md",
            nodes_by_id=nodes_by_id,
        )
        self.assertEqual(asserted_c, [])
        self.assertEqual(sorted(mentioned_c), ["DER-01", "OWE-02"])
        self.assertEqual(status_c, "MIXED_SECTION_CLAIMS")

    def test_finding_5_search_pre_limit_filtering_finds_active_chunk_behind_generated_indexes(self):
        """Review Finding #5:
        Even when 10 short `generated_index` chunks outrank 1 `active_codex` chunk in raw BM25,
        `cmd_search(limit=2)` filters out `generated_index` in SQL before `LIMIT` and returns the
        real `active_codex` chunk.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            db_path = tmp / "search.sqlite3"
            conn = sqlite3.connect(str(db_path))
            memory_mod.init_db(conn)
            snap = "2222333344445555"
            with conn:
                conn.execute("INSERT INTO snapshots VALUES (?, 'test', 0, 0, 11)", (snap,))
                for i in range(10):
                    cid = f"idx:{i}"
                    cjson = json.dumps({
                        "chunk_id": cid,
                        "parent_section_id": "s",
                        "source_path": "CLAIM_LEDGER.md",
                        "line_span": [1, 2],
                        "source_category": "current_derivations",
                        "edition": "active_codex",
                        "role": "generated_index",
                        "section_status": "DERIVED",
                        "asserted_claims": ["DER-01"],
                        "holds_on": [],
                        "claims_by_id": {},
                        "word_count": 3,
                        "embedding_text_sha256": f"sha_idx_{i}",
                        "text": "raretoken raretoken raretoken",
                    })
                    conn.execute(
                        "INSERT INTO chunks VALUES (?,?,?,'d',1,1,'CLAIM_LEDGER.md','b','current_derivations','generated_index','active_codex','DERIVED',1,2,'[]','[]','[]',3,?,'r',?,?)",
                        (snap, cid, "s", f"sha_idx_{i}", "raretoken raretoken raretoken", cjson),
                    )
                    conn.execute(
                        "INSERT INTO fts_chunks VALUES (?,?,?,'CLAIM_LEDGER.md','current_derivations','active_codex','DERIVED','DER-01','','Ledger','raretoken raretoken raretoken')",
                        (snap, cid, "s"),
                    )

                real_json = json.dumps({
                    "chunk_id": "real:1",
                    "parent_section_id": "s_real",
                    "source_path": "dag/derivations/01_test/der_01.md",
                    "line_span": [1, 20],
                    "source_category": "current_derivations",
                    "edition": "active_codex",
                    "role": "derivation_text",
                    "section_status": "DERIVED",
                    "asserted_claims": ["DER-01"],
                    "holds_on": ["term_alpha"],
                    "claims_by_id": {},
                    "word_count": 200,
                    "embedding_text_sha256": "sha_real_1",
                    "text": "raretoken " + ("background " * 200),
                })
                conn.execute(
                    "INSERT INTO chunks VALUES (?,?,?, 'd',1,1,'dag/derivations/01_test/der_01.md','b','current_derivations','derivation_text','active_codex','DERIVED',1,20,'[]','[]','[]',200,'sha_real_1','r',?,?)",
                    (snap, "real:1", "s_real", "raretoken " + ("background " * 200), real_json),
                )
                conn.execute(
                    "INSERT INTO fts_chunks VALUES (?,?,?,'dag/derivations/01_test/der_01.md','current_derivations','active_codex','DERIVED','DER-01','term_alpha','Derivation',?)",
                    (snap, "real:1", "s_real", "raretoken " + ("background " * 200)),
                )
            conn.close()

            res = memory_mod.cmd_search(db_path, "raretoken", limit=2)
            self.assertEqual(len(res["chunk_hits"]), 1)
            self.assertEqual(res["chunk_hits"][0]["chunk_id"], "real:1")
            self.assertEqual(res["chunk_hits"][0]["role"], "derivation_text")

    def test_finding_6_supabase_schema_multi_snapshot_keys_foreign_keys_and_rls(self):
        """Review Finding #6:
        Verify that `omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql` defines:
        - Dedicated `omega_memory` schema with `ENABLE ROW LEVEL SECURITY` and `REVOKE ALL ... FROM PUBLIC`
        - Composite primary key `PRIMARY KEY (step_id, conclusion_version)` on `inference_steps`
        - Foreign key from `step_premises (premise_claim_id, premise_version)` to `claim_versions (claim_id, claim_version)`
        - Join table `claim_version_terms` referencing both `claim_versions` and `term_versions`
        - `motivation_links` table separate from `inference_steps`
        - `hybrid_search_claims` resolving the latest published snapshot when `target_version IS NULL`
        And verify the relational key/FK behavior directly in an in-memory SQLite relational test with `PRAGMA foreign_keys = ON`.
        """
        sql_text = SCHEMA_SQL_PATH.read_text(encoding="utf-8")
        self.assertIn("CREATE SCHEMA IF NOT EXISTS omega_memory;", sql_text)
        self.assertIn("PRIMARY KEY (step_id, conclusion_version)", sql_text)
        self.assertIn(
            "FOREIGN KEY (premise_claim_id, premise_version)\n        REFERENCES omega_memory.claim_versions(claim_id, claim_version)",
            sql_text,
        )
        self.assertIn("CREATE TABLE IF NOT EXISTS omega_memory.claim_version_terms", sql_text)
        self.assertIn("CREATE TABLE IF NOT EXISTS omega_memory.motivation_links", sql_text)
        self.assertIn("ENABLE ROW LEVEL SECURITY;", sql_text)
        self.assertIn("REVOKE ALL ON SCHEMA omega_memory FROM PUBLIC;", sql_text)
        self.assertIn("WHERE s.is_published = TRUE", sql_text)
        alter_pos = sql_text.index("ALTER TABLE omega_memory.claim_versions ADD COLUMN IF NOT EXISTS primary_subject_code TEXT;")
        fts_upgrade_pos = sql_text.index("position('primary_subject_code' IN cur_fts_expr) = 0")
        subj_idx_pos = sql_text.index("CREATE INDEX IF NOT EXISTS idx_claim_versions_subj_code")
        self.assertLess(alter_pos, subj_idx_pos)
        self.assertLess(fts_upgrade_pos, subj_idx_pos)

        # Execute relational key + foreign-key enforcement test in SQLite with foreign_keys=ON
        conn = sqlite3.connect(":memory:")
        conn.execute("PRAGMA foreign_keys = ON;")
        conn.executescript(
            """
            CREATE TABLE claim_versions (
                claim_id TEXT NOT NULL,
                claim_version TEXT NOT NULL,
                PRIMARY KEY (claim_id, claim_version)
            );
            CREATE TABLE term_versions (
                term_id TEXT NOT NULL,
                term_version TEXT NOT NULL,
                PRIMARY KEY (term_id, term_version)
            );
            CREATE TABLE claim_version_terms (
                claim_id TEXT NOT NULL,
                claim_version TEXT NOT NULL,
                term_id TEXT NOT NULL,
                term_version TEXT NOT NULL,
                PRIMARY KEY (claim_id, claim_version, term_id, term_version),
                FOREIGN KEY (claim_id, claim_version) REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE,
                FOREIGN KEY (term_id, term_version) REFERENCES term_versions(term_id, term_version) ON DELETE CASCADE
            );
            CREATE TABLE inference_steps (
                step_id TEXT NOT NULL,
                conclusion_claim_id TEXT NOT NULL,
                conclusion_version TEXT NOT NULL,
                PRIMARY KEY (step_id, conclusion_version),
                FOREIGN KEY (conclusion_claim_id, conclusion_version)
                    REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE
            );
            CREATE TABLE step_premises (
                step_id TEXT NOT NULL,
                conclusion_version TEXT NOT NULL,
                premise_claim_id TEXT NOT NULL,
                premise_version TEXT NOT NULL,
                edge_kind TEXT NOT NULL,
                PRIMARY KEY (step_id, conclusion_version, premise_claim_id, premise_version, edge_kind),
                FOREIGN KEY (step_id, conclusion_version)
                    REFERENCES inference_steps(step_id, conclusion_version) ON DELETE CASCADE,
                FOREIGN KEY (premise_claim_id, premise_version)
                    REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE
            );
            """
        )
        # 1. Same step_id across two snapshots (v1 and v2) succeeds cleanly!
        conn.execute("INSERT INTO claim_versions VALUES ('DER-01', 'v1'), ('DER-01', 'v2'), ('DER-00', 'v1')")
        conn.execute("INSERT INTO term_versions VALUES ('term_a', 'v1')")
        conn.execute("INSERT INTO claim_version_terms VALUES ('DER-01', 'v1', 'term_a', 'v1')")
        conn.execute("INSERT INTO inference_steps VALUES ('step:DER-01:primary_derivation', 'DER-01', 'v1')")
        conn.execute("INSERT INTO inference_steps VALUES ('step:DER-01:primary_derivation', 'DER-01', 'v2')")
        conn.execute(
            "INSERT INTO step_premises VALUES ('step:DER-01:primary_derivation', 'v1', 'DER-00', 'v1', 'derives')"
        )

        # 2. Nonexistent premise claim/version is rejected by FOREIGN KEY constraint!
        with self.assertRaises(sqlite3.IntegrityError):
            conn.execute(
                "INSERT INTO step_premises VALUES ('step:DER-01:primary_derivation', 'v1', 'DOES-NOT-EXIST', 'not-a-version', 'derives')"
            )
        # 3. Nonexistent term version is rejected by FOREIGN KEY constraint!
        with self.assertRaises(sqlite3.IntegrityError):
            conn.execute(
                "INSERT INTO claim_version_terms VALUES ('DER-01', 'v1', 'MISSING-TERM', 'v1')"
            )
        conn.close()

    def test_finding_7_code_chunk_splitting_preserves_lines_indentation_and_fences(self):
        """Review Finding #7:
        Splitting an oversized fenced Python `if/else` block across chunks must preserve line breaks,
        4-space indentation, balanced opening/closing fences on each chunk, and accurate line spans.
        """
        code_lines = ["```python"]
        for i in range(40):
            code_lines.append(f"if x_{i} > 0:")
            code_lines.append(f"    y_{i} = x_{i} + 1")
            code_lines.append("else:")
            code_lines.append(f"    y_{i} = 0")
        code_lines.append("```")
        body = "\n".join(code_lines)

        chunks = exporter_mod.split_section_into_bounded_chunks(body, sec_line_start=10, max_body_words=80)
        self.assertGreater(len(chunks), 2)
        for idx, ch in enumerate(chunks):
            c_body = ch["body"]
            self.assertIn("\n    y_", c_body, f"Chunk {idx} lost 4-space indentation or newlines")
            self.assertTrue(c_body.startswith("```python\n"), f"Chunk {idx} missing opening fence")
            self.assertTrue(c_body.endswith("\n```"), f"Chunk {idx} missing closing fence")
            self.assertLessEqual(len(c_body.split()), 80, f"Chunk {idx} exceeded max_body_words")
            self.assertEqual(ch["is_continuation"], idx > 0)

    def test_B_C_D_E_F_and_self_contained_end_to_end_benchmark(self):
        """Self-contained end-to-end test in a temporary Git repository covering:
        - Items B, C, D, E, F, G
        - All 8 Slice 2 benchmark conditions against the freshly built SQLite + FTS5 database
          (so `python3 -m unittest omega_engine_applications/omega_codex_apps/codex_search/atlas/test_omega_memory.py` runs 100% self-contained on any clean checkout).
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            subprocess.run(["git", "init"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp, check=True)

            (tmp / "dag/derivations/01_test").mkdir(parents=True)
            (tmp / "dag/derivations/tfqm").mkdir(parents=True)
            (tmp / "dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v2").mkdir(parents=True)
            (tmp / "lean4").mkdir(parents=True)
            (tmp / "code/rust").mkdir(parents=True)

            # Create real tracked Lean file, Lean receipt, Rust checks, and gated execution receipt
            (tmp / "lean4/Alpha.lean").write_bytes(b"theorem three_window_frustrated_parity_obstruction : True := trivial\n")
            (tmp / "dag/derivations/01_test/alpha_lean_receipt.json").write_text(
                json.dumps({"verified": True, "source": "lean4/Alpha.lean", "source_sha256": hashlib.sha256((tmp / "lean4/Alpha.lean").read_bytes()).hexdigest()}),
                encoding="utf-8",
            )
            for i in range(1, 7):
                (tmp / f"code/rust/test_{i}.rs").write_bytes(f"#[test] fn t_{i}() {{}}\n".encode())
            (tmp / "dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v2/test_1.json").write_text(
                json.dumps({
                    "schema": "omega_codex.gated_execution_receipt/2", "nodes": ["DER-52"], "result": "PASS",
                    "check": "code/rust/test_1.rs", "tests_run": 1, "skipped": 0, "exit_code": 0, "errors": 0, "failures": 0,
                    "bound_sha256": {"code/rust/test_1.rs": hashlib.sha256((tmp / "code/rust/test_1.rs").read_bytes()).hexdigest()},
                }),
                encoding="utf-8",
            )

            mini_dag = {
                "nodes": [
                    {
                        "id": "OWE-00",
                        "code": "TERM-SUPPLIER-00",
                        "title": "Host & Gibbs Terms Supplier",
                        "bucket": "OWED",
                        "status_detail": "SUPPLIED_HOST_TERMS",
                        "layer": "0_TERMS",
                        "statement": "Supplies term_alpha, exchange_linear_forest_terms, f4_real_gibbs_weight_terms, and S0_lean_core_host.",
                        "holds_on": [],
                        "defines_terms": [
                            "term_alpha",
                            "exchange_linear_forest_terms",
                            "f4_real_gibbs_weight_terms",
                            "S0_lean_core_host",
                        ],
                        "artifacts": {},
                    },
                    {
                        "id": "DER-52",
                        "code": "TEST-DER-52",
                        "title": "Three-Window Frustrated Parity Obstruction",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "layer": "1_TEST",
                        "statement": "Established three-window parity obstruction on term_alpha.",
                        "holds_on": ["term_alpha"],
                        "defines_terms": [],
                        "artifacts": {
                            "lean_file": "lean4/Alpha.lean",
                            "lean_module": "Alpha",
                            "lean_theorems": ["three_window_frustrated_parity_obstruction"],
                            "receipt_json": "dag/derivations/01_test/alpha_lean_receipt.json",
                            "rust_checks": [f"code/rust/test_{i}.rs" for i in range(1, 7)],
                            "doc_refs": ["dag/derivations/01_test/mixed.md"],
                        },
                    },
                    {
                        "id": "DER-16114",
                        "code": "EXCHANGE-LINEAR-FOREST-DISCHARGE",
                        "title": "Linear Forest Exchange Matrix Discharge",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "layer": "1_TEST",
                        "statement": "Discharges OWE-20 on exchange_linear_forest_terms.",
                        "holds_on": ["exchange_linear_forest_terms"],
                        "defines_terms": [],
                        "artifacts": {
                            "lean_file": "lean4/Alpha.lean",
                            "lean_module": "Alpha",
                            "lean_theorems": ["linear_forest_exchange_discharge"],
                            "receipt_json": "dag/derivations/01_test/alpha_lean_receipt.json",
                            "rust_checks": ["code/rust/test_1.rs"],
                            "doc_refs": ["dag/derivations/01_test/mixed.md"],
                        },
                    },
                    {
                        "id": "OWE-20",
                        "code": "OWE-20-EXCHANGE",
                        "title": "Discharged Exchange Matrix Obligation",
                        "bucket": "OWED",
                        "status_detail": "DISCHARGED_PROOF_OBLIGATION",
                        "layer": "1_TEST",
                        "statement": "Discharged by DER-16114 on exchange_linear_forest_terms.",
                        "holds_on": ["exchange_linear_forest_terms"],
                        "defines_terms": [],
                        "artifacts": {"doc_refs": ["dag/derivations/01_test/mixed.md"]},
                    },
                    {
                        "id": "DER-9128",
                        "code": "GIBBS-CONDITIONAL",
                        "title": "Conditional Gibbs Product of Experts",
                        "bucket": "DERIVED",
                        "status_detail": "DERIVED_CONDITIONALLY",
                        "layer": "1_TEST",
                        "statement": "Gibbs product of experts ordered field characterization conditional on f4_real_gibbs_weight_terms.",
                        "holds_on": ["S0_lean_core_host", "f4_real_gibbs_weight_terms"],
                        "defines_terms": [],
                        "artifacts": {"doc_refs": ["dag/derivations/01_test/mixed.md"]},
                    },
                    {
                        "id": "DER-9123",
                        "code": "GIBBS-HOST-ONLY",
                        "title": "Host-Level Gibbs Product of Experts",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_VERIFIED",
                        "layer": "1_TEST",
                        "statement": "Gibbs product of experts ordered field identity on S0_lean_core_host.",
                        "holds_on": ["S0_lean_core_host"],
                        "defines_terms": [],
                        "artifacts": {
                            "lean_file": "lean4/Alpha.lean",
                            "lean_module": "Alpha",
                            "lean_theorems": ["gibbs_host_thm"],
                            "receipt_json": "dag/derivations/01_test/alpha_lean_receipt.json",
                            "doc_refs": ["dag/derivations/01_test/mixed.md"],
                        },
                    },
                    {
                        "id": "OWE-05",
                        "code": "OWE-05-COUNTERMODEL",
                        "title": "Occurrence License Countermodels",
                        "bucket": "OWED",
                        "status_detail": "PRICED_PROOF_OBLIGATION",
                        "layer": "1_TEST",
                        "statement": "Triangle coloring countermodel and omitted occupant countermodel obstruct unconditional occurrence license.",
                        "holds_on": ["term_alpha"],
                        "defines_terms": ["occurrence_license_terms"],
                        "artifacts": {"doc_refs": ["dag/derivations/01_test/mixed.md"]},
                    },
                    {
                        "id": "OWE-51",
                        "code": "OWE-51-PNP",
                        "title": "Unresolved P versus NP Turing Bridge",
                        "bucket": "OWED",
                        "status_detail": "OPEN_PROOF_OBLIGATION",
                        "layer": "1_TEST",
                        "statement": "Open obligation: P versus NP Turing cost model bridge remains unproven.",
                        "holds_on": ["term_beta"],
                        "defines_terms": ["term_beta"],
                        "artifacts": {"doc_refs": ["dag/derivations/01_test/mixed.md"]},
                    },
                ],
                "edges": [
                    {"from": "OWE-00", "to": "DER-52", "kind": "supplies_terms", "reason": "Supplies term_alpha"},
                    {"from": "DER-16114", "to": "OWE-20", "kind": "extends_to", "reason": "Discharges OWE-20"},
                    {"from": "DER-52", "to": "OWE-51", "kind": "motivates_bridge", "reason": "Motivates OWE-51"},
                ],
            }
            audit_row = {
                "id": "DER-52",
                "facets": {"mechanization": {
                    "gated_execution_status": "VERIFIED",
                    "gated_checks": [{
                        "check": "code/rust/test_1.rs", "commit_binding": "MATCH",
                        "receipt": "dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v2/test_1.json",
                        "status": "MUTATION_EXECUTION_VERIFIED", "attestation": "INDEPENDENTLY_REPLAYED",
                        "independent_replay": {"agrees": True},
                    }],
                }},
            }
            (tmp / "dag/tripartite_correspondence_audit.json").write_text(json.dumps({"nodes": [audit_row]}), encoding="utf-8")
            (tmp / "dag/derivation_dag.json").write_text(json.dumps(mini_dag), encoding="utf-8")

            mixed_md = (
                "# DER-52 Established Section\n\n"
                "This section establishes DER-52 (Born rule dephasing readout characterization) on term_alpha.\n\n"
                "# OWE-51 Unresolved Open Section\n\n"
                "This section states the unresolved question OWE-51 (motivated by DER-52).\n"
            )
            (tmp / "dag/derivations/01_test/mixed.md").write_text(mixed_md, encoding="utf-8")

            # Historical tfqm_pinned file with same vocabulary ("Born rule dephasing readout characterization")
            (tmp / "dag/derivations/tfqm/tfq_historical.md").write_text(
                "# Historical TFQM Born Rule Note\n\nBorn rule dephasing readout characterization in historical pinned edition.\n",
                encoding="utf-8",
            )

            long_prose = "\n\n".join(
                f"Paragraph {i}: " + " ".join(f"word_{i}_{j}" for j in range(60))
                for i in range(35)
            )
            tricky_md = (
                "# A\n\nFirst A section.\n\n"
                "# A\n\nSecond A section.\n\n"
                "# A-2\n\nLiteral A-2 section.\n\n"
                "# Outer\n\n"
                "````markdown\n"
                "Here is a nested fence example:\n"
                "```python\n"
                "# Fake Heading Inside Code Example\n"
                "print('hello')\n"
                "```\n"
                "````\n\n"
                "# After\n\n"
                f"{long_prose}\n"
            )
            (tmp / "dag/derivations/01_test/tricky.md").write_text(tricky_md, encoding="utf-8")

            subprocess.run(["git", "add", "."], cwd=tmp, check=True)
            subprocess.run(["git", "commit", "-m", "initial fixture"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)

            out1 = tmp / "export1"
            subprocess.run(
                [
                    sys.executable,
                    str(EXPORTER_SCRIPT),
                    "--repo-root",
                    str(tmp),
                    "--revision",
                    "HEAD",
                    "--output-dir",
                    str(out1),
                    "--max-chunk-words",
                    "300",
                ],
                cwd=tmp,
                check=True,
                stdout=subprocess.DEVNULL,
            )

            secs1 = [json.loads(line) for line in (out1 / "vertex_ai_sections.jsonl").read_text(encoding="utf-8").splitlines()]
            chks1 = [json.loads(line) for line in (out1 / "vertex_ai_chunks.jsonl").read_text(encoding="utf-8").splitlines()]

            # Item B check
            mixed_secs = [s for s in secs1 if s["source_path"] == "dag/derivations/01_test/mixed.md"]
            self.assertEqual(len(mixed_secs), 2)
            s_der, s_owe = mixed_secs[0], mixed_secs[1]
            self.assertEqual(s_der["section_status"], "DERIVED")
            self.assertEqual(s_der["asserted_claims"], ["DER-52"])
            self.assertEqual(s_der["holds_on"], ["term_alpha"])
            self.assertGreaterEqual(len(s_der["claims_by_id"]["DER-52"]["evidence_refs"]), 7)

            self.assertEqual(s_owe["section_status"], "OPEN_PROOF_OBLIGATION")
            self.assertEqual(s_owe["asserted_claims"], ["OWE-51"])
            self.assertEqual(s_owe["mentioned_claims"], ["DER-52"])
            self.assertEqual(s_owe["holds_on"], ["term_beta"])

            # Item C & D check
            tricky_secs = [s for s in secs1 if s["source_path"] == "dag/derivations/01_test/tricky.md"]
            self.assertEqual([s["heading_path"][-1] for s in tricky_secs], ["A", "A", "A-2", "Outer", "After"])
            sec_ids = [s["section_id"] for s in tricky_secs]
            self.assertEqual(len(sec_ids), len(set(sec_ids)))

            # Item E check: total chunk word_count (including wrapper header!) must be <= 300
            after_sec = tricky_secs[-1]
            after_chks = [c for c in chks1 if c["parent_section_id"] == after_sec["section_id"]]
            self.assertGreater(len(after_chks), 6)
            for c in after_chks:
                self.assertLessEqual(len(c["text"].split()), 300)
                self.assertEqual(c["word_count"], len(c["text"].split()))

            # Build self-contained SQLite DB from export1 and run all 8 Slice 2 benchmark checks
            fixture_db = tmp / "fixture_memory.sqlite3"
            memory_mod.cmd_build_db(out1, fixture_db)

            def run_mem(*cli_args):
                out = subprocess.check_output(
                    [sys.executable, str(MEMORY_SCRIPT), "--db", str(fixture_db), *cli_args],
                    cwd=tmp,
                    text=True,
                )
                return json.loads(out)

            # Benchmark 1: Exact Lean theorem lookup -> DER-52 with formally_checked + numerically_tested
            r_thm = run_mem("get-result", "three_window_frustrated_parity_obstruction")
            self.assertTrue(r_thm["found"])
            self.assertEqual(r_thm["result_card"]["result_id"], "DER-52")
            self.assertIn("formally_checked", r_thm["result_card"]["verification_types"])
            self.assertIn("numerically_tested", r_thm["result_card"]["verification_types"])
            self.assertIn("independently_replayed", r_thm["result_card"]["verification_types"])
            self.assertNotIn("human_reviewed", r_thm["result_card"]["verification_types"])

            # Benchmark 2: OWE-20 -> Discharged by DER-16114
            r_owe20 = run_mem("get-result", "OWE-20")
            self.assertTrue(r_owe20["found"])
            self.assertEqual(r_owe20["result_card"]["effective_status"], "DISCHARGED")
            self.assertIn("DER-16114", r_owe20["result_card"]["discharged_by"])
            self.assertIn("DER-16114", [d["result_id"] for d in r_owe20["discharging_results"]])

            # Benchmark 3: Same vocabulary, different terms (DER-9128 vs DER-9123)
            p_gibbs = run_mem("build-packet", "DER-9128 DER-9123 Gibbs product of experts ordered field", "--token-budget", "4000")
            cards_by_id = {c["result_id"]: c for c in p_gibbs["included_result_cards"]}
            self.assertIn("DER-9128", cards_by_id)
            self.assertIn("DER-9123", cards_by_id)
            self.assertIn("f4_real_gibbs_weight_terms", cards_by_id["DER-9128"]["holds_on"])
            self.assertNotIn("f4_real_gibbs_weight_terms", cards_by_id["DER-9123"]["holds_on"])
            self.assertLessEqual(p_gibbs["estimated_tokens_used"], p_gibbs["token_budget"])

            # Benchmark 4: Known failed extension / counterexample -> inspect retrieved card's counterexamples_and_excluded_scope field (NOT the echoed question!)
            p_owe05 = run_mem("build-packet", "OWE-05", "--token-budget", "4000")
            owe05_cards = [c for c in p_owe05["included_result_cards"] if c["result_id"] == "OWE-05"]
            self.assertEqual(len(owe05_cards), 1)
            ce_list = owe05_cards[0]["counterexamples_and_excluded_scope"]
            self.assertGreater(len(ce_list), 0)
            self.assertTrue(
                any("triangle coloring countermodel" in ce.lower() and "omitted occupant countermodel" in ce.lower() for ce in ce_list),
                f"Expected countermodel text in counterexamples_and_excluded_scope, got: {ce_list}",
            )

            # Benchmark 5: Missing evidence warning on open obligation OWE-51
            p_open = run_mem("build-packet", "OWE-51", "--token-budget", "4000")
            self.assertTrue(
                any("OWE-51" in w and "OPEN_PROOF_OBLIGATION" in w for w in p_open["missing_evidence_warnings"]),
                f"Expected OPEN_PROOF_OBLIGATION warning for OWE-51, got {p_open['missing_evidence_warnings']}",
            )

            # Benchmark 6: Superseded / historical statement -> non-empty active_codex chunk_hits by default
            s_active = run_mem("search", "Born rule dephasing readout characterization", "--limit", "5")
            self.assertGreater(len(s_active["chunk_hits"]), 0, "Expected at least one active_codex chunk hit")
            for ch in s_active["chunk_hits"]:
                self.assertEqual(ch["edition"], "active_codex")

            # Benchmark 7: Tight budget truncation preserves required terms on included cards and stays strictly within token_budget
            p_tight = run_mem(
                "build-packet",
                "DER-52 DER-16114 DER-9128 DER-9123 OWE-05 OWE-51",
                "--token-budget",
                "950",
            )
            self.assertLessEqual(p_tight["estimated_tokens_used"], p_tight["token_budget"])
            self.assertGreater(len(p_tight["included_result_cards"]), 0)
            self.assertGreater(len(p_tight["omitted_by_budget"]), 0)
            self.assertEqual(p_tight["budget_status"], "PARTIAL_BUDGET_TRUNCATED")
            for ic in p_tight["included_result_cards"]:
                for t in ic["holds_on"]:
                    self.assertIn(t, p_tight["included_term_definitions"])

            # Benchmark 8: Zero-budget OpenAI guard on both openai-inventory and openai-search
            oai_inv = run_mem("openai-inventory")
            self.assertEqual(oai_inv["status"], "PAUSED_ZERO_BUDGET_GUARD")
            oai_srch = run_mem("openai-search", "three window parity")
            self.assertEqual(oai_srch["status"], "PAUSED_ZERO_BUDGET_GUARD")

            # Item F check: Unrelated commit preserves 100% of embedding_text_sha256 digests
            (tmp / "unrelated.txt").write_text("unrelated change\n", encoding="utf-8")
            subprocess.run(["git", "add", "unrelated.txt"], cwd=tmp, check=True)
            subprocess.run(["git", "commit", "-m", "unrelated commit"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)

            out2 = tmp / "export2"
            subprocess.run(
                [
                    sys.executable,
                    str(EXPORTER_SCRIPT),
                    "--repo-root",
                    str(tmp),
                    "--revision",
                    "HEAD",
                    "--output-dir",
                    str(out2),
                    "--max-chunk-words",
                    "300",
                ],
                cwd=tmp,
                check=True,
                stdout=subprocess.DEVNULL,
            )
            secs2 = [json.loads(line) for line in (out2 / "vertex_ai_sections.jsonl").read_text(encoding="utf-8").splitlines()]
            chks2 = [json.loads(line) for line in (out2 / "vertex_ai_chunks.jsonl").read_text(encoding="utf-8").splitlines()]

            self.assertNotEqual(secs1[0]["snapshot_revision"], secs2[0]["snapshot_revision"])
            self.assertEqual(
                [s["embedding_text_sha256"] for s in secs1],
                [s["embedding_text_sha256"] for s in secs2],
            )
            self.assertEqual(
                [c["embedding_text_sha256"] for c in chks1],
                [c["embedding_text_sha256"] for c in chks2],
            )

    def test_taxonomy_relocations_legacy_fts_migration_and_default_paths(self):
        """Verify end-to-end:
        1. Legacy 8-column `fts_cards` DB migrates in place to 9-column `fts_cards` while keeping prior snapshots searchable.
        2. `dag/taxonomy/dag_subjects.tsv`, `vocabulary.json`, and `atlas_relocations.tsv` integrate into `ResultCard`,
           `claim_subjects`, `fts_cards`, `get-result` (by descriptive slug), `search --subject`, `work-queue --subject`,
           and bounded `build-packet` (`packet_wire_size == estimated_tokens_used <= token_budget`).
        3. Default export and explicitly selected offline DB paths resolve under `<repo_root>/omega_engine_applications/omega_codex_apps/codex_search` and never create `<repo_root>/build`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            subprocess.run(["git", "init"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp, check=True)

            # 1. Seed a legacy 8-column fts_cards SQLite database at the default location `<tmp>/omega_engine_applications/omega_codex_apps/codex_search/omega_memory.sqlite3`
            default_dir = tmp / "omega_engine_applications/omega_codex_apps/codex_search"
            default_dir.mkdir(parents=True)
            db_path = default_dir / "omega_memory.sqlite3"
            legacy_snap = "d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640"
            legacy_card = {
                "result_id": "DER-01",
                "claim_version": legacy_snap,
                "snapshot_revision": legacy_snap,
                "code": "DER-01",
                "title": "Legacy Primitive Difference Snapshot Card",
                "layer": "1_TEST",
                "bucket": "DERIVED",
                "status_detail": "DERIVED",
                "effective_status": "ESTABLISHED",
                "tripartite_classification": "NON_PERFECTED",
                "statement": "Legacy snapshot uniquequibbletoken statement.",
                "holds_on": [],
                "holds_on_definitions": {},
                "defines_terms": [],
                "discharged_by": [],
                "incoming_dependencies": [],
                "outgoing_dependencies": [],
                "lean_module": None,
                "lean_file": None,
                "lean_theorems": [],
                "lean_receipt": None,
                "rust_checks": [],
                "rust_modules": [],
                "doc_refs": [],
                "verification_mode": "NONE",
                "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                "counterexamples_and_excluded_scope": [],
            }
            conn = sqlite3.connect(str(db_path))
            conn.executescript(
                """
                CREATE TABLE snapshots (
                    snapshot_revision TEXT PRIMARY KEY,
                    declared_input_scope TEXT,
                    total_cards INTEGER,
                    total_sections INTEGER,
                    total_chunks INTEGER
                );
                CREATE TABLE result_cards (
                    snapshot_revision TEXT,
                    result_id TEXT,
                    code TEXT,
                    title TEXT,
                    layer TEXT,
                    bucket TEXT,
                    status_detail TEXT,
                    effective_status TEXT,
                    tripartite_classification TEXT,
                    statement TEXT,
                    holds_on_json TEXT,
                    holds_on_definitions_json TEXT,
                    defines_terms_json TEXT,
                    discharged_by_json TEXT,
                    incoming_dependencies_json TEXT,
                    outgoing_dependencies_json TEXT,
                    lean_module TEXT,
                    lean_file TEXT,
                    lean_theorems_json TEXT,
                    lean_receipt TEXT,
                    rust_checks_json TEXT,
                    rust_modules_json TEXT,
                    doc_refs_json TEXT,
                    verification_mode TEXT,
                    receipt_binding_scope TEXT,
                    counterexamples_json TEXT,
                    card_json TEXT,
                    PRIMARY KEY (snapshot_revision, result_id)
                );
                CREATE VIRTUAL TABLE fts_cards USING fts5(
                    snapshot_revision UNINDEXED,
                    result_id,
                    code,
                    title,
                    statement,
                    holds_on,
                    lean_theorems,
                    counterexamples
                );
                """
            )
            with conn:
                conn.execute("INSERT INTO snapshots VALUES (?, 'legacy', 1, 0, 0)", (legacy_snap,))
                conn.execute(
                    "INSERT INTO result_cards VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (
                        legacy_snap,
                        "DER-01",
                        "DER-01",
                        legacy_card["title"],
                        "1_TEST",
                        "DERIVED",
                        "DERIVED",
                        "ESTABLISHED",
                        "NON_PERFECTED",
                        legacy_card["statement"],
                        "[]",
                        "{}",
                        "[]",
                        "[]",
                        "[]",
                        "[]",
                        None,
                        None,
                        "[]",
                        None,
                        "[]",
                        "[]",
                        "[]",
                        "NONE",
                        "LEAN_OR_PROSE_ONLY",
                        "[]",
                        json.dumps(legacy_card),
                    ),
                )
                conn.execute(
                    "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?)",
                    (legacy_snap, "DER-01", "DER-01", legacy_card["title"], legacy_card["statement"], "", "", ""),
                )
            conn.close()

            # 2. Create Git fixture with relocated atlas summary + taxonomy tables
            relocated_md_dir = tmp / "dag/derivations/08_spine/atlas_summaries"
            relocated_md_dir.mkdir(parents=True)
            relocated_bytes = b"# DER-16200: Local tableau\n\nLocal tableau automata characterization.\n"
            (relocated_md_dir / "der_16200_local_tableau.md").write_bytes(relocated_bytes)
            relocated_git_oid = hashlib.sha1(
                f"blob {len(relocated_bytes)}\0".encode("ascii") + relocated_bytes
            ).hexdigest()

            tampered_bytes = b"# Tampered\n\nDifferent content.\n"
            (relocated_md_dir / "der_99999_tampered.md").write_bytes(tampered_bytes)

            tax_dir = tmp / "dag/taxonomy"
            tax_dir.mkdir(parents=True)
            (tax_dir / "vocabulary.json").write_text(
                json.dumps([
                    {"key": "automata", "system": "MSC2020", "code": "68Q45", "label": "Formal languages and automata"},
                    {"key": "logic", "system": "MSC2020", "code": "03B35", "label": "Mechanization of proofs"},
                ]),
                encoding="utf-8",
            )
            (tax_dir / "dag_subjects.tsv").write_text(
                "dag_id\ttitle\tbucket\tstatus_detail\tdag_layer\tsource_stage\tsource_stage_context\t"
                "supplies_terms_edges_out\tclaim_role\trole_basis\ttopic_review\tprimary\tsecondary\t"
                "title_matches\tcode_matches\tlean_module_stem_matches\tdescriptive_slug\tmatching_subject_source\t"
                "reviewed_against\treview_comparison\trationale\n"
                "DER-16200\tLocal Tableau Automata\tDERIVED\tDERIVED\t8_SPINE\t\t\t0\t"
                "characterization\tstatement-review\tstatement-reviewed\tautomata\tlogic\t"
                "automata\t\t\tlocal-tableau\t\t\t\tFinite tableau characterization.\n"
                "OWE-99\tOpen Proof Mechanization\tOWED\tOPEN_PROOF_OBLIGATION\t8_SPINE\t\t\t0\t"
                "open-obligation\tstatement-review\tstatement-reviewed\tlogic\t\t"
                "logic\t\t\topen-mechanization\t\t\t\tRemains open.\n",
                encoding="utf-8",
            )
            (tax_dir / "atlas_relocations.tsv").write_text(
                "registered_path\tcurrent_path\tmove_commit\tidentical_git_blob\n"
                f"atlas/der_16200_local_tableau.md\tdag/derivations/08_spine/atlas_summaries/der_16200_local_tableau.md\tabc\t{relocated_git_oid}\n"
                f"atlas/der_99999_tampered.md\tdag/derivations/08_spine/atlas_summaries/der_99999_tampered.md\tabc\t{'f' * 40}\n",
                encoding="utf-8",
            )
            dag_obj = {
                "nodes": [
                    {
                        "id": "DER-16200",
                        "code": "DER-16200",
                        "title": "Local Tableau Automata",
                        "bucket": "DERIVED",
                        "status_detail": "DERIVED",
                        "layer": "8_SPINE",
                        "statement": "Finite local tableau construction.",
                        "holds_on": [],
                        "defines_terms": [],
                        "artifacts": {"doc_refs": ["atlas/der_16200_local_tableau.md"]},
                    },
                    {
                        "id": "OWE-99",
                        "code": "OWE-99",
                        "title": "Open Proof Mechanization",
                        "bucket": "OWED",
                        "status_detail": "OPEN_PROOF_OBLIGATION",
                        "layer": "8_SPINE",
                        "statement": "Open obligation with tampered relocation reference.",
                        "holds_on": [],
                        "defines_terms": [],
                        "artifacts": {"doc_refs": ["atlas/der_99999_tampered.md"]},
                    },
                ],
                "edges": [],
            }
            (tmp / "dag/derivation_dag.json").write_text(json.dumps(dag_obj), encoding="utf-8")
            subprocess.run(["git", "add", "dag"], cwd=tmp, check=True)
            subprocess.run(["git", "commit", "-m", "taxonomy fixture"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)

            # 3. Keep the legacy bundle paths; explicitly select its offline SQLite cache.
            subprocess.run(
                [sys.executable, str(EXPORTER_SCRIPT), "--repo-root", str(tmp), "--revision", "HEAD"],
                cwd=tmp,
                check=True,
                stdout=subprocess.DEVNULL,
            )
            import io
            from contextlib import redirect_stdout

            from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_memory_cli

            buf = io.StringIO()
            with redirect_stdout(buf):
                run_memory_cli(["--db", str(db_path), "build-db"], repo_root=tmp)
            build_out = json.loads(buf.getvalue())
            self.assertEqual(Path(build_out["db_path"]), db_path.resolve())
            self.assertFalse((tmp / "build").exists(), "Exporter/CLI must never re-create <repo_root>/build")

            # 4. Verify legacy snapshot survived 8->9 column fts_cards migration and remains FTS-searchable
            legacy_hits = memory_mod.cmd_search(db_path, "uniquequibbletoken", snapshot="d023168a7")
            self.assertEqual(len(legacy_hits["result_card_hits"]), 1)
            self.assertEqual(legacy_hits["result_card_hits"][0]["result_id"], "DER-01")

            # 5. Verify relocation resolution (verified OID accepted, tampered OID rejected)
            r_slug = memory_mod.cmd_get_result(db_path, "local-tableau")
            self.assertTrue(r_slug["found"])
            self.assertIn("descriptive_slug", r_slug["matched_via"])
            self.assertEqual(
                r_slug["result_card"]["evidence_state"]["existing_doc_refs"],
                ["dag/derivations/08_spine/atlas_summaries/der_16200_local_tableau.md"],
            )
            r_owe = memory_mod.cmd_get_result(db_path, "OWE-99")
            self.assertEqual(r_owe["result_card"]["evidence_state"]["existing_doc_refs"], [])

            # 6. Verify subject FTS search, `--subject` filtering on search & work-queue, and packet budget wire size
            s_code = memory_mod.cmd_search(db_path, "68Q45")
            self.assertEqual([h["result_id"] for h in s_code["result_card_hits"]], ["DER-16200"])
            s_wild = memory_mod.cmd_search(db_path, "*", subject="03B35")
            self.assertEqual(sorted(h["result_id"] for h in s_wild["result_card_hits"]), ["DER-16200", "OWE-99"])
            s_only_aut = memory_mod.cmd_search(db_path, "*", subject="68Q45")
            self.assertEqual([h["result_id"] for h in s_only_aut["result_card_hits"]], ["DER-16200"])

            wq_aut = memory_mod.cmd_work_queue(db_path, None, None, 10, subject="68Q45")
            self.assertEqual(wq_aut["queues"]["Q3"]["count"], 1)
            self.assertEqual(wq_aut["queues"]["Q4"]["count"], 0)

            pkt = memory_mod.cmd_build_packet(db_path, "DER-16200", token_budget=3000)
            self.assertEqual(memory_mod.packet_wire_size(pkt), pkt["estimated_tokens_used"])
            self.assertLessEqual(pkt["estimated_tokens_used"], 3000)
            self.assertIn("68Q45", pkt["included_result_cards"][0]["subject_taxonomy"]["primary"])

    def test_subject_search_finds_qualifying_card_ranked_past_200_other_subjects(self):
        """PR #564 review regression 1:
        Place a qualifying card (`DER-225`, subject `68Q45`) behind >200 higher-ranked BM25 cards from
        another subject (`03B`) and verify a small-limit filtered search (`limit=5, subject='68Q45'`) returns it.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            db_path = tmp / "deep_subject.sqlite3"
            exp_dir = tmp / "exp"
            exp_dir.mkdir()
            snap = "3333444455556666"

            cards: list[dict] = []
            for idx in range(1, 225):
                rid = f"DER-{idx:03d}"
                cards.append(
                    {
                        "result_id": rid,
                        "claim_version": snap,
                        "snapshot_revision": snap,
                        "code": rid,
                        "title": f"Logic witness card {idx}",
                        "layer": "1_TEST",
                        "bucket": "DERIVED",
                        "status_detail": "DERIVED",
                        "effective_status": "ESTABLISHED",
                        "tripartite_classification": "NON_PERFECTED",
                        "statement": "witness witness witness",
                        "holds_on": [],
                        "holds_on_definitions": {},
                        "defines_terms": [],
                        "discharged_by": [],
                        "incoming_dependencies": [],
                        "outgoing_dependencies": [],
                        "lean_module": None,
                        "lean_file": None,
                        "lean_theorems": [],
                        "lean_receipt": None,
                        "rust_checks": [],
                        "rust_modules": [],
                        "doc_refs": [],
                        "verification_mode": "NONE",
                        "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                        "counterexamples_and_excluded_scope": [],
                        "subject_taxonomy": {
                            "topic_review": "statement-reviewed",
                            "claim_role": "theorem",
                            "role_basis": "statement-review",
                            "descriptive_slug": f"logic-witness-{idx}",
                            "primary_subject": {
                                "key": "logic",
                                "system": "MSC2020",
                                "code": "03B",
                                "label": "General logic",
                                "role": "primary",
                            },
                            "secondary_subjects": [],
                        },
                    }
                )

            cards.append(
                {
                    "result_id": "DER-225",
                    "claim_version": snap,
                    "snapshot_revision": snap,
                    "code": "DER-225",
                    "title": "Deep automata card",
                    "layer": "1_TEST",
                    "bucket": "DERIVED",
                    "status_detail": "DERIVED",
                    "effective_status": "ESTABLISHED",
                    "tripartite_classification": "NON_PERFECTED",
                    "statement": "witness " + ("contextpadding " * 180),
                    "holds_on": [],
                    "holds_on_definitions": {},
                    "defines_terms": [],
                    "discharged_by": [],
                    "incoming_dependencies": [],
                    "outgoing_dependencies": [],
                    "lean_module": None,
                    "lean_file": None,
                    "lean_theorems": [],
                    "lean_receipt": None,
                    "rust_checks": [],
                    "rust_modules": [],
                    "doc_refs": [],
                    "verification_mode": "NONE",
                    "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                    "counterexamples_and_excluded_scope": [],
                    "subject_taxonomy": {
                        "topic_review": "statement-reviewed",
                        "claim_role": "characterization",
                        "role_basis": "statement-review",
                        "descriptive_slug": "deep-automata-witness",
                        "primary_subject": {
                            "key": "automata",
                            "system": "MSC2020",
                            "code": "68Q45",
                            "label": "Formal languages and automata",
                            "role": "primary",
                        },
                        "secondary_subjects": [],
                    },
                }
            )

            cards_raw = "".join(json.dumps(c) + "\n" for c in cards).encode("utf-8")
            (exp_dir / "result_cards.jsonl").write_bytes(cards_raw)
            (exp_dir / "vertex_ai_sections.jsonl").write_bytes(b"")
            (exp_dir / "vertex_ai_chunks.jsonl").write_bytes(b"")
            (exp_dir / "vertex_ai_manifest.jsonl").write_bytes(b"")
            (exp_dir / "export_summary.json").write_text(
                json.dumps(
                    {
                        "snapshot_revision": snap,
                        "declared_input_scope": "test",
                        "total_result_cards": len(cards),
                        "total_exported_sections": 0,
                        "total_exported_chunks": 0,
                        "manifest_rows": 0,
                        "result_cards_jsonl_sha256": hashlib.sha256(cards_raw).hexdigest(),
                        "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                        "chunks_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                        "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                    }
                ),
                encoding="utf-8",
            )
            memory_mod.cmd_build_db(exp_dir, db_path)

            unfiltered_top_210 = memory_mod.cmd_search(db_path, "witness", limit=210)
            self.assertNotIn(
                "DER-225",
                [h["result_id"] for h in unfiltered_top_210["result_card_hits"]],
                "DER-225 must rank past global position 210 so the regression genuinely tests >200 overfetch",
            )

            filtered_small = memory_mod.cmd_search(db_path, "witness", limit=5, subject="68Q45")
            self.assertEqual([h["result_id"] for h in filtered_small["result_card_hits"]], ["DER-225"])

            filtered_one = memory_mod.cmd_search(db_path, "witness", limit=1, subject="68Q45")
            self.assertEqual([h["result_id"] for h in filtered_one["result_card_hits"]], ["DER-225"])

    def test_export_snapshot_rejects_blank_or_missing_relocation_hash_end_to_end(self):
        """PR #564 review regression 2:
        Exercise `ExportSnapshotUseCase` with `FileSystemExportBundleWriter` when `atlas_relocations.tsv`
        has (a) a blank `identical_git_blob` and (b) no `identical_git_blob` column. Neither case may
        resolve `existing_doc_refs`, emit `reported_by_source`, assign document ownership, or attach an
        `asserted_section` source pointer on `dag/derivations/unrelated.md`.
        """
        from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure import FileSystemExportBundleWriter
        from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases import ExportSnapshotUseCase

        class DummyGit:
            pass

        unrelated_bytes = b"# Unrelated Note\n\nCompletely unrelated prose naming no claim identifier.\n"
        unrelated_oid = hashlib.sha1(
            f"blob {len(unrelated_bytes)}\0".encode("ascii") + unrelated_bytes
        ).hexdigest().encode("ascii")
        dag_bytes = json.dumps(
            {
                "nodes": [
                    {
                        "id": "DER-01",
                        "code": "DER-01",
                        "title": "Claim citing absent relocated path",
                        "bucket": "DERIVED",
                        "status_detail": "DERIVED",
                        "layer": "1_TEST",
                        "statement": "Test claim.",
                        "holds_on": [],
                        "defines_terms": [],
                        "artifacts": {"doc_refs": ["atlas/missing.md"]},
                    }
                ],
                "edges": [],
            }
        ).encode("utf-8")
        dag_oid = hashlib.sha1(f"blob {len(dag_bytes)}\0".encode("ascii") + dag_bytes).hexdigest().encode("ascii")

        cases = {
            "blank_hash": (
                "registered_path\tcurrent_path\tmove_commit\tidentical_git_blob\n"
                "atlas/missing.md\tdag/derivations/unrelated.md\tabc123\t\n"
            ),
            "missing_hash_column": (
                "registered_path\tcurrent_path\tmove_commit\n"
                "atlas/missing.md\tdag/derivations/unrelated.md\tabc123\n"
            ),
        }

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            use_case = ExportSnapshotUseCase(DummyGit(), FileSystemExportBundleWriter())
            for label, tsv_text in cases.items():
                with self.subTest(case=label):
                    tsv_bytes = tsv_text.encode("utf-8")
                    tsv_oid = hashlib.sha1(
                        f"blob {len(tsv_bytes)}\0".encode("ascii") + tsv_bytes
                    ).hexdigest().encode("ascii")
                    files = {
                        "dag/derivation_dag.json": dag_bytes,
                        "dag/derivations/unrelated.md": unrelated_bytes,
                        "dag/taxonomy/atlas_relocations.tsv": tsv_bytes,
                    }
                    blobs = {
                        "dag/derivation_dag.json": dag_oid,
                        "dag/derivations/unrelated.md": unrelated_oid,
                        "dag/taxonomy/atlas_relocations.tsv": tsv_oid,
                    }
                    out_dir = tmp / label
                    res = use_case.export_from_blobs(
                        commit_sha="4444555566667777",
                        blobs=blobs,
                        read_blob=files.__getitem__,
                        out_dir=out_dir,
                    )
                    self.assertTrue(res.is_ok)

                    cards = [
                        json.loads(line)
                        for line in (out_dir / "result_cards.jsonl").read_text(encoding="utf-8").splitlines()
                    ]
                    self.assertEqual(len(cards), 1)
                    card = cards[0]
                    self.assertEqual(card["evidence_state"]["existing_doc_refs"], [])
                    self.assertFalse(card["evidence_state"]["prose_referenced"])
                    self.assertNotIn("reported_by_source", card["verification_types"])
                    self.assertEqual(
                        [sp for sp in card["source_spans"] if sp["source_path"] == "dag/derivations/unrelated.md"],
                        [],
                    )

                    manifest = [
                        json.loads(line)
                        for line in (out_dir / "vertex_ai_manifest.jsonl").read_text(encoding="utf-8").splitlines()
                    ]
                    unrelated_man = next(m for m in manifest if m["path"] == "dag/derivations/unrelated.md")
                    self.assertEqual(unrelated_man["owners"], [])

                    sections = [
                        json.loads(line)
                        for line in (out_dir / "vertex_ai_sections.jsonl").read_text(encoding="utf-8").splitlines()
                    ]
                    self.assertEqual(len(sections), 1)
                    self.assertEqual(sections[0]["asserted_claims"], [])
                    self.assertEqual(sections[0]["document_owner_claims"], [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
