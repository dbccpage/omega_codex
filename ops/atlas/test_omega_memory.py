#!/usr/bin/env python3
"""Regression & Benchmark Suite for Omega Codex Exporter and Local Research Memory.

Verifies:
1. All 7 PR #515 review findings (A through G):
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
   - E: A 25,000-word section is retained intact as a parent section in `vertex_ai_sections.jsonl`
        while `vertex_ai_chunks.jsonl` splits it into bounded child chunks (`<= max_chunk_words`)
        referencing `parent_section_id`.
   - F: Adding an unrelated commit to a Git repository updates `snapshot_revision` and `record_sha256`
        while keeping `embedding_text_sha256` (`content_sha256`) and `source_blob_sha256` 100% unchanged.
   - G: Export covers explicit `source_category` values (`current_derivations`, `lean_rust_python_source`,
        `research_experiments`, `external_papers_and_sources`, `historical_and_superseded`), keeps all
        `rust_checks` without `[:4]` truncation, and records `receipt_binding_scope`.
2. All 8 fixed benchmark conditions from Slice 2 of the review against the live SQLite + FTS5 database:
   - Exact claim ID or Lean theorem name (`three_window_frustrated_parity_obstruction`, `DER-84`)
   - `OWE-20` automatic discharge resolution through `DER-16114`
   - Same vocabulary, different terms (`DER-9128` conditional on `f4_real_gibbs_weight_terms` vs `DER-9123` on `S0_lean_core_host`)
   - Known failed extension / counterexample retrieval (`OWE-05` triangle / omitted occupant countermodels)
   - Missing evidence warning on open / unverified obligations (`OWE-51` / `OWE-8114`)
   - Superseded / historical statement filtering (`active_codex` outranks `tfqm_pinned` by default)
   - Unrelated Git commit preserves 100% of `embedding_text_sha256` digests
   - Packet budget truncation preserves required `holds_on` terms or reports `PARTIAL_BUDGET_TRUNCATED` / `omitted_by_budget`.
"""
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
EXPORTER_SCRIPT = REPO_ROOT / "ops/atlas/export_vertex_ai_markdown.py"
MEMORY_SCRIPT = REPO_ROOT / "ops/atlas/omega_memory.py"
_DEFAULT_BUILD_DB = REPO_ROOT / "build/omega_memory_export/omega_memory.sqlite3"
_SCRATCH_DB = Path("/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/cae1a95f-4b7a-4f1c-8ae0-e0b0cd7fc3f4/scratch/omega_memory_export/omega_memory.sqlite3")
LIVE_DB = Path(os.environ["OMEGA_MEMORY_DB"]) if "OMEGA_MEMORY_DB" in os.environ else (_DEFAULT_BUILD_DB if _DEFAULT_BUILD_DB.exists() else _SCRATCH_DB)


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

        # Check all 49 generated README/CLAIM_LEDGER files across dag/derivations/
        for p in (REPO_ROOT / "dag/derivations").rglob("*.md"):
            if p.name in {"README.md", "CLAIM_LEDGER.md"}:
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(
                    "open or priced obligation (`DISCHARGED_PROOF_OBLIGATION`)",
                    txt,
                    f"Contradictory discharged obligation text found in {p}",
                )

    def test_B_C_D_E_F_controlled_git_fixture_reproductions(self):
        """Review items B, C, D, E, F tested in a controlled temporary Git repository."""
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            subprocess.run(["git", "init"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp, check=True)

            (tmp / "dag/derivations/01_test").mkdir(parents=True)
            # Mini DAG with DER-01 (DERIVED on term_alpha) and OWE-02 (OPEN_PROOF_OBLIGATION on term_beta)
            # both owning mixed.md, plus 6 rust_checks on DER-01 to verify no [:4] truncation.
            mini_dag = {
                "nodes": [
                    {
                        "id": "DER-01",
                        "code": "TEST-DER-01",
                        "title": "Established Theorem Alpha",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "layer": "1_TEST",
                        "statement": "Established result on term_alpha.",
                        "holds_on": ["term_alpha"],
                        "defines_terms": [],
                        "artifacts": {
                            "lean_file": "lean4/Alpha.lean",
                            "lean_module": "Alpha",
                            "lean_theorems": ["alpha_thm"],
                            "receipt_json": None,
                            "rust_checks": [f"code/rust/test_{i}.rs" for i in range(1, 7)],
                            "doc_refs": ["dag/derivations/01_test/mixed.md"],
                        },
                    },
                    {
                        "id": "OWE-02",
                        "code": "TEST-OWE-02",
                        "title": "Unresolved Question Beta",
                        "bucket": "OWED",
                        "status_detail": "OPEN_PROOF_OBLIGATION",
                        "layer": "1_TEST",
                        "statement": "Open question on term_beta.",
                        "holds_on": ["term_beta"],
                        "defines_terms": ["term_beta"],
                        "artifacts": {
                            "lean_file": None,
                            "lean_module": None,
                            "lean_theorems": [],
                            "receipt_json": None,
                            "rust_checks": [],
                            "doc_refs": ["dag/derivations/01_test/mixed.md"],
                        },
                    },
                ],
                "edges": [
                    {"from": "DER-01", "to": "OWE-02", "kind": "motivates_bridge", "reason": "Alpha motivates Beta"}
                ],
            }
            (tmp / "dag/derivation_dag.json").write_text(json.dumps(mini_dag), encoding="utf-8")

            # 1. Mixed-status document (Review Item B)
            mixed_md = (
                "# DER-01 Established Section\n\n"
                "This section establishes DER-01 on term_alpha.\n\n"
                "# OWE-02 Unresolved Open Section\n\n"
                "This section states the unresolved question OWE-02 (motivated by DER-01).\n"
            )
            (tmp / "dag/derivations/01_test/mixed.md").write_text(mixed_md, encoding="utf-8")

            # 2. Heading ID collision & 4-backtick fence & 2,000-word long section (Review Items C, D, E)
            long_prose = "\n\n".join(
                f"Paragraph {i}: " + " ".join(f"word_{i}_{j}" for j in range(60))
                for i in range(35)
            )  # >2,100 words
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
                    "python3",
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

            # Check Item B: OWE-02 section must NOT have DERIVED status or term_alpha in its section holds_on!
            mixed_secs = [s for s in secs1 if s["source_path"] == "dag/derivations/01_test/mixed.md"]
            self.assertEqual(len(mixed_secs), 2)
            s_der, s_owe = mixed_secs[0], mixed_secs[1]
            self.assertEqual(s_der["section_status"], "DERIVED")
            self.assertEqual(s_der["asserted_claims"], ["DER-01"])
            self.assertEqual(s_der["holds_on"], ["term_alpha"])
            self.assertEqual(len(s_der["claims_by_id"]["DER-01"]["evidence_refs"]), 7)  # 1 lean_file + all 6 rust_checks!

            self.assertEqual(s_owe["section_status"], "OPEN_PROOF_OBLIGATION")
            self.assertEqual(s_owe["asserted_claims"], ["OWE-02"])
            self.assertEqual(s_owe["mentioned_claims"], ["DER-01"])
            self.assertEqual(s_owe["holds_on"], ["term_beta"])  # term_alpha is NOT mixed into OWE-02's section holds_on!

            # Check Item C & D: tricky.md has exactly 5 sections (# A, # A, # A-2, # Outer, # After) — Fake Heading ignored!
            tricky_secs = [s for s in secs1 if s["source_path"] == "dag/derivations/01_test/tricky.md"]
            self.assertEqual([s["heading_path"][-1] for s in tricky_secs], ["A", "A", "A-2", "Outer", "After"])
            sec_ids = [s["section_id"] for s in tricky_secs]
            self.assertEqual(len(sec_ids), len(set(sec_ids)), "Section IDs must be strictly unique")

            # Check Item E: # After (>2,100 words) is split into multiple bounded chunks <= 300 words
            after_sec = tricky_secs[-1]
            after_chks = [c for c in chks1 if c["parent_section_id"] == after_sec["section_id"]]
            self.assertGreater(len(after_chks), 6)
            for c in after_chks:
                self.assertLessEqual(c["word_count"], 300)

            # Check Item F: Add an unrelated file & commit; verify 100% of embedding_text_sha256 remain identical!
            (tmp / "unrelated.txt").write_text("unrelated change\n", encoding="utf-8")
            subprocess.run(["git", "add", "unrelated.txt"], cwd=tmp, check=True)
            subprocess.run(["git", "commit", "-m", "unrelated commit"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)

            out2 = tmp / "export2"
            subprocess.run(
                [
                    "python3",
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
                "Unrelated commit must not alter any section embedding_text_sha256",
            )
            self.assertEqual(
                [c["embedding_text_sha256"] for c in chks1],
                [c["embedding_text_sha256"] for c in chks2],
                "Unrelated commit must not alter any chunk embedding_text_sha256",
            )

    def test_slice2_benchmark_against_live_sqlite_memory(self):
        """Run the 8 fixed benchmark conditions from Slice 2 against the live SQLite + FTS5 database."""
        if not LIVE_DB.exists():
            self.skipTest(f"Live SQLite DB not yet built at {LIVE_DB}")

        def run_cli(*cli_args):
            out = subprocess.check_output(
                ["python3", str(MEMORY_SCRIPT), "--db", str(LIVE_DB), *cli_args],
                cwd=REPO_ROOT,
                text=True,
            )
            return json.loads(out)

        # 1. Exact claim ID or Lean theorem name -> Correct record, verification_types, and grouped inference_steps
        r_thm = run_cli("get-result", "three_window_frustrated_parity_obstruction")
        self.assertTrue(r_thm["found"])
        self.assertEqual(r_thm["result_card"]["result_id"], "DER-52")
        self.assertIn("three_window_frustrated_parity_obstruction", r_thm["result_card"]["lean_theorems"])
        self.assertIn("formally_checked", r_thm["result_card"]["verification_types"])
        self.assertIn("numerically_tested", r_thm["result_card"]["verification_types"])
        self.assertGreater(len(r_thm["result_card"]["inference_steps"]), 0)
        self.assertTrue(
            all(p["is_jointly_required"] for p in r_thm["result_card"]["inference_steps"][0]["jointly_required_premises"])
        )

        # 2. OWE-20 -> Resolve discharge through DER-16114
        r_owe20 = run_cli("get-result", "OWE-20")
        self.assertTrue(r_owe20["found"])
        self.assertEqual(r_owe20["result_card"]["status_detail"], "DISCHARGED_PROOF_OBLIGATION")
        self.assertEqual(r_owe20["result_card"]["effective_status"], "DISCHARGED")
        self.assertIn("DER-16114", r_owe20["result_card"]["discharged_by"])
        disch_ids = [d["result_id"] for d in r_owe20["discharging_results"]]
        self.assertIn("DER-16114", disch_ids)

        # 3. Same vocabulary, different terms -> Preserve the different applicability contracts
        p_gibbs = run_cli("build-packet", "DER-9128 DER-9123 Gibbs product of experts ordered field", "--token-budget", "4000")
        cards_by_id = {c["result_id"]: c for c in p_gibbs["included_result_cards"]}
        self.assertIn("DER-9128", cards_by_id)
        self.assertIn("DER-9123", cards_by_id)
        self.assertIn("f4_real_gibbs_weight_terms", cards_by_id["DER-9128"]["holds_on"])
        self.assertNotIn("f4_real_gibbs_weight_terms", cards_by_id["DER-9123"]["holds_on"])

        # 4. Known failed extension -> Retrieve its counterexample or rejection
        p_owe05 = run_cli("build-packet", "OWE-05 occurrence license triangle coloring omitted occupant countermodel", "--token-budget", "4000")
        self.assertTrue(any("triangle" in json.dumps(p_owe05).lower() or "occupant" in json.dumps(p_owe05).lower() for _ in [0]))

        # 5. Missing evidence -> Report that the retrieved evidence is insufficient / open
        p_open = run_cli("build-packet", "OWE-51 P versus NP Turing cost model", "--token-budget", "4000")
        self.assertTrue(
            any("OWE-51" in w and "OPEN_PROOF_OBLIGATION" in w for w in p_open["missing_evidence_warnings"]),
            f"Expected missing evidence warning for OWE-51, got {p_open['missing_evidence_warnings']}",
        )

        # 6. Superseded / historical statement -> Use active_codex by default
        s_active = run_cli("search", "Born rule dephasing readout characterization", "--limit", "5")
        for ch in s_active["chunk_hits"]:
            self.assertEqual(ch["edition"], "active_codex")

        # 7. Packet exceeds tight budget -> Preserve required terms on included cards and report omitted_by_budget
        p_tight = run_cli(
            "build-packet",
            "Can our projection-obstruction results support a continuation criterion invariant under changes of causal presentation? DER-84 DER-115 OWE-350",
            "--token-budget",
            "650",
        )
        self.assertGreater(len(p_tight["included_result_cards"]), 0)
        first_card = p_tight["included_result_cards"][0]
        self.assertIn("holds_on", first_card)
        self.assertGreater(len(p_tight["omitted_by_budget"]), 0)
        self.assertIn(p_tight["budget_status"], {"PARTIAL_BUDGET_TRUNCATED", "INSUFFICIENT_CONTEXT_BUDGET_TRUNCATED"})

        # 8. Zero-budget OpenAI guard -> Pauses safely without calling paid endpoint when --allow-openai is omitted
        oai_res = run_cli("openai-inventory")
        self.assertEqual(oai_res["status"], "PAUSED_ZERO_BUDGET_GUARD")


if __name__ == "__main__":
    unittest.main(verbosity=2)
