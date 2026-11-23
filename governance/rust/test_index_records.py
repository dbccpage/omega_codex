#!/usr/bin/env python3
"""Unit and negative-control tests for index_records.py and make_contract.py."""
from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import index_records  # noqa: E402
import make_contract  # noqa: E402


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _make_record(src_rel: str, src_bytes: bytes, complete: bool = True, boundary_rel: str | None = None, boundary_sha: str | None = None) -> bytes:
    src_sha = _sha(src_bytes)
    contract = {
        "AuthorityEffect": "None",
        "artifact": {"language": "Rust", "path": src_rel, "sha256": src_sha},
        "schema_version": "1.0.0",
    }
    evidence = [{"path": src_rel, "sha256": src_sha}]
    if boundary_rel and boundary_sha:
        evidence.append({"path": boundary_rel, "sha256": boundary_sha})
    gates = {g: ("D" if complete else None) for g in ("G1", "G2", "G3", "G4", "G5")}
    scoring = {
        "AuthorityEffect": "None",
        "artifact": {"language": "Rust", "path": src_rel, "sha256": src_sha},
        "assessor": "test",
        "basis": {g: f"{g} checked" for g in gates},
        "composite_grade": "D" if complete else None,
        "evaluation_timestamp": "2026-11-22T00:00:00+00:00",
        "evidence": evidence,
        "gates": gates,
        "is_complete": complete,
        "level": "L4",
        "level_basis": "Typed boundary oracle",
        "open_higher_grade_findings": ["sample finding"],
        "profile": "Exact",
        "rubric": {"path": "SCORING.md", "sha256": "0" * 64},
        "schema_version": "2.0.0",
        "score_token": "L4D" if complete else None,
    }
    c_legacy = "schema_id: finite-qm.code-companion.v1\nsubject: " + src_rel + "\n"
    c_raw = "# YAML 1.2 (JSON syntax). AuthorityEffect: None.\n" + json.dumps(contract, indent=2)
    s_raw = json.dumps(scoring, indent=2)
    cl_sha = _sha(c_legacy.encode("utf-8"))
    c_sha = _sha(c_raw.encode("utf-8"))
    s_sha = _sha(s_raw.encode("utf-8"))
    doc = {
        "AuthorityEffect": "None",
        "artifact": src_rel,
        "contract": contract,
        "contract_history": [
            {"sha256": cl_sha, "bytes": len(c_legacy.encode("utf-8")), "raw_utf8": c_legacy},
            {"sha256": c_sha, "bytes": len(c_raw.encode("utf-8")), "raw_utf8": c_raw},
        ],
        "current_contract": c_sha,
        "current_scoring": s_sha,
        "schema_version": "tfqm.contract-score.v1",
        "scoring_history": [{"sha256": s_sha, "bytes": len(s_raw.encode("utf-8")), "raw_utf8": s_raw}],
    }
    return (json.dumps(doc, indent=2) + "\n").encode("utf-8")


class GovernanceIndexAndMakeContractTests(unittest.TestCase):
    def _init_fixture_repo(self) -> tuple[tempfile.TemporaryDirectory[str], pathlib.Path]:
        tmp = tempfile.TemporaryDirectory(prefix="gov_idx_test_")
        root = pathlib.Path(tmp.name)
        (root / "code/rust/src/alpha").mkdir(parents=True, exist_ok=True)
        src_bytes = b"pub fn alpha_oracle() -> u32 { 42 }\n"
        (root / "code/rust/src/alpha/Cargo.toml").write_text("[package]\nname = \"alpha\"\nversion = \"0.1.0\"\n", encoding="utf-8")
        (root / "code/rust/src/alpha/lib.rs").write_bytes(src_bytes)
        (root / "code/rust/src/alpha/gap.rs").write_bytes(b"pub fn unassessed() {}\n")

        b_bytes = b"{\"cases\": 2}\n"
        (root / "code/rust/src/alpha/alpha_boundaries.json").write_bytes(b_bytes)
        rec_bytes = _make_record(
            "code/rust/src/alpha/lib.rs",
            src_bytes,
            complete=True,
            boundary_rel="code/rust/src/alpha/alpha_boundaries.json",
            boundary_sha=_sha(b_bytes),
        )
        rec_dir = root / "governance/rust/records/src/alpha/lib.rs"
        rec_dir.mkdir(parents=True, exist_ok=True)
        (rec_dir / "record.contract.score.yaml").write_bytes(rec_bytes)
        (rec_dir / "record.doc.yaml").write_text("title: alpha oracle module\n", encoding="utf-8")

        subprocess.run(["git", "-C", str(root), "init"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        subprocess.run(["git", "-C", str(root), "config", "core.autocrlf", "false"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.com"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)
        subprocess.run(["git", "-C", str(root), "add", "code", "governance"], check=True)
        subprocess.run(["git", "-C", str(root), "commit", "-m", "init"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return tmp, root

    def test_index_build_search_show_history_gaps_and_staleness(self) -> None:
        tmp, root = self._init_fixture_repo()
        self.addCleanup(tmp.cleanup)
        db = root / ".cache/rust_governance_records.sqlite3"
        stats = index_records.build_index(root, db)
        self.assertEqual(stats["indexed_records"], 1)
        self.assertEqual(stats["indexed_sources"], 2)

        conn = index_records.open_verified_db(root, db, allow_stale=False)
        try:
            shown = index_records.cmd_show(conn, "code/rust/src/alpha/lib.rs")
            self.assertEqual(len(shown["records"]), 1)
            self.assertEqual(shown["records"][0]["tier"], "L4D")

            hist = index_records.cmd_history(conn, "code/rust/src/alpha/lib.rs")
            self.assertEqual(len(hist["record_histories"][0]["entries"]), 3)

            hits = index_records.cmd_search(conn, "oracle", limit=5)
            self.assertEqual(len(hits["hits"]), 1)

            gaps = index_records.cmd_gaps(conn, crate="alpha", limit=10, only_stale=False)
            self.assertEqual(gaps["total_matching_gaps"], 1)
            self.assertEqual(gaps["sample"][0]["source_path"], "code/rust/src/alpha/gap.rs")
        finally:
            conn.close()

        # Mutate a record -> stale index rejection must trigger
        rec_file = root / "governance/rust/records/src/alpha/lib.rs/record.doc.yaml"
        rec_file.write_text("title: edited\n", encoding="utf-8")
        with self.assertRaises(RuntimeError):
            index_records.open_verified_db(root, db, allow_stale=False)
        conn_stale = index_records.open_verified_db(root, db, allow_stale=True)
        conn_stale.close()

        # Malformed record fails closed during rebuild
        (root / "governance/rust/records/src/alpha/lib.rs/record.contract.score.yaml").write_text("{bad json", encoding="utf-8")
        with self.assertRaises(json.JSONDecodeError):
            index_records.build_index(root, db)

    def test_make_contract_verify_scores_positive_and_stale_negative_control(self) -> None:
        tmp, root = self._init_fixture_repo()
        self.addCleanup(tmp.cleanup)

        proc_ok = subprocess.run(
            [sys.executable, str(pathlib.Path(make_contract.__file__)), "--root", str(root), "verify-scores", "--strict"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

        # Negative control 1: mutate boundary fixture hash without rebinding -> strict mode fails fast
        (root / "code/rust/src/alpha/alpha_boundaries.json").write_bytes(b"{\"cases\": 999}\n")
        proc_bad_bound = subprocess.run(
            [sys.executable, str(pathlib.Path(make_contract.__file__)), "--root", str(root), "verify-scores", "--strict"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(proc_bad_bound.returncode, 0)
        self.assertIn("stale boundary fixture sha256", proc_bad_bound.stdout)

        # Negative control 2: conflict when both canonical folder and legacy sibling exist
        (root / "code/rust/src/alpha/lib.contract.score.yaml").write_bytes(
            (root / "governance/rust/records/src/alpha/lib.rs/record.contract.score.yaml").read_bytes()
        )
        proc_conflict = subprocess.run(
            [sys.executable, str(pathlib.Path(make_contract.__file__)), "--root", str(root), "verify-scores"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(proc_conflict.returncode, 0)
        self.assertIn("conflict for code/rust/src/alpha/lib.rs", proc_conflict.stdout)


if __name__ == "__main__":
    unittest.main()
