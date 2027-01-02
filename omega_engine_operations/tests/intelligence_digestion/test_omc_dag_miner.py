"""Unit tests for OMC DAG data types, mining, obstruction extraction, and archival.

Governing Councils: Logos Thanatos / Council Nomos / Panepistimion
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine.moscow.woland.domain.intelligence_digestion.omc_dag_models import (
    CodeCompliance,
    NaturalScienceGates,
    OMCMonographAuditRecord,
    OMCPRReviewRecord,
    OMCRecordType,
    OMCSubsystemAuditRecord,
    parse_omc_dict,
    parse_omc_line,
    parse_omc_markdown,
)
from omega_engine.moscow.woland.use_cases.intelligence_digestion.omc_dag_miner import (
    CORPORA_MANIFEST_SCHEMA,
    OMC_ARCHIVE_RECEIPT_SCHEMA,
    OMCDagMiner,
    devour_and_archive_omc_dags,
)


def test_omc_monograph_record_cleared() -> None:
    rec = OMCMonographAuditRecord(
        audit_id="omc_report_test_clean",
        target="omega_research/programs/test.md",
        target_hash="a" * 64,
        verdict="GO",
        audited_files=["test.md"],
        decisive_blockers=[],
        natural_science_gates=NaturalScienceGates(),
        code_compliance=CodeCompliance(),
        what_survived=["INV_01"],
        authority_effect="None",
    )
    assert not rec.has_obstructions()
    assert rec.is_cleared()
    assert rec.get_obstructions() == []


def test_omc_monograph_record_obstructed() -> None:
    rec = OMCMonographAuditRecord(
        audit_id="omc_report_test_blocked",
        target="omega_research/programs/test.md",
        target_hash="b" * 64,
        verdict="NO_GO",
        decisive_blockers=[
            "LIMIT_HONESTY_VIOLATION: Unhedged continuum extrapolation without finite bound"
        ],
        natural_science_gates=NaturalScienceGates(limit_honesty="FAIL"),
        authority_effect="None",
    )
    assert rec.has_obstructions()
    assert not rec.is_cleared()
    obstructions = rec.get_obstructions()
    assert len(obstructions) >= 1
    assert any("LIMIT_HONESTY_VIOLATION" in obs for obs in obstructions)


def test_omc_pr_review_record_validation() -> None:
    # Passing PR review
    pass_rec = OMCPRReviewRecord(
        pr_number=42,
        verdict="PREFLIGHT_PASS",
        checks={"linter": "PASS", "claims": "PASS"},
        authority_effect="None",
    )
    assert pass_rec.is_cleared()
    assert not pass_rec.has_obstructions()

    # Failing PR review
    fail_rec = OMCPRReviewRecord(
        pr_number=43,
        verdict="FAIL",
        checks={"linter": "FAIL"},
        authority_effect="None",
    )
    assert fail_rec.has_obstructions()
    assert not fail_rec.is_cleared()
    assert "PR_CHECK_FAILED:linter" in fail_rec.get_obstructions()


def test_omc_subsystem_audit_record_validation() -> None:
    sub_pass = OMCSubsystemAuditRecord(
        module="omega_general_relativity",
        subsystem="regge_4d",
        verdict="PASS",
        checks={"integration": "PASS"},
        authority_effect="None",
    )
    assert sub_pass.is_cleared()

    sub_fail = OMCSubsystemAuditRecord(
        module="omega_general_relativity",
        subsystem="regge_4d",
        verdict="FAIL",
        checks={"integration": "FAIL"},
        authority_effect="None",
    )
    assert sub_fail.has_obstructions()
    assert "SUBSYSTEM_CHECK_FAILED:regge_4d:integration" in sub_fail.get_obstructions()


def test_parse_omc_markdown() -> None:
    md_content = """# OMC Report: Test Companion
**Audit Date:** 2026-09-15
**Target:** `omega_research/programs/test.md` (SHA-256: `1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef`)
**Verdict:** GO_WITH_OBLIGATIONS
**Unresolved Obligations / Blockers:** None
**Surviving Invariants:** INV_TEST_01; INV_TEST_02
"""
    rec = parse_omc_markdown(md_content, filename_stem="omc_report_test")
    assert rec.audit_id == "omc_report_test"
    assert rec.verdict == "GO_WITH_OBLIGATIONS"
    assert rec.decisive_blockers == []
    assert rec.is_cleared()
    assert len(rec.what_survived) == 2


def test_omc_dag_miner_mock_cycle(tmp_path: Path) -> None:
    repo_root = tmp_path
    omc_dir = repo_root / "_intelligence" / "omc_dags"
    omc_dir.mkdir(parents=True)
    data_types_dir = omc_dir / "data_types"
    data_types_dir.mkdir()

    # 1. Cleared Monograph Audit JSONL
    cleared_monograph = omc_dir / "omc_report_001_clean.jsonl"
    cleared_monograph.write_text(
        json.dumps(
            {
                "audit_id": "omc_report_001_clean",
                "target": "programs/clean.md",
                "target_hash": "c" * 64,
                "verdict": "GO",
                "audited_files": ["clean.md"],
                "decisive_blockers": [],
                "natural_science_gates": {
                    "dimensional_hygiene": "PASS",
                    "limit_honesty": "PASS",
                    "gauge_invariance": "PASS",
                    "synthetic_curves_free": "PASS",
                    "formal_mechanization": "PASS",
                },
                "authority_effect": "None",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    # 2. Cleared PR Review JSONL
    cleared_pr = omc_dir / "pr_review_100.jsonl"
    cleared_pr.write_text(
        json.dumps(
            {
                "pr_number": 100,
                "verdict": "PREFLIGHT_PASS",
                "checks": {"status": "PASS"},
                "authority_effect": "None",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    # 3. Cleared Markdown companion
    cleared_md = omc_dir / "omc_report_companion.md"
    cleared_md.write_text(
        """# OMC Companion
**Audit Date:** 2026-09-10
**Target:** `programs/test.md` (SHA-256: `dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd`)
**Verdict:** GO
**Unresolved Obligations / Blockers:** None
""",
        encoding="utf-8",
    )

    # 4. Obstructed Monograph Audit JSONL (Active Blocker)
    obstructed_monograph = omc_dir / "omc_report_000_blocked.jsonl"
    obstructed_monograph.write_text(
        json.dumps(
            {
                "audit_id": "omc_report_000_blocked",
                "target": "programs/blocked.md",
                "target_hash": "e" * 64,
                "verdict": "NO_GO",
                "audited_files": ["blocked.md"],
                "decisive_blockers": [
                    "LIMIT_HONESTY_VIOLATION: Unhedged thermodynamic limit claim"
                ],
                "natural_science_gates": {
                    "dimensional_hygiene": "PASS",
                    "limit_honesty": "FAIL",
                    "gauge_invariance": "PASS",
                    "synthetic_curves_free": "PASS",
                    "formal_mechanization": "PASS",
                },
                "authority_effect": "None",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    # 5. Dummy file in data_types/ (should be ignored)
    schema_file = data_types_dir / "omc_dag_data_type.py"
    schema_file.write_text("# schema definition\n", encoding="utf-8")

    miner = OMCDagMiner(repo_root)

    # --- Test Dry Run ---
    dry_receipt = miner.devour_and_archive(dry_run=True)
    assert dry_receipt["status"] == "PASS"
    assert dry_receipt["dry_run"] is True
    assert dry_receipt["total_files_examined"] == 4
    assert dry_receipt["files_archived_count"] == 3
    assert dry_receipt["files_retained_count"] == 1
    assert "omc_report_000_blocked.jsonl" in dry_receipt["files_retained_with_active_obstructions"]

    # Verify nothing was moved during dry run
    assert cleared_monograph.is_file()
    assert cleared_pr.is_file()
    assert cleared_md.is_file()
    assert obstructed_monograph.is_file()
    assert not (repo_root / "_intelligence" / "archive" / "omc_dags").exists()

    # --- Test Live Execution ---
    live_receipt = miner.devour_and_archive(dry_run=False)
    assert live_receipt["status"] == "PASS"
    assert live_receipt["dry_run"] is False
    assert live_receipt["files_archived_count"] == 3
    assert live_receipt["files_retained_count"] == 1

    # Verify cleared files were moved to archive
    archive_dir = repo_root / "_intelligence" / "archive" / "omc_dags"
    assert (archive_dir / "omc_report_001_clean.jsonl").is_file()
    assert (archive_dir / "pr_review_100.jsonl").is_file()
    assert (archive_dir / "omc_report_companion.md").is_file()

    # Verify cleared files no longer exist in omc_dags
    assert not cleared_monograph.exists()
    assert not cleared_pr.exists()
    assert not cleared_md.exists()

    # Verify obstructed file REMAINS in active omc_dags
    assert (omc_dir / "omc_report_000_blocked.jsonl").is_file()

    # Verify data_types/ was not touched
    assert schema_file.is_file()

    # Verify manifest was updated
    manifest_path = repo_root / "_intelligence" / "archive" / "corpora_archive_manifest.json"
    assert manifest_path.is_file()
    manifest_data = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest_data["schema_version"] == CORPORA_MANIFEST_SCHEMA
    assert manifest_data["status"] == "ACTIVE_OBSTRUCTIONS_RETAINED"
    assert "omc_dags" in manifest_data
    assert manifest_data["omc_dags"]["files_archived_count"] == 3
    assert manifest_data["omc_dags"]["files_retained_count"] == 1
    assert manifest_data["omc_dags"]["files_retained_with_active_obstructions"][0]["filename"] == "omc_report_000_blocked.jsonl"


@pytest.mark.parametrize("tail", [b"not json\n", b"\xff\n"])
def test_partly_unreadable_audit_is_retained(tmp_path: Path, tail: bytes) -> None:
    directory = tmp_path / "_intelligence" / "omc_dags"
    directory.mkdir(parents=True)
    source = directory / "mixed.jsonl"
    original = json.dumps({"pr_number": 1, "verdict": "PASS"}).encode() + b"\n" + tail
    source.write_bytes(original)
    receipt = OMCDagMiner(tmp_path).devour_and_archive()
    assert receipt["files_archived_count"] == 0
    assert receipt["files_retained_count"] == 1
    assert source.read_bytes() == original
    assert not (tmp_path / "_intelligence/archive/omc_dags/mixed.jsonl").exists()


@pytest.mark.parametrize("verdict", ["UNKNOWN", "REFUSE_UNTIL_WITNESSED", "UNRECOGNIZED"])
def test_unknown_monograph_verdict_is_not_cleared(verdict: str) -> None:
    record = OMCMonographAuditRecord(audit_id="unknown", target="paper.md", target_hash="a" * 64, verdict=verdict)
    assert not record.is_cleared()


def test_missing_target_digest_is_not_fabricated() -> None:
    with pytest.raises(ValueError, match="digest"):
        parse_omc_markdown("**Verdict:** GO\n")


def test_archive_collision_preserves_both_files(tmp_path: Path) -> None:
    source_dir = tmp_path / "_intelligence/omc_dags"
    archive_dir = tmp_path / "_intelligence/archive/omc_dags"
    source_dir.mkdir(parents=True)
    archive_dir.mkdir(parents=True)
    source = source_dir / "audit.jsonl"
    source.write_text(json.dumps({"pr_number": 1, "verdict": "PASS"}), encoding="utf-8")
    destination = archive_dir / source.name
    destination.write_bytes(b"historical bytes")
    original = source.read_bytes()
    with pytest.raises(FileExistsError):
        OMCDagMiner(tmp_path).devour_and_archive()
    assert source.read_bytes() == original
    assert destination.read_bytes() == b"historical bytes"


def test_repeated_archive_preserves_previous_custody(tmp_path: Path) -> None:
    source_dir = tmp_path / "_intelligence/omc_dags"
    source_dir.mkdir(parents=True)
    source = source_dir / "first.jsonl"
    source.write_text(json.dumps({"pr_number": 1, "verdict": "PASS"}), encoding="utf-8")
    miner = OMCDagMiner(tmp_path)
    miner.devour_and_archive()
    first = json.loads(miner.manifest_path.read_text(encoding="utf-8"))["omc_dags"]
    miner.devour_and_archive()
    repeated = json.loads(miner.manifest_path.read_text(encoding="utf-8"))["omc_dags"]
    assert repeated["files_archived"] == first["files_archived"]
    assert repeated["file_sha256"] == first["file_sha256"]


def test_manifest_write_failure_keeps_original(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    source_dir = tmp_path / "_intelligence/omc_dags"
    source_dir.mkdir(parents=True)
    source = source_dir / "audit.jsonl"
    source.write_text(json.dumps({"pr_number": 1, "verdict": "PASS"}), encoding="utf-8")
    original = source.read_bytes()
    miner = OMCDagMiner(tmp_path)

    def fail_write(**_kwargs):
        raise OSError("manifest unavailable")

    monkeypatch.setattr(miner, "_update_corpora_manifest", fail_write)
    with pytest.raises(OSError, match="manifest unavailable"):
        miner.devour_and_archive()
    assert source.read_bytes() == original
