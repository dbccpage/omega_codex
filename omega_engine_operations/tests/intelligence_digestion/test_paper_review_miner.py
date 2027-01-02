"""Unit tests for PaperReviewMiner and paper_review_models.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
import pytest
from pydantic import ValidationError
import yaml

from omega_engine.moscow.woland.domain.intelligence_digestion.paper_review_models import (
    AccomplishmentItem,
    AccomplishmentKind,
    FailureObstructionItem,
    ObstructionKind,
    PaperReviewDigestRecord,
    RecordType,
    ReviewStatus,
    ReviewSummary,
    Severity,
)
from omega_engine.moscow.woland.use_cases.intelligence_digestion.paper_review_miner import (
    DIGEST_SCHEMA_VERSION,
    PaperReviewMiner,
)


def test_models_serialization_and_deserialization() -> None:
    """Tests Pydantic validation and round-trip JSON-L serialization."""
    rec = PaperReviewDigestRecord(
        record_id="rev_rec_test_001",
        review_source="_intelligence/omega_paper_reviews/mock_paper",
        paper_id="001_mock_paper",
        record_type=RecordType.SWARM_REVIEW,
        status=ReviewStatus.PASS,
        timestamp_utc="2026-10-08T12:00:00Z",
        accomplished=[
            AccomplishmentItem(
                item_id="acc_001",
                kind=AccomplishmentKind.STAGE_PASSED,
                scope="001_mock_paper:preflight",
                details="Preflight completed cleanly.",
            ),
            AccomplishmentItem(
                item_id="acc_002",
                kind=AccomplishmentKind.TESTS_PASSED,
                scope="001_mock_paper:tests",
                details="42 tests passed.",
                evidence_ref="sha256:11223344",
            ),
        ],
        failures=[
            FailureObstructionItem(
                item_id="obs_001",
                kind=ObstructionKind.RESTRICTED_WORD,
                stage_or_phase="dialect_firewall",
                severity=Severity.P2,
                description="Restricted word 'proves' detected in prose.",
                negative_fixture="Theorem 1 proves that X holds.",
            )
        ],
        summary=ReviewSummary(
            stages_run=2,
            stages_passed=2,
            stages_blocked=0,
            total_errors=0,
            total_warnings=1,
            verdict="PASS_WITH_WARNINGS",
        ),
        artifacts_examined=["mock_receipt.json"],
    )

    line = rec.to_json_line()
    assert "\n" not in line
    reconstructed = PaperReviewDigestRecord.from_json_line(line)
    assert reconstructed.record_id == "rev_rec_test_001"
    assert reconstructed.paper_id == "001_mock_paper"
    assert len(reconstructed.accomplished) == 2
    assert len(reconstructed.failures) == 1
    assert reconstructed.failures[0].kind == ObstructionKind.RESTRICTED_WORD


def test_negative_controls() -> None:
    """Ensures illegal authority_effect, invalid schemas, or malformed data raise ValidationError."""
    valid_payload = {
        "record_id": "rev_rec_valid",
        "schema_version": DIGEST_SCHEMA_VERSION,
        "authority_effect": "None",
        "review_source": "mock_path",
        "paper_id": "mock_paper",
        "record_type": "swarm_review",
        "status": "PASS",
        "timestamp_utc": "2026-10-08T12:00:00Z",
        "accomplished": [],
        "failures": [],
        "summary": {
            "stages_run": 0,
            "stages_passed": 0,
            "stages_blocked": 0,
            "total_errors": 0,
            "total_warnings": 0,
            "verdict": "OK",
        },
        "artifacts_examined": [],
    }

    # 1. Illegal authority_effect
    with pytest.raises(ValidationError):
        bad_auth = dict(valid_payload, authority_effect="Authorized")
        PaperReviewDigestRecord.model_validate(bad_auth)

    # 2. Illegal schema_version
    with pytest.raises(ValidationError):
        bad_schema = dict(valid_payload, schema_version="omega.legacy.schema.v0")
        PaperReviewDigestRecord.model_validate(bad_schema)

    # 3. Invalid record_type
    with pytest.raises(ValidationError):
        bad_type = dict(valid_payload, record_type="invalid_type")
        PaperReviewDigestRecord.model_validate(bad_type)

    # 4. Invalid status
    with pytest.raises(ValidationError):
        bad_st = dict(valid_payload, status="NON_CANONICAL_STATUS")
        PaperReviewDigestRecord.model_validate(bad_st)


def test_yaml_schema_parity() -> None:
    """Verifies that paper_review_digest.yaml exists and defines expected properties."""
    repo_root = Path(__file__).resolve().parents[3]
    yaml_path = repo_root / "_intelligence" / "omega_paper_reviews" / "data_types" / "paper_review_digest.yaml"
    assert yaml_path.is_file(), f"Missing YAML schema at {yaml_path}"

    schema = yaml.safe_load(yaml_path.read_text(encoding="utf-8"))
    assert schema.get("title") == "Paper Review Digest Record"
    assert "$defs" in schema
    assert "RecordType" in schema["$defs"]
    assert "ReviewStatus" in schema["$defs"]
    assert "AccomplishmentKind" in schema["$defs"]
    assert "ObstructionKind" in schema["$defs"]

    yaml_required = set(schema.get("required", []))
    pydantic_required = set(PaperReviewDigestRecord.model_fields.keys())
    assert yaml_required.issubset(pydantic_required)


def test_miner_mock_cycle(tmp_path: Path) -> None:
    """Tests PaperReviewMiner extraction, JSON-L emission, and farming on mock directory."""
    repo_root = tmp_path
    reviews_dir = repo_root / "_intelligence" / "omega_paper_reviews"
    reviews_dir.mkdir(parents=True)

    # 1. Create a mock swarm receipt
    receipt_data = {
        "receipt_schema": "omega.swarm_self_review.v1",
        "review_id": "MOCK_REV_001",
        "paper_id": "001_mock_paper",
        "paper_path": "path/to/paper.md",
        "timestamp_utc": "2026-10-08T12:00:00Z",
        "overall_status": "NEEDS_REVISION",
        "stages": [
            {
                "stage_index": 0,
                "stage_name": "preflight",
                "status": "PASS",
                "errors": [],
                "warnings": [],
            },
            {
                "stage_index": 1,
                "stage_name": "formal_lean4",
                "status": "BLOCKED",
                "errors": ["[G4-lean] Theorem A uses non-standard axiom `sorry`"],
                "warnings": ["Restricted word 'proves' found 1 time(s)"],
            },
        ],
        "summary": {
            "stages_run": 2,
            "stages_passed": 1,
            "stages_blocked": 1,
            "total_errors": 1,
            "total_warnings": 1,
            "verdict": "REVISION_REQUIRED",
        },
    }
    receipt_file = reviews_dir / "001_mock_paper_swarm_receipt.json"
    receipt_file.write_text(json.dumps(receipt_data), encoding="utf-8")

    # 2. Run miner pipeline
    miner = PaperReviewMiner(repo_root)
    out_jsonl = reviews_dir / "paper_reviews_digest.jsonl"
    result = miner.run_pipeline(source_dir=reviews_dir, output_jsonl=out_jsonl, farm=False)

    assert result["total_records"] == 1
    assert result["total_accomplishments"] == 1
    assert result["total_failures"] == 3  # BLOCKED stage + error + warning
    assert out_jsonl.is_file()

    # 3. Verify emitted JSON-L
    lines = out_jsonl.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1
    record = PaperReviewDigestRecord.from_json_line(lines[0])
    assert record.paper_id == "001_mock_paper"
    assert record.status == ReviewStatus.NEEDS_REVISION
    assert record.summary.stages_passed == 1
    assert record.summary.stages_blocked == 1


def test_live_digest_jsonl_validity() -> None:
    """Validates the live paper_reviews_digest.jsonl file against the Pydantic model."""
    repo_root = Path(__file__).resolve().parents[3]
    digest_path = repo_root / "_intelligence" / "omega_paper_reviews" / "paper_reviews_digest.jsonl"
    if not digest_path.is_file():
        pytest.skip("paper_reviews_digest.jsonl has not been generated yet")

    lines = digest_path.read_text(encoding="utf-8").splitlines()
    assert len(lines) > 0, "Digest JSON-L file is empty"

    for idx, line in enumerate(lines):
        record = PaperReviewDigestRecord.from_json_line(line)
        assert record.authority_effect == "None"
        assert record.record_id.startswith("rev_rec_")
        assert len(record.paper_id) > 0
        assert isinstance(record.status, ReviewStatus)
        assert isinstance(record.record_type, RecordType)


def test_unreported_status_does_not_become_pass(tmp_path: Path) -> None:
    paper = tmp_path / "_intelligence/omega_paper_reviews/run/paper"
    paper.mkdir(parents=True)
    (paper / "run_all_receipt.json").write_text("{}", encoding="utf-8")
    record = PaperReviewMiner(tmp_path).scrape_paper_subdirectory(paper, "run")
    assert record is not None
    assert record.status == ReviewStatus.UNKNOWN
