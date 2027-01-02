"""Unit and negative-control tests for controls.review_scoring_validator."""

from __future__ import annotations

import copy
import hashlib
import json
import re
from pathlib import Path

import pytest

from controls.review_scoring_validator import (
    extract_review_schema_from_markdown,
    main,
    validate_record,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
REVIEWING_MD = REPO_ROOT / "REVIEWING.md"


def _load_embedded_examples() -> tuple[dict, dict]:
    text = REVIEWING_MD.read_text(encoding="utf-8")
    blocks = re.findall(r"```json\s*\n(.*?)\n```", text, re.S)
    assert len(blocks) == 3, f"expected schema + 2 examples in REVIEWING.md, got {len(blocks)}"
    return json.loads(blocks[1]), json.loads(blocks[2])


@pytest.fixture(scope="module")
def schema() -> dict:
    return extract_review_schema_from_markdown(REVIEWING_MD)


@pytest.fixture()
def complete_example() -> dict:
    ex1, _ = _load_embedded_examples()
    return copy.deepcopy(ex1)


@pytest.fixture()
def incomplete_example() -> dict:
    _, ex2 = _load_embedded_examples()
    return copy.deepcopy(ex2)


def test_embedded_examples_pass_validation(
    schema: dict, complete_example: dict, incomplete_example: dict
) -> None:
    r1 = validate_record(complete_example, schema)
    assert r1.status == "PASS", r1.errors
    assert r1.errors == ()

    r2 = validate_record(incomplete_example, schema)
    assert r2.status == "PASS", r2.errors
    assert r2.errors == ()


def test_incomplete_assessment_cannot_emit_score_token(
    schema: dict, incomplete_example: dict
) -> None:
    bad = copy.deepcopy(incomplete_example)
    bad["implementation_assessment"]["score_token"] = "L3E"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("score_token == null" in e for e in report.errors)


def test_incomplete_assessment_cannot_conceal_established_e(
    schema: dict, incomplete_example: dict
) -> None:
    bad = copy.deepcopy(incomplete_example)
    bad["implementation_assessment"]["established_failure_ceiling"] = None
    bad["implementation_assessment"]["grade_ceiling"] = "B"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("established_failure_ceiling == 'E'" in e for e in report.errors)
    assert any("grade_ceiling == 'E'" in e for e in report.errors)


def test_complete_assessment_wrong_grade_minimum_rejected(
    schema: dict, complete_example: dict
) -> None:
    bad = copy.deepcopy(complete_example)
    bad["implementation_assessment"]["composite_grade"] = "A+"
    bad["implementation_assessment"]["score_token"] = "L1A+"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("composite_grade 'A+' != min(gates) 'A'" in e for e in report.errors)


def test_unknown_top_level_field_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["silent_authority_override"] = True
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any(e.startswith("schema:") for e in report.errors)


def test_non_none_authority_effect_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["authority_effect"] = "MergeAuthorized"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("authority_effect" in e for e in report.errors)


def test_test_accounting_imbalance_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["test_accounting"]["passed"] = 5
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("test_accounting: executed" in e for e in report.errors)


def test_test_accounting_reproduced_exceeds_executed_rejected(
    schema: dict, complete_example: dict
) -> None:
    bad = copy.deepcopy(complete_example)
    bad["test_accounting"]["independently_reproduced"] = 7
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("independently_reproduced" in e for e in report.errors)


def test_mutation_accounting_unbalanced_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["mutation_accounting"]["generated"] = 10
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("generated (10) != sum of outcomes (5)" in e for e in report.errors)


def test_empty_mutation_campaign_must_have_null_ratio(
    schema: dict, incomplete_example: dict
) -> None:
    bad = copy.deepcopy(incomplete_example)
    bad["mutation_accounting"]["conservative_ratio"] = 1.0
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("conservative_ratio == null" in e for e in report.errors)


def test_surviving_critical_mutant_caps_g4_at_e(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["mutation_accounting"]["critical_mutants_survived"] = 1
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("critical_mutants_survived > 0" in e for e in report.errors)


def test_review_capability_mismatch_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["review_capability_level"] = "L5"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("review_capability_level mismatch" in e for e in report.errors)


def test_certification_complete_with_incomplete_subject_rejected(
    schema: dict, incomplete_example: dict
) -> None:
    bad = copy.deepcopy(incomplete_example)
    bad["certification_complete"] = True
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("certification_complete cannot be true" in e for e in report.errors)


def test_duplicate_ids_rejected(schema: dict, complete_example: dict) -> None:
    bad = copy.deepcopy(complete_example)
    bad["evidence_references"].append(copy.deepcopy(bad["evidence_references"][0]))
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("duplicate ref_id" in e for e in report.errors)


def test_evidence_file_hash_check_passes_and_detects_mismatch(
    schema: dict, complete_example: dict, tmp_path: Path
) -> None:
    ev_file = tmp_path / "receipts" / "example_pow2_test.txt"
    ev_file.parent.mkdir(parents=True)
    payload = b"ok test receipt\n"
    ev_file.write_bytes(payload)
    digest = hashlib.sha256(payload).hexdigest()

    good = copy.deepcopy(complete_example)
    good["evidence_references"][0]["sha256"] = digest
    assert validate_record(good, schema, repo_root=tmp_path).status == "PASS"

    tampered = copy.deepcopy(good)
    ev_file.write_bytes(b"tampered receipt\n")
    report = validate_record(tampered, schema, repo_root=tmp_path)
    assert report.status == "FAIL"
    assert any("sha256 mismatch" in e for e in report.errors)


def test_cli_exit_codes(
    complete_example: dict, incomplete_example: dict, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    good_path = tmp_path / "good.json"
    good_path.write_text(json.dumps(complete_example), encoding="utf-8")
    rc = main([str(good_path), "--reviewing-md", str(REVIEWING_MD)])
    assert rc == 0
    assert json.loads(capsys.readouterr().out)["status"] == "PASS"

    bad = copy.deepcopy(incomplete_example)
    bad["certification_complete"] = True
    bad_path = tmp_path / "bad.json"
    bad_path.write_text(json.dumps(bad), encoding="utf-8")
    rc_bad = main([str(bad_path), "--reviewing-md", str(REVIEWING_MD)])
    assert rc_bad == 1
    out = json.loads(capsys.readouterr().out)
    assert out["status"] == "FAIL"
    assert out["error_count"] >= 1
