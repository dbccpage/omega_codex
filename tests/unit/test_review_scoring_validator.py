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


# ---------------------------------------------------------------------------
# PR #2046 corrective pass: P0-001..P0-005 and REV-006..REV-013 regressions,
# plus an exhaustive independent-oracle campaign over the grading calculus.
# ---------------------------------------------------------------------------

import itertools

from controls.review_scoring_validator import (
    _validate_subject_assessment,
    strict_json_loads,
)

_ORACLE_RANK = {"E": 0, "D": 1, "C": 2, "B": 3, "A": 4, "A+": 5}
_ORACLE_GRADE = {rank: grade for grade, rank in _ORACLE_RANK.items()}
_ORACLE_GATE_STATES = (None, "E", "D", "C", "B", "A", "A+")
_ORACLE_CAPABILITIES = (None, "L1", "L2", "L3", "L4", "L5")
_GATE_NAMES = ("G1", "G2", "G3", "G4", "G5")


def _oracle_assessment(capability: str | None, gates: tuple) -> dict:
    """Independent reference implementation of the Section 15.2 calculus.

    Written from REVIEWING.md Sections 6 / 15.2 and the Section 16
    calibration scenarios only; it does not call the production helper.
    """
    assessed = [g for g in gates if g is not None]
    ceiling = _ORACLE_GRADE[min(_ORACLE_RANK[g] for g in assessed)] if assessed else None
    complete = capability is not None and len(assessed) == 5
    return {
        "standard": "REVIEWING.md@0.1.0",
        "capability_level": capability,
        "gates": dict(zip(_GATE_NAMES, gates)),
        "is_complete": complete,
        "grade_ceiling": ceiling,
        "established_failure_ceiling": "E" if "E" in assessed else None,
        "composite_grade": ceiling if complete else None,
        "score_token": f"{capability}{ceiling}" if complete else None,
    }


def test_exhaustive_oracle_all_100842_assessment_states() -> None:
    states = 0
    for capability in _ORACLE_CAPABILITIES:
        for gates in itertools.product(_ORACLE_GATE_STATES, repeat=5):
            assessment = _oracle_assessment(capability, gates)
            errors = _validate_subject_assessment("implementation_assessment", assessment)
            assert errors == [], (capability, gates, errors)

            # Ceiling inflation (or deflation) must always be refused.
            expected_ceiling = assessment["grade_ceiling"]
            wrong_ceiling = "A+" if expected_ceiling != "A+" else "E"
            mutated = copy.deepcopy(assessment)
            mutated["grade_ceiling"] = wrong_ceiling
            errors = _validate_subject_assessment("implementation_assessment", mutated)
            assert any("grade_ceiling" in e for e in errors), (capability, gates)

            if assessment["is_complete"]:
                mutated = copy.deepcopy(assessment)
                mutated["composite_grade"] = "A+" if expected_ceiling != "A+" else "E"
                errors = _validate_subject_assessment("implementation_assessment", mutated)
                assert any("composite_grade" in e for e in errors), (capability, gates)
                mutated = copy.deepcopy(assessment)
                mutated["score_token"] = "L9Z"
                errors = _validate_subject_assessment("implementation_assessment", mutated)
                assert any("score_token" in e for e in errors), (capability, gates)
            states += 1
    assert states == 100842


def test_incomplete_grade_ceiling_inflation_rejected(
    schema: dict, incomplete_example: dict
) -> None:
    # The exact counterexample from the PR #2046 review (P0-001).
    bad = copy.deepcopy(incomplete_example)
    impl = bad["implementation_assessment"]
    impl["gates"] = {"G1": "A", "G2": "D", "G3": None, "G4": "B", "G5": "A"}
    impl["grade_ceiling"] = "A+"
    impl["established_failure_ceiling"] = None
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("min(assessed gates) 'D'" in e for e in report.errors)


def test_all_null_gates_require_null_ceiling() -> None:
    assessment = _oracle_assessment(None, (None, None, None, None, None))
    assert _validate_subject_assessment("review_assessment", assessment) == []
    assessment["grade_ceiling"] = "C"
    errors = _validate_subject_assessment("review_assessment", assessment)
    assert any("grade_ceiling 'C' != min(assessed gates) None" in e for e in errors)


def test_critical_mutant_survived_with_null_g4_rejected(
    schema: dict, incomplete_example: dict
) -> None:
    # P0-002: verification G4 is null in Example 2; a surviving critical
    # mutant is established failure and must not be concealed as null.
    bad = copy.deepcopy(incomplete_example)
    bad["mutation_accounting"].update(
        {
            "generated": 1,
            "killed": 0,
            "survived": 1,
            "demonstrably_equivalent": 0,
            "invalid": 0,
            "inconclusive": 0,
            "unrun": 0,
            "conservative_ratio": 0.0,
            "critical_mutants_survived": 1,
            "critical_mutants_unresolved": 0,
        }
    )
    assert bad["verification_system_assessment"]["gates"]["G4"] is None
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("critical_mutants_survived > 0" in e and "G4 == 'E'" in e for e in report.errors)

    # With G4 == "E" the same accounting is accepted.
    good = copy.deepcopy(bad)
    ver = good["verification_system_assessment"]
    ver["gates"]["G4"] = "E"
    ver["is_complete"] = True
    ver["composite_grade"] = "E"
    ver["score_token"] = "L2E"
    report = validate_record(good, schema)
    assert report.status == "PASS", report.errors


def test_critical_mutant_subset_accounting_rejected(
    schema: dict, complete_example: dict
) -> None:
    # P0-004: critical counts must be subsets of their outcome populations.
    bad = copy.deepcopy(complete_example)
    bad["mutation_accounting"]["critical_mutants_survived"] = 1  # survived == 0
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("critical_mutants_survived (1)" in e for e in report.errors)

    bad2 = copy.deepcopy(complete_example)
    bad2["mutation_accounting"]["critical_mutants_unresolved"] = 3  # inconclusive + unrun == 0
    report2 = validate_record(bad2, schema)
    assert report2.status == "FAIL"
    assert any("critical_mutants_unresolved (3)" in e for e in report2.errors)


def test_nonfinite_ratio_rejected_programmatically(
    schema: dict, complete_example: dict
) -> None:
    # P0-003: NaN must not slip through abs(nan - expected) > tol == False.
    bad = copy.deepcopy(complete_example)
    bad["mutation_accounting"]["conservative_ratio"] = float("nan")
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("conservative_ratio: must be finite" in e for e in report.errors)

    bad_inf = copy.deepcopy(complete_example)
    bad_inf["mutation_accounting"]["conservative_ratio"] = float("inf")
    report_inf = validate_record(bad_inf, schema)
    assert report_inf.status == "FAIL"
    # Infinity is refused either semantically (finite check) or by the
    # schema layer; either refusal is fail-closed.
    assert any("finite" in e or e.startswith("schema:") for e in report_inf.errors)


def test_strict_json_loads_rejects_constants_and_duplicate_keys() -> None:
    # P0-003 / REV-006 at the decoding layer.
    with pytest.raises(ValueError):
        strict_json_loads('{"conservative_ratio": NaN}')
    with pytest.raises(ValueError):
        strict_json_loads('{"conservative_ratio": Infinity}')
    with pytest.raises(ValueError):
        strict_json_loads('{"a": 1, "a": 2}')
    assert strict_json_loads('{"a": 1}') == {"a": 1}


def test_cli_rejects_nan_record(
    complete_example: dict, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    text = json.dumps(complete_example).replace('"conservative_ratio": 1.0', '"conservative_ratio": NaN')
    assert "NaN" in text
    record_path = tmp_path / "nan.json"
    record_path.write_text(text, encoding="utf-8")
    rc = main([str(record_path), "--reviewing-md", str(REVIEWING_MD)])
    assert rc == 1
    out = json.loads(capsys.readouterr().out)
    assert out["status"] == "FAIL"
    assert any("load_error" in e for e in out["errors"])


def test_report_distinguishes_check_kinds(
    schema: dict, complete_example: dict, tmp_path: Path
) -> None:
    # P0-005: without an evidence root, evidence checks are unassessed,
    # not silently implied by PASS.
    report = validate_record(complete_example, schema)
    assert report.status == "PASS", report.errors
    checks = report.to_dict()["checks"]
    assert checks["schema_validation"] == "performed"
    assert checks["semantic_validation"] == "performed"
    assert checks["evidence_existence"] == "unassessed"
    assert checks["evidence_integrity"] == "unassessed"

    ev_file = tmp_path / "receipts" / "example_pow2_test.txt"
    ev_file.parent.mkdir(parents=True)
    payload = b"ok test receipt\n"
    ev_file.write_bytes(payload)
    good = copy.deepcopy(complete_example)
    good["evidence_references"][0]["sha256"] = hashlib.sha256(payload).hexdigest()
    report2 = validate_record(good, schema, repo_root=tmp_path)
    assert report2.status == "PASS", report2.errors
    checks2 = report2.to_dict()["checks"]
    assert checks2["evidence_existence"] == "performed"
    assert checks2["evidence_integrity"] == "performed"


def test_schema_identity_recorded_in_report(schema: dict, complete_example: dict) -> None:
    # REV-011.
    report = validate_record(complete_example, schema)
    identity = report.to_dict()["schema"]
    assert identity["title"] == "ReviewScoringRecordV0"
    assert len(identity["sha256"]) == 64


def test_evidence_path_escape_and_absolute_rejected(
    schema: dict, complete_example: dict, tmp_path: Path
) -> None:
    # REV-007.
    outside = tmp_path.parent / "outside_evidence.txt"
    outside.write_bytes(b"outside\n")
    bad = copy.deepcopy(complete_example)
    bad["evidence_references"][0]["path_or_uri"] = "../outside_evidence.txt"
    bad["evidence_references"][0]["sha256"] = None
    report = validate_record(bad, schema, repo_root=tmp_path)
    assert report.status == "FAIL"
    assert any("escapes the evidence root" in e for e in report.errors)

    bad_abs = copy.deepcopy(complete_example)
    bad_abs["evidence_references"][0]["path_or_uri"] = str(outside)
    bad_abs["evidence_references"][0]["sha256"] = None
    report_abs = validate_record(bad_abs, schema, repo_root=tmp_path)
    assert report_abs.status == "FAIL"
    assert any("is absolute" in e for e in report_abs.errors)

    # Symlink inside the root pointing outside is also an escape.
    link = tmp_path / "linked.txt"
    link.symlink_to(outside)
    bad_link = copy.deepcopy(complete_example)
    bad_link["evidence_references"][0]["path_or_uri"] = "linked.txt"
    bad_link["evidence_references"][0]["sha256"] = None
    report_link = validate_record(bad_link, schema, repo_root=tmp_path)
    assert report_link.status == "FAIL"
    assert any("escapes the evidence root" in e for e in report_link.errors)


def test_uri_evidence_reported_unassessed_not_skipped(
    schema: dict, complete_example: dict, tmp_path: Path
) -> None:
    # REV-008.
    record = copy.deepcopy(complete_example)
    record["evidence_references"][0]["path_or_uri"] = "https://example.invalid/receipt.txt"
    record["evidence_references"][0]["sha256"] = None
    report = validate_record(record, schema, repo_root=tmp_path)
    assert report.status == "PASS", report.errors
    assert report.to_dict()["checks"]["evidence_remote_references"] == "unassessed"


def test_independence_cap_enforced_only_at_completion(
    schema: dict, complete_example: dict, incomplete_example: dict
) -> None:
    # REV-009: SELF_REVIEW caps review G4/G5 at C; Example 1's review
    # assessment is complete with G4 == G5 == 'A'.
    bad = copy.deepcopy(complete_example)
    bad["independence_level"] = "SELF_REVIEW"
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("Section 9.1" in e for e in report.errors)

    # Example 2 is SINGLE_AGENT_ROLE_SEPARATED (cap B) with review
    # G5 == 'A' but incomplete: the cap must not fire (normative example).
    report2 = validate_record(incomplete_example, schema)
    assert report2.status == "PASS", report2.errors


def test_unresolved_evidence_citation_rejected(
    schema: dict, complete_example: dict, incomplete_example: dict
) -> None:
    # REV-010.
    finding = copy.deepcopy(incomplete_example["findings"][0])
    finding["counterexample_or_evidence"] = "Replay is recorded in EV-MISSING-999."
    bad = copy.deepcopy(complete_example)
    bad["findings"] = [finding]
    report = validate_record(bad, schema)
    assert report.status == "FAIL"
    assert any("EV-MISSING-999" in e for e in report.errors)

    finding_ok = copy.deepcopy(finding)
    finding_ok["counterexample_or_evidence"] = "Replay is recorded in EV-EXAMPLE-001."
    good = copy.deepcopy(complete_example)
    good["findings"] = [finding_ok]
    report_ok = validate_record(good, schema)
    assert report_ok.status == "PASS", report_ok.errors


def test_ambiguous_schema_refused(tmp_path: Path) -> None:
    # REV-013.
    from controls.review_scoring_validator import extract_review_schema_from_markdown

    block_a = {"title": "ReviewScoringRecordV0", "type": "object", "properties": {"a": {}}}
    block_b = {"title": "ReviewScoringRecordV0", "type": "object", "properties": {"b": {}}}
    md = tmp_path / "REVIEWING.md"
    md.write_text(
        "```json\n" + json.dumps(block_a) + "\n```\n\n```json\n" + json.dumps(block_b) + "\n```\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="ambiguous"):
        extract_review_schema_from_markdown(md)

    md_same = tmp_path / "REVIEWING_SAME.md"
    md_same.write_text(
        "```json\n" + json.dumps(block_a) + "\n```\n\n```json\n" + json.dumps(block_a) + "\n```\n",
        encoding="utf-8",
    )
    assert extract_review_schema_from_markdown(md_same) == block_a
