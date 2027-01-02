"""Tests for DiffOracleCandidateChecker.

Verifies:
1. Syntax errors are caught and rejected without executing tests.
2. Static AST invariant (ZERO-FLOAT law) rejects float literals.
3. Failing test suite results in REJECTED verdict with failure excerpt.
4. Passing test suite results in ACCEPTED verdict with content-addressed receipt.
5. Unified diffs and hashes are recorded deterministically.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_woland.domain.evidence import CheckerVerdict
from omega_engine_woland.infrastructure.diff_oracle import (
    DiffOracleCandidateChecker,
)


def test_diff_oracle_syntax_error(tmp_path: Path) -> None:
    checker = DiffOracleCandidateChecker()
    bad_syntax = b"def broken_function(\n    return 42\n"

    res = checker.check_candidate(
        run_key="run_syntax_err",
        objective="Verify syntax checking",
        candidate_id="cand_bad_syntax",
        candidate_bytes=bad_syntax,
        carrier_context={},
    )

    assert res.is_ok
    check = res.unwrap()
    assert check.verdict == CheckerVerdict.REJECTED
    assert "SyntaxError" in check.reason
    assert check.checker_id == "external_diff_oracle"
    assert check.checker_receipt_sha256 is not None


def test_diff_oracle_zero_float_violation(tmp_path: Path) -> None:
    checker = DiffOracleCandidateChecker(enforce_zero_float=True)
    float_code = b"def calculate(x: int) -> float:\n    return x + 1.5\n"

    res = checker.check_candidate(
        run_key="run_float_violation",
        objective="Verify zero float law",
        candidate_id="cand_float",
        candidate_bytes=float_code,
        carrier_context={},
    )

    assert res.is_ok
    check = res.unwrap()
    assert check.verdict == CheckerVerdict.REJECTED
    assert "ZERO_FLOAT_LAW_VIOLATION" in check.reason


def test_diff_oracle_test_execution_pass_and_fail(tmp_path: Path) -> None:
    workspace = tmp_path / "workspace"
    domain_dir = workspace / "domain"
    tests_dir = workspace / "tests"
    domain_dir.mkdir(parents=True)
    tests_dir.mkdir(parents=True)

    base_file = domain_dir / "calc.py"
    test_file = tests_dir / "test_calc.py"

    base_file.write_text(
        "def add(a: int, b: int) -> int:\n    return a + b\n",
        encoding="utf-8",
    )
    test_file.write_text(
        "from domain.calc import add\n"
        "def test_add():\n"
        "    assert add(2, 3) == 5\n"
        "def test_add_negative():\n"
        "    assert add(-2, -3) == -5\n",
        encoding="utf-8",
    )

    checker = DiffOracleCandidateChecker()
    carrier_context = {
        "base_file_path": str(base_file),
        "test_file_path": str(test_file),
        "workspace_dir": str(workspace),
    }

    # 1. Defective candidate (fails test_add_negative)
    failing_cand = (
        "def add(a: int, b: int) -> int:\n"
        "    if a < 0:\n"
        "        return 0\n"
        "    return a + b\n"
    ).encode("utf-8")

    fail_res = checker.check_candidate(
        run_key="run_calc_test",
        objective="Test add function",
        candidate_id="cand_fail",
        candidate_bytes=failing_cand,
        carrier_context=carrier_context,
    )
    assert fail_res.is_ok
    fail_check = fail_res.unwrap()
    assert fail_check.verdict == CheckerVerdict.REJECTED
    assert "Test suite failed" in fail_check.reason
    assert "cand_fail" in checker.inspection_history
    fail_rec = checker.inspection_history["cand_fail"]
    assert "--- a/calc.py" in fail_rec.diff_text
    assert "+++ b/calc.py" in fail_rec.diff_text

    # 2. Passing candidate
    passing_cand = (
        "def add(a: int, b: int) -> int:\n"
        "    return a + b\n"
    ).encode("utf-8")

    pass_res = checker.check_candidate(
        run_key="run_calc_test",
        objective="Test add function",
        candidate_id="cand_pass",
        candidate_bytes=passing_cand,
        carrier_context=carrier_context,
    )
    assert pass_res.is_ok
    pass_check = pass_res.unwrap()
    assert pass_check.verdict == CheckerVerdict.ACCEPTED
    assert pass_check.reason == "All oracle tests passed successfully."

    # Verify receipt fields
    receipt = json.loads(pass_check.checker_receipt_bytes.decode("utf-8"))
    assert receipt["verdict"] == "ACCEPTED"
    assert receipt["test_exit_code"] == 0
    assert receipt["authority_effect"] == "None"
