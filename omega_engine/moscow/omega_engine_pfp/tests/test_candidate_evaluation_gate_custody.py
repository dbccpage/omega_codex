"""Unit tests for CandidateEvaluationGateV1 Merkle custody and ROP Result parity."""

from __future__ import annotations

from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_pfp.gate import (
    CandidateEvaluationGateV1,
    EvaluationDisposition,
    compute_checker_closure_digest,
)


def test_compute_checker_closure_digest_deterministic() -> None:
    digest1 = compute_checker_closure_digest()
    digest2 = compute_checker_closure_digest()
    assert digest1 == digest2
    assert digest1.startswith("sha256:")
    assert len(digest1) == 71  # "sha256:" (7) + 64 hex chars


def test_candidate_evaluation_gate_custody_match() -> None:
    digest = compute_checker_closure_digest()
    gate = CandidateEvaluationGateV1(frozen_checker_set_id=digest, verify_custody=True)
    res = gate.evaluate_candidate("cand_hash_test_1")
    assert isinstance(res, Ok)
    assert res.unwrap() == EvaluationDisposition.INCONCLUSIVE


def test_candidate_evaluation_gate_custody_mismatch_refused() -> None:
    fake_digest = "sha256:" + "0" * 64
    gate = CandidateEvaluationGateV1(frozen_checker_set_id=fake_digest, verify_custody=True)
    res = gate.evaluate_candidate("cand_hash_test_2")
    assert isinstance(res, Err)
    refusal = res.unwrap_err()
    assert refusal.code == "CHECKER_CUSTODY_MISMATCH"
    assert "CHECKER_CUSTODY_MISMATCH" in refusal.message


def test_candidate_evaluation_gate_rop_lifecycle() -> None:
    digest = "checker_set_rop_test"
    gate = CandidateEvaluationGateV1(frozen_checker_set_id=digest)

    # 1. Initial evaluate returns Ok(INCONCLUSIVE)
    res = gate.evaluate_candidate("cand_alpha")
    assert isinstance(res, Ok)
    assert res.unwrap() == EvaluationDisposition.INCONCLUSIVE

    # 2. Record ACCEPTED returns Ok(None) and evaluate returns Ok(ACCEPTED)
    rec_res = gate.record_verdict("cand_alpha", EvaluationDisposition.ACCEPTED)
    assert isinstance(rec_res, Ok)
    res2 = gate.evaluate_candidate("cand_alpha")
    assert isinstance(res2, Ok)
    assert res2.unwrap() == EvaluationDisposition.ACCEPTED

    # 3. Record REJECTED for cand_beta
    gate.record_verdict("cand_beta", EvaluationDisposition.REJECTED)
    res3 = gate.evaluate_candidate("cand_beta")
    assert isinstance(res3, Err)
    refusal = res3.unwrap_err()
    assert refusal.code == "STAGE_REENTRY_REFUSED"
    assert "cand_beta" in refusal.message


def test_candidate_evaluation_gate_monotone_refusal() -> None:
    gate = CandidateEvaluationGateV1(frozen_checker_set_id="checker_set_monotone")
    cand = "cand_rejected_forever"

    # Reject candidate
    gate.record_verdict(cand, EvaluationDisposition.REJECTED)

    # Attempt to overwrite REJECTED with ACCEPTED is refused
    overwrite_res = gate.record_verdict(cand, EvaluationDisposition.ACCEPTED)
    assert isinstance(overwrite_res, Err)
    assert overwrite_res.unwrap_err().code == "STAGE_REENTRY_REFUSED"

    # Candidate remains REJECTED
    eval_res = gate.evaluate_candidate(cand)
    assert isinstance(eval_res, Err)
    assert eval_res.unwrap_err().code == "STAGE_REENTRY_REFUSED"


def test_candidate_evaluation_gate_persistence(tmp_path: Path) -> None:
    persist_file = tmp_path / "gate_history.json"
    gate1 = CandidateEvaluationGateV1(
        frozen_checker_set_id="checker_set_persist",
        persistence_path=persist_file,
    )
    gate1.record_verdict("cand_1", EvaluationDisposition.ACCEPTED)
    gate1.record_verdict("cand_2", EvaluationDisposition.REJECTED)

    # Reload from persistence path
    gate2 = CandidateEvaluationGateV1(
        frozen_checker_set_id="checker_set_persist",
        persistence_path=persist_file,
    )
    assert gate2.evaluate_candidate("cand_1").unwrap() == EvaluationDisposition.ACCEPTED
    assert gate2.evaluate_candidate("cand_2").is_err


def test_missing_required_checker_file_refuses_closure_instead_of_partial_digest(tmp_path) -> None:
    import pytest

    from omega_engine_pfp.gate import (
        CandidateEvaluationGateV1,
        CheckerClosureIncompleteError,
        compute_checker_closure_digest,
    )

    (tmp_path / "present.py").write_text("x = 1\n", encoding="utf-8")
    with pytest.raises(CheckerClosureIncompleteError):
        compute_checker_closure_digest(["present.py", "absent.py"], repo_root=tmp_path)
    with pytest.raises(CheckerClosureIncompleteError):
        compute_checker_closure_digest([], repo_root=tmp_path)
    gate = CandidateEvaluationGateV1("sha256:" + "0" * 64, closure_paths=["absent_in_real_repo.py"])
    assert gate._custody_refusal is not None
    assert gate._custody_refusal.code == "CHECKER_CLOSURE_INCOMPLETE"
