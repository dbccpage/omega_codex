"""Negative admission checks for Woland bout request, receipt, and outcome models.

Mutation Accounting: killed=11, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0

Custody for omega_engine_woland/domain/models.py, restored to sha256
d2ad968bf3554e7ff82cf477283ca034fefb67dd407ee42418c31ac2df199381:

M1 `if not value or value.strip() != value:` -> `if not value:`
    killed test_request_refuses_unnormalized_objective
M2 `not 1 <= request.max_rounds <= 10` -> `not 1 <= request.max_rounds <= 100`
    killed test_request_refuses_round_count_outside_one_through_ten
M3 `if type(request.fixture_mode) is not bool:` -> `if False:`
    killed test_request_refuses_nonexact_bool_and_nonpositive_budget
M4 `or request.compute_budget <= 0:` -> `or request.compute_budget < 0:`
    killed test_request_refuses_nonexact_bool_and_nonpositive_budget
M5 `if request.authority_effect != "None":` -> `if False:`
    killed test_request_refuses_authority_other_than_none
M6 `and left.compute_budget == right.compute_budget` -> `and True`
    killed test_request_equality_includes_compute_budget
M7 `if receipt.status == "CHECK_PASSED" and not accepted:` -> `if False:`
    killed test_receipt_refuses_authorized_without_accepted_checker
M8 `joint_zero = receipt.phi1 == "0" and receipt.gamma2 == "0"` -> `joint_zero = True`
    killed test_receipt_refuses_authorized_measured_carrier_that_is_not_joint_zero
M9 `if measured != present:` -> `if False:`
    killed test_receipt_refuses_measured_status_without_values
M10 `and left.receipt_id == right.receipt_id` -> `and True`
    killed test_receipt_equality_includes_receipt_id
M11 `if outcome.is_check_passed != (outcome.status == "CHECK_PASSED"):` -> `if False:`
    killed test_outcome_refuses_authorized_flag_on_a_refused_status

AuthorityEffect: None.
"""

import pytest

from omega_engine_woland.domain.models import (
    WolandBoutOutcomeV1,
    WolandBoutReceiptV1,
    WolandBoutRequestV1,
)

DIGEST = "sha256:" + "ab" * 32


def _request(**overrides: object) -> WolandBoutRequestV1:
    fields: dict[str, object] = {"objective": "Verify exact admission", "task_key": "task_exact_1"}
    fields.update(overrides)
    return WolandBoutRequestV1(**fields)  # type: ignore[arg-type]


def _receipt(**overrides: object) -> WolandBoutReceiptV1:
    fields: dict[str, object] = {
        "task_key": "task_exact_1",
        "receipt_id": "receipt-1",
        "status": "REFUSED",
        "selected_candidate_id": "cand-1",
    }
    fields.update(overrides)
    return WolandBoutReceiptV1(**fields)  # type: ignore[arg-type]


def _outcome(**overrides: object) -> WolandBoutOutcomeV1:
    fields: dict[str, object] = {
        "receipt_id": None,
        "selected_candidate_id": "cand-1",
        "disposition": "refused",
        "consecration_state": "open",
        "terminal_verdict": "refused",
    }
    fields.update(overrides)
    return WolandBoutOutcomeV1(**fields)  # type: ignore[arg-type]


def test_request_admits_normalized_text_and_bounds() -> None:
    admitted = _request()
    assert admitted.authority_effect == "None"
    assert admitted.max_rounds == 4
    assert admitted == _request()


def test_request_refuses_unnormalized_objective() -> None:
    with pytest.raises(ValueError, match="normalized nonempty string"):
        _request(objective=" padded")


def test_request_refuses_round_count_outside_one_through_ten() -> None:
    with pytest.raises(ValueError, match="max_rounds"):
        _request(max_rounds=11)
    with pytest.raises(ValueError, match="max_rounds"):
        _request(max_rounds=0)


def test_request_refuses_nonexact_bool_and_nonpositive_budget() -> None:
    with pytest.raises(TypeError, match="fixture_mode"):
        _request(fixture_mode=1)
    with pytest.raises(ValueError, match="compute_budget"):
        _request(compute_budget=0)


def test_request_refuses_authority_other_than_none() -> None:
    with pytest.raises(ValueError, match="AuthorityEffect None"):
        _request(authority_effect="ClaimedAuthority")


def test_request_equality_includes_compute_budget() -> None:
    assert _request(compute_budget=3) != _request(compute_budget=4)


def test_receipt_refuses_authorized_without_accepted_checker() -> None:
    with pytest.raises(ValueError, match="ACCEPTED checker verdict"):
        _receipt(status="CHECK_PASSED")


def test_receipt_refuses_authorized_measured_carrier_that_is_not_joint_zero() -> None:
    with pytest.raises(ValueError, match="exact joint zero"):
        _receipt(
            status="CHECK_PASSED",
            checker_verdict="ACCEPTED",
            checker_receipt_sha256=DIGEST,
            check_evidence="CHECKER_VERDICT_AND_EXACT_ZERO_CARRIER",
            measurement_status="MEASURED",
            phi1="1",
            gamma2="0",
            lggr_joint_kernel_status="OPEN_RESIDUAL",
            carrier_degree=1,
        )


def test_receipt_refuses_measured_status_without_values() -> None:
    with pytest.raises(ValueError, match="exactly when MEASURED"):
        _receipt(measurement_status="MEASURED")


def test_receipt_equality_includes_receipt_id() -> None:
    assert _receipt() != _receipt(receipt_id="receipt-2")


def test_outcome_refuses_authorized_flag_on_a_refused_status() -> None:
    with pytest.raises(ValueError, match="is_check_passed must equal"):
        _outcome(is_check_passed=True)


def test_outcome_admits_refused_result() -> None:
    outcome = _outcome()
    assert outcome.is_check_passed is False
    assert outcome.status == "REFUSED"
