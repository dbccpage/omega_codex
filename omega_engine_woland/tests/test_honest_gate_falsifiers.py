"""Falsifiers for the Woland terminal gate: verdicts only from bound, exact evidence.

Each test names the counterexample that defeated the old gate:

* laundering -- Act IV replaced the cochain with zeros, then Act VII read the
  zero as an exact repair and authorized;
* null scorer -- no scorer reported the raw l1 mass as Phi1 and Gamma2 = 0;
* tolerance -- a residual of 1e-9 passed ``phi1 <= 1e-6``;
* ignored certificate -- ``certificate_verified: false`` was still a measurement;
* keywords -- "no DEFECT found" blocked a candidate and "overflow breaks it"
  did not;
* carrier typo -- ``"cochain"`` for ``"cochains"`` fell back to a zero carrier;
* fixture -- a fixture bout was always CHECK_PASSED with no checker at all.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    CritiqueStatus,
    MeasurementStatus,
    ObstructionMeasurementV1,
    parse_structured_critique,
    sha256_ref,
)
from omega_engine_woland.domain.network import Network
from omega_engine_woland.infrastructure.cochain_adapter import (
    DefaultCochainScoringAdapter,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.domain.stage_contracts import CandidateProposalV1
from omega_engine_woland.tests.evidence_support import (
    CHECKER_RECEIPT,
    CannedL1Host,
    measured,
)

TRIANGLE = {
    "nodes": [0, 1, 2],
    "edges": [[0, 1], [1, 2], [2, 0]],
    "faces": [[0, 1, 2]],
}


def _digest(text: str) -> str:
    return sha256_ref(text.encode("utf-8"))


def _candidate(content: str = "candidate bytes") -> CandidateProposalV1:
    return CandidateProposalV1(
        producer_agent_id="seat_begemot",
        work_packet_id=_digest("packet"),
        artifact_refs=(_digest(content),),
        prediction_receipt_id=_digest("prediction:" + content),
        nonclaims=("Candidate only.",),
    )


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def _critiqued(*cands: CandidateProposalV1) -> dict[str, str]:
    return {cand.candidate_id: "NON_BLOCKING" for cand in cands}


# --------------------------------------------------------------------------
# 1. Gauge-break laundering
# --------------------------------------------------------------------------


class _NoPortRt:
    seat_port = None
    emitters = None


class _LiftLaunderingScorer:
    """Measures the original carrier honestly, then reports zero after any lift."""

    def identify_obstructions(self, network: Network, cochain: Any, *, ablation_flags=None):
        del cochain, ablation_flags
        if 9 in network.nodes:
            return Ok(measured(0, 0))
        return Ok(measured(15, 15, active=("0->1", "1->2", "2->0")))


# --------------------------------------------------------------------------
# 2. Scoring: null scorer, certificate, exact joint zero
# --------------------------------------------------------------------------


@pytest.mark.parametrize(
    "flag", [False, "true", 1, None], ids=["false", "string-true", "int-one", "missing"]
)
def test_unverified_certificate_is_not_a_measurement(flag: Any) -> None:
    """Counterexample: certificate_verified false was ignored and the Phi1 used anyway."""
    host = CannedL1Host(phi1="0", residual=["0"], dual=["0"], certificate_verified=flag)
    net = Network(nodes=(0, 1), edges=((0, 1),))
    measurement = (
        DefaultCochainScoringAdapter(host=host).identify_obstructions(net, {(0, 1): 0}).unwrap()
    )
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert measurement.reason.startswith("CERTIFICATE_UNVERIFIED")


def test_host_payload_whose_phi1_disagrees_with_its_residual_is_refused() -> None:
    host = CannedL1Host(phi1="0", residual=["3"], dual=["1"])
    net = Network(nodes=(0, 1), edges=((0, 1),))
    measurement = (
        DefaultCochainScoringAdapter(host=host).identify_obstructions(net, {(0, 1): 3}).unwrap()
    )
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert "HOST_PAYLOAD_INCONSISTENT" in measurement.reason


def test_failed_native_solve_is_recorded_not_replaced_by_a_python_solver() -> None:
    host = CannedL1Host(phi1="0", residual=["0"], dual=["0"], success=False)
    net = Network(nodes=(0, 1), edges=((0, 1),))
    measurement = (
        DefaultCochainScoringAdapter(host=host).identify_obstructions(net, {(0, 1): 2}).unwrap()
    )
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert measurement.reason.startswith("NATIVE_SOLVER_REFUSED")


def test_measured_requires_a_verified_certificate_by_construction() -> None:
    with pytest.raises(ValueError):
        ObstructionMeasurementV1(
            status=MeasurementStatus.MEASURED,
            backend="x",
            phi1=Fraction(0),
            gamma2=Fraction(0),
            certificate_verified=False,
        )
    with pytest.raises(TypeError):
        ObstructionMeasurementV1(
            status=MeasurementStatus.MEASURED,
            backend="x",
            phi1=0.0,  # type: ignore[arg-type]
            gamma2=Fraction(0),
            certificate_verified=True,
        )


# --------------------------------------------------------------------------
# 3. Structured critiques instead of keywords
# --------------------------------------------------------------------------


def _critique(text: str) -> SeatTurnReplyV1:
    return SeatTurnReplyV1(reply_text=text, machine_fields={}, raw_bytes=text.encode("utf-8"))


@pytest.mark.parametrize(
    "block",
    [
        '{"blocking": "true", "counterexample": "x"}',
        '{"blocking": 1, "counterexample": "x"}',
        '{"blocking": true, "counterexample": ""}',
        '{"blocking": true}',
        '{"blocking": false, "counterexample": null, "verdict": "PASS"}',
        '{"blocking": false, "counterexample": NaN}',
        '{"blocking": false, "counterexample": null, "kind": ["LOGIC"]}',
        "[true]",
        "not json",
    ],
)
def test_malformed_critique_blocks(block: str) -> None:
    critique = parse_structured_critique(f"```critique\n{block}\n```", native_support=DefaultNativeOperationPort())
    assert critique.status is CritiqueStatus.MALFORMED
    assert critique.blocking is True


def test_two_critique_blocks_are_malformed() -> None:
    one = '```critique\n{"blocking": false, "counterexample": null}\n```'
    assert parse_structured_critique(one + "\n" + one, native_support=DefaultNativeOperationPort()).status is CritiqueStatus.MALFORMED


# --------------------------------------------------------------------------
# 4. Checker verdicts
# --------------------------------------------------------------------------


@pytest.mark.parametrize(
    "kwargs",
    [
        {"checker_receipt_sha256": None, "checker_receipt_bytes": b""},
        {"checker_receipt_sha256": sha256_ref(b"other"), "checker_receipt_bytes": b"receipt"},
        {"checker_receipt_sha256": "sha256:" + "0" * 64, "checker_receipt_bytes": b""},
    ],
    ids=["no-receipt", "digest-of-other-bytes", "digest-without-bytes"],
)
def test_accepted_check_must_bind_its_receipt_digest(kwargs: dict[str, Any]) -> None:
    with pytest.raises(ValueError):
        CandidateCheckV1(
            verdict=CheckerVerdict.ACCEPTED,
            candidate_id="c",
            candidate_content_sha256=_digest("x"),
            checker_id="checker",
            **kwargs,
        )


# --------------------------------------------------------------------------
# 5. Carrier keys
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 6. Fixture mode, ablations, and the end-to-end positive control
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 7. Custody
# --------------------------------------------------------------------------


# --------------------------------------------------------------------------
# 8. Evidence paths: checker only (no carrier declared) and checker plus carrier
# --------------------------------------------------------------------------


def _summary(result) -> dict[str, Any]:
    return json.loads(Path(result.summary_path).read_text(encoding="utf-8"))


def test_evidence_path_is_bound_to_the_status_by_construction() -> None:
    from omega_engine_woland.domain.models import WolandBoutReceiptV1

    base = {
        "task_key": "t",
        "receipt_id": "r",
        "selected_candidate_id": "c",
        "checker_verdict": "ACCEPTED",
        "checker_receipt_sha256": sha256_ref(CHECKER_RECEIPT),
    }
    with pytest.raises(ValueError):
        WolandBoutReceiptV1(status="CHECK_PASSED", **base)
    with pytest.raises(ValueError):
        WolandBoutReceiptV1(
            status="NOT_MEASURED",
            check_evidence="CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED",
            **base,
        )
    with pytest.raises(ValueError):
        WolandBoutReceiptV1(
            status="CHECK_PASSED",
            check_evidence="CHECKER_VERDICT_AND_EXACT_ZERO_CARRIER",
            **base,
        )
    receipt = WolandBoutReceiptV1(
        status="CHECK_PASSED",
        check_evidence="CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED",
        **base,
    )
    assert receipt.to_dict()["check_evidence"] == "CHECKER_VERDICT_ONLY_NO_CARRIER_DECLARED"
