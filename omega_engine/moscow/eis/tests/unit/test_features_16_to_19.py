"""Tests for Features 16, 17, 18, 19: Two-Signal Regulation, Evidence-Bound Allostery,

Host Health Authority, and Conflict-Graph MIS Support Parity.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_epistemic_immune_system.domain.allostery import (
    EvidenceBoundAllostery,
    SensorReceiptV1,
)
from omega_engine_epistemic_immune_system.domain.danger_gate import (
    TwoSignalRegulatorV1,
)
from omega_engine_epistemic_immune_system.domain.danger_signals import (
    SignalIndependenceRefusal,
)
from omega_engine_epistemic_immune_system.domain.host_health import (
    HostHealthAuthority,
    HostHealthReceiptV1,
)
from omega_engine_epistemic_immune_system.domain.provisional_promotion import (
    ObservationSupportPolicyV1,
    ProvisionalPromotionEngineV1,
    RawObservationV1,
)
from omega_engine_epistemic_immune_system.domain.value_objects import (
    AllosteryRefusal,
    DangerDecision,
    DangerSeverity,
    HillParameters,
    Signal1Match,
    Signal2Danger,
)
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeAllostericConsensusGate,
)

# --- Feature 16: Actionable Signal 1 Two-Signal Regulation ---

def test_feature_16_zero_signals_tolerated() -> None:
    regulator = TwoSignalRegulatorV1()
    content = "def add(a, b):\n    return a + b\n"
    outcome = regulator.evaluate(content, (), None, detector_id="det_1")
    assert outcome.decision == DangerDecision.TOLERATED
    assert outcome.action == "PASS"
    assert outcome.normalized_content == content


def test_feature_16_signal1_alone_routes_to_deterministic_normalize() -> None:
    regulator = TwoSignalRegulatorV1()
    content = "```python\r\ndef compute():\r\n    return 42\r\n```"
    match = Signal1Match(epitope_name="markdown_fence", pattern_matched="```python", confidence=Fraction(1))
    outcome = regulator.evaluate(content, (match,), None, detector_id="det_1")
    assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
    assert outcome.action == "DIAGNOSTIC_OR_NORMALIZE"
    assert outcome.normalized_content is not None
    assert "def compute():" in outcome.normalized_content
    assert "\r" not in outcome.normalized_content


def test_feature_16_signal1_and_signal2_quarantined() -> None:
    regulator = TwoSignalRegulatorV1()
    content = "def dangerous(): pass"
    match = Signal1Match(epitope_name="pattern_a", pattern_matched="dangerous", confidence=Fraction(1))
    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="host.pytest_runner",
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "1" * 64,
        defect_count=1,
    )
    outcome = regulator.evaluate(content, (match,), danger, detector_id="det_1")
    assert outcome.decision == DangerDecision.QUARANTINED
    assert outcome.action == "HOLD_OR_REPAIR"


def test_feature_16_monotone_host_refusal_without_signal1() -> None:
    regulator = TwoSignalRegulatorV1()
    content = "clean code"
    danger = Signal2Danger(
        danger_type="MALFORMED_PAYLOAD",
        observer_id="host.kernel_checker",
        severity=DangerSeverity.LOW,
        evidence_digest="sha256:" + "2" * 64,
        defect_count=1,
    )
    outcome = regulator.evaluate(content, (), danger, detector_id="det_1")
    assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
    assert outcome.action == "HOLD_OR_REPAIR"


def test_feature_16_forbidden_model_danger_raises_two_signal_collapse() -> None:
    regulator = TwoSignalRegulatorV1()
    content = "sample code"
    match = Signal1Match(epitope_name="pattern_a", pattern_matched="sample", confidence=Fraction(1))
    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="MODEL",
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "3" * 64,
        defect_count=1,
    )
    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


# --- Feature 17: Evidence-Bound Allosteric Consensus & SensorReceiptV1 ---

def test_feature_17_evidence_bound_allostery_quorum() -> None:
    target_sha256 = "sha256:" + "a" * 64
    gate = NativeAllostericConsensusGate(
        parameters=HillParameters(hill_coefficient=2, half_maximal_constant=Fraction(2)),
        activation_threshold=Fraction(1, 2),
        per_sensor_cap=Fraction(1),
    )
    bound_allostery = EvidenceBoundAllostery(gate)

    # 1 sensor -> aggregate signal 1, H(1) = 1/5 < 1/2 -> not activated
    r1 = SensorReceiptV1(
        sensor_id="sensor_1",
        recomputed_ok=True,
        candidate_artifact_sha256=target_sha256,
        evidence_receipt_sha256="sha256:" + "1" * 64,
    )
    d1 = bound_allostery.evaluate_receipts(target_sha256, [r1])
    assert not d1.is_activated
    assert d1.aggregate_signal == Fraction(1)

    # 2 sensors -> aggregate signal 2, H(2) = 4/8 = 1/2 >= 1/2 -> activated!
    r2 = SensorReceiptV1(
        sensor_id="sensor_2",
        recomputed_ok=True,
        candidate_artifact_sha256=target_sha256,
        evidence_receipt_sha256="sha256:" + "2" * 64,
    )
    d2 = bound_allostery.evaluate_receipts(target_sha256, [r1, r2])
    assert d2.is_activated
    assert d2.aggregate_signal == Fraction(2)


def test_feature_17_forbidden_sensor_observer_refused() -> None:
    target_sha256 = "sha256:" + "a" * 64
    gate = NativeAllostericConsensusGate()
    bound_allostery = EvidenceBoundAllostery(gate)

    for qualified in ["LLM", "MODEL_1", "MODEL_2", "LLM_PRIMARY", "AGENT_BETA", "DETECTOR_V2", "MATCHER_A"]:
        r_model = SensorReceiptV1(
            sensor_id=qualified,
            recomputed_ok=True,
            candidate_artifact_sha256=target_sha256,
            evidence_receipt_sha256="sha256:" + "1" * 64,
        )
        with pytest.raises(AllosteryRefusal) as exc:
            bound_allostery.evaluate_receipts(target_sha256, [r_model])
        assert exc.value.code == "INVALID_SENSOR_OBSERVER"


def test_feature_17_artifact_mismatch_refused() -> None:
    target_sha256 = "sha256:" + "a" * 64
    gate = NativeAllostericConsensusGate()
    bound_allostery = EvidenceBoundAllostery(gate)

    r_wrong = SensorReceiptV1(
        sensor_id="sensor_1",
        recomputed_ok=True,
        candidate_artifact_sha256="sha256:" + "b" * 64,
        evidence_receipt_sha256="sha256:" + "1" * 64,
    )
    with pytest.raises(AllosteryRefusal) as exc:
        bound_allostery.evaluate_receipts(target_sha256, [r_wrong])
    assert exc.value.code == "ARTIFACT_BINDING_MISMATCH"


def test_feature_17_duplicate_sensor_refused() -> None:
    target_sha256 = "sha256:" + "a" * 64
    gate = NativeAllostericConsensusGate()
    bound_allostery = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1(
        sensor_id="sensor_1",
        recomputed_ok=True,
        candidate_artifact_sha256=target_sha256,
        evidence_receipt_sha256="sha256:" + "1" * 64,
    )
    r2 = SensorReceiptV1(
        sensor_id="sensor_1",
        recomputed_ok=True,
        candidate_artifact_sha256=target_sha256,
        evidence_receipt_sha256="sha256:" + "2" * 64,
    )
    with pytest.raises(AllosteryRefusal) as exc:
        bound_allostery.evaluate_receipts(target_sha256, [r1, r2])
    assert exc.value.code == "DUPLICATE_SENSOR"


# --- Feature 18: Authenticated Host Health Authority ---

def test_feature_18_host_health_authority_issue_and_authenticate() -> None:
    authority = HostHealthAuthority()
    subject_id = "sha256:" + "1" * 64
    profile_digest = "sha256:" + "2" * 64

    receipt = authority.issue(
        observer_id="host.hardware_sensor",
        status="HEALTHY",
        subject_id=subject_id,
        profile_digest=profile_digest,
    )

    # First authentication succeeds
    assert authority.authenticate(receipt, consume=True) is True
    # Replay authentication fails (nonce already consumed)
    assert authority.authenticate(receipt, consume=True) is False


def test_feature_18_host_health_tampered_fails_authentication() -> None:
    authority = HostHealthAuthority()
    subject_id = "sha256:" + "1" * 64
    profile_digest = "sha256:" + "2" * 64

    receipt = authority.issue(
        observer_id="host.hardware_sensor",
        status="HEALTHY",
        subject_id=subject_id,
        profile_digest=profile_digest,
    )

    tampered = HostHealthReceiptV1(
        observer_id=receipt.observer_id,
        status="UNHEALTHY",
        subject_id=receipt.subject_id,
        profile_digest=receipt.profile_digest,
        timestamp=receipt.timestamp,
        authority_effect=receipt.authority_effect,
        nonce=receipt.nonce,
        mac=receipt.mac,
    )
    assert authority.authenticate(tampered) is False


def test_feature_18_model_observer_rejected_on_receipt_creation() -> None:
    for qualified in ["MODEL", "MODEL_1", "MODEL_2", "LLM_CHECKER", "AGENT_MONITOR"]:
        with pytest.raises(ValueError, match="cannot be a model observer"):
            HostHealthReceiptV1(
                observer_id=qualified,
                status="HEALTHY",
                subject_id="sha256:" + "1" * 64,
                profile_digest="sha256:" + "2" * 64,
                timestamp="2026-11-11T00:00:00Z",
                authority_effect="None",
                nonce="0" * 32,
                mac="0" * 64,
            )


# --- Feature 19: Conflict-Graph MIS Support Parity ---

def test_feature_19_correlated_burst_collapses_to_support_one() -> None:
    # 5 observations from the same generating_model_id conflict and collapse to support 1
    observations = [
        RawObservationV1(occurrence_id=f"obs_{i}", generating_model_id="gpt-4-same-scaffold")
        for i in range(5)
    ]
    policy = ObservationSupportPolicyV1()
    support = policy.compute_support(observations)
    assert support.support_count == 1
    assert not support.eligible_for_provisional

    engine = ProvisionalPromotionEngineV1()
    res = engine.promote_candidate_if_eligible("cand_1", support.support_count, ["test_scope"])
    assert res.new_custody == "Candidate"
    assert not res.review_queued


def test_feature_19_independent_observations_promote_to_provisional() -> None:
    # 3 pairwise independent observations (no shared keys) have MIS size 3
    observations = [
        RawObservationV1(occurrence_id="obs_1", generating_model_id="model_a"),
        RawObservationV1(occurrence_id="obs_2", scaffold_digest="scaffold_b"),
        RawObservationV1(occurrence_id="obs_3", precedent_set_digest="precedent_c"),
    ]
    policy = ObservationSupportPolicyV1()
    support = policy.compute_support(observations)
    assert support.support_count == 3
    assert support.eligible_for_provisional

    engine = ProvisionalPromotionEngineV1()
    res = engine.promote_candidate_if_eligible("cand_2", support.support_count, ["test_scope"])
    assert res.new_custody == "Provisional"
    assert res.review_queued
