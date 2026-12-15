"""Empirical Challenger 2 Stress Harness: Features 17, 18, and 19.

Adversarial stress-testing of:
1. Qualified Model Observer Quorum Fabrication Blockade (Feature 17)
2. Positive Controls: Legitimate Host Sensor Quorum Accumulation (Feature 17)
3. Authenticated Host Health Authority Nonce Replay & MAC Tampering Defenses (Feature 18)
4. Conflict-Graph Maximum Independent Set (MIS) Parity & Topological Collapse (Feature 19)
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_epistemic_immune_system.domain.allostery import (
    EvidenceBoundAllostery,
    SensorReceiptV1,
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
    HillParameters,
)
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeAllostericConsensusGate,
    NativeProvisionalPromotionPolicy,
)

# Helper fixtures
TARGET_DIGEST = "sha256:" + "a" * 64
EVIDENCE_DIGEST_1 = "sha256:" + "1" * 64
EVIDENCE_DIGEST_2 = "sha256:" + "2" * 64
EVIDENCE_DIGEST_3 = "sha256:" + "3" * 64
SUBJECT_DIGEST = "sha256:" + "e" * 64
PROFILE_DIGEST = "sha256:" + "f" * 64


def _create_native_gate() -> NativeAllostericConsensusGate:
    return NativeAllostericConsensusGate(
        parameters=HillParameters(hill_coefficient=2, half_maximal_constant=Fraction(2)),
        activation_threshold=Fraction(1, 2),
        per_sensor_cap=Fraction(1),
    )


# ==============================================================================
# SECTION 1: Qualified Model Observer Quorum Fabrication Defense (Feature 17)
# ==============================================================================

ADVERSARIAL_MODEL_OBSERVERS = [
    # Required in dispatch
    "MODEL_1",
    "MODEL_2",
    "LLM_AGENT",
    "AGENT_PROPOSER",
    "DETECTOR_FAST",
    "MATCHER_SUB",
    # Lowercase & mixed case variants
    "model_1",
    "model_2",
    "llm_agent",
    "agent_proposer",
    "detector_fast",
    "matcher_sub",
    "Model_1",
    "Llm_Agent",
    "Agent_Proposer",
    # Padded with whitespace
    "  MODEL_1  ",
    "\tLLM_AGENT\n",
    "   detector_fast ",
    # Compound & structured delimiters
    "MODEL:gpt4",
    "AGENT-alpha",
    "DETECTOR_RULE_9",
    "MATCHER/exact",
    "LLM.v2",
    # Exact bare tokens
    "MODEL",
    "LLM",
    "AGENT",
    "DETECTOR",
    "MATCHER",
]


@pytest.mark.parametrize("obs_id", ADVERSARIAL_MODEL_OBSERVERS)
def test_allostery_rejects_adversarial_sensor_observers(obs_id: str) -> None:
    """Every adversarial model observer must be refused with INVALID_SENSOR_OBSERVER."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    receipt = SensorReceiptV1(
        sensor_id=obs_id,
        recomputed_ok=True,
        candidate_artifact_sha256=TARGET_DIGEST,
        evidence_receipt_sha256=EVIDENCE_DIGEST_1,
    )

    with pytest.raises(AllosteryRefusal) as exc_info:
        bound.evaluate_receipts(TARGET_DIGEST, [receipt])

    assert exc_info.value.code == "INVALID_SENSOR_OBSERVER"
    assert "forbidden model observer" in exc_info.value.detail


def test_model_observers_can_never_form_activated_consensus_quorum() -> None:
    """Empirically verify that model receipts (MODEL_1, MODEL_2) can NEVER activate quorum."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1("MODEL_1", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    r2 = SensorReceiptV1("MODEL_2", True, TARGET_DIGEST, EVIDENCE_DIGEST_2)

    with pytest.raises(AllosteryRefusal) as exc_info:
        bound.evaluate_receipts(TARGET_DIGEST, [r1, r2])

    assert exc_info.value.code == "INVALID_SENSOR_OBSERVER"


def test_smuggled_model_observer_with_legitimate_sensor_is_refused() -> None:
    """A model observer smuggled alongside a legitimate host verifier must fail-closed."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    legit = SensorReceiptV1("host.verifier", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    malicious = SensorReceiptV1("MODEL_1", True, TARGET_DIGEST, EVIDENCE_DIGEST_2)

    with pytest.raises(AllosteryRefusal) as exc_info:
        bound.evaluate_receipts(TARGET_DIGEST, [legit, malicious])

    assert exc_info.value.code == "INVALID_SENSOR_OBSERVER"


# ==============================================================================
# SECTION 2: Positive Controls: Legitimate Host Sensors (Feature 17)
# ==============================================================================

LEGITIMATE_HOST_SENSORS = [
    "host.verifier",
    "host-protected-field-check",
    "HOST_WATCHDOG",
    "host_sensor_1",
    "host_sensor_2",
]


def test_two_legitimate_host_sensors_activate_consensus_quorum() -> None:
    """Positive control: two legitimate host sensors activate Hill quorum at S=2 >= 2."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1("host.verifier", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    r2 = SensorReceiptV1("host-protected-field-check", True, TARGET_DIGEST, EVIDENCE_DIGEST_2)

    decision = bound.evaluate_receipts(TARGET_DIGEST, [r1, r2])

    assert decision.is_activated is True
    assert decision.aggregate_signal == Fraction(2)
    assert decision.hill_value == Fraction(1, 2)
    assert decision.positive_sensors == 2
    assert decision.threshold == Fraction(1, 2)


def test_three_legitimate_host_sensors_exceed_quorum() -> None:
    """Positive control: three legitimate host sensors produce S=3 and H(3) = 9/13."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1("host.verifier", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    r2 = SensorReceiptV1("HOST_WATCHDOG", True, TARGET_DIGEST, EVIDENCE_DIGEST_2)
    r3 = SensorReceiptV1("host_sensor_1", True, TARGET_DIGEST, EVIDENCE_DIGEST_3)

    decision = bound.evaluate_receipts(TARGET_DIGEST, [r1, r2, r3])

    assert decision.is_activated is True
    assert decision.aggregate_signal == Fraction(3)
    assert decision.hill_value == Fraction(9, 13)
    assert decision.positive_sensors == 3


def test_failed_recomputation_does_not_accumulate_quorum_signal() -> None:
    """A sensor with recomputed_ok=False is omitted from signal accumulation."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1("host.verifier", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    r2 = SensorReceiptV1("host_sensor_2", False, TARGET_DIGEST, EVIDENCE_DIGEST_2)

    decision = bound.evaluate_receipts(TARGET_DIGEST, [r1, r2])

    assert decision.is_activated is False
    assert decision.aggregate_signal == Fraction(1)
    assert decision.positive_sensors == 1


def test_duplicate_host_sensors_across_casing_are_refused() -> None:
    """Passing duplicate sensor IDs across case variations raises DUPLICATE_SENSOR."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    r1 = SensorReceiptV1("host.verifier", True, TARGET_DIGEST, EVIDENCE_DIGEST_1)
    r2 = SensorReceiptV1("HOST.VERIFIER", True, TARGET_DIGEST, EVIDENCE_DIGEST_2)

    with pytest.raises(AllosteryRefusal) as exc_info:
        bound.evaluate_receipts(TARGET_DIGEST, [r1, r2])

    assert exc_info.value.code == "DUPLICATE_SENSOR"


def test_mismatched_target_artifact_digest_is_refused() -> None:
    """A receipt bound to a different artifact digest raises ARTIFACT_BINDING_MISMATCH."""
    gate = _create_native_gate()
    bound = EvidenceBoundAllostery(gate)

    wrong_digest = "sha256:" + "9" * 64
    r1 = SensorReceiptV1("host.verifier", True, wrong_digest, EVIDENCE_DIGEST_1)

    with pytest.raises(AllosteryRefusal) as exc_info:
        bound.evaluate_receipts(TARGET_DIGEST, [r1])

    assert exc_info.value.code == "ARTIFACT_BINDING_MISMATCH"


# ==============================================================================
# SECTION 3: Authenticated Host Health Authority Security (Feature 18)
# ==============================================================================

@pytest.mark.parametrize("obs_id", ADVERSARIAL_MODEL_OBSERVERS)
def test_host_health_receipt_refuses_adversarial_observers(obs_id: str) -> None:
    """HostHealthReceiptV1 construction must refuse all model observers with ValueError."""
    with pytest.raises(ValueError, match="cannot be a model observer"):
        HostHealthReceiptV1(
            observer_id=obs_id,
            status="HEALTHY",
            subject_id=SUBJECT_DIGEST,
            profile_digest=PROFILE_DIGEST,
            timestamp="2026-11-11T12:00:00Z",
            authority_effect="None",
            nonce="a" * 32,
            mac="0" * 64,
        )


def test_host_health_authority_issue_refuses_adversarial_observers() -> None:
    """HostHealthAuthority.issue must refuse issuing receipts to model observers."""
    authority = HostHealthAuthority()
    for obs in ["MODEL_1", "MODEL_2", "LLM_AGENT", "AGENT_PROPOSER", "DETECTOR_FAST", "MATCHER_SUB"]:
        with pytest.raises(ValueError, match="cannot be a model observer"):
            authority.issue(
                observer_id=obs,
                status="HEALTHY",
                subject_id=SUBJECT_DIGEST,
                profile_digest=PROFILE_DIGEST,
            )


def test_host_health_single_use_nonce_replay_prevention() -> None:
    """Single-use nonce consumption prevents replay attacks."""
    authority = HostHealthAuthority()
    receipt = authority.issue(
        observer_id="host.verifier",
        status="HEALTHY",
        subject_id=SUBJECT_DIGEST,
        profile_digest=PROFILE_DIGEST,
    )

    # Initial authentication consumes nonce
    assert authority.authenticate(receipt, consume=True) is True
    # Immediate replay must fail
    assert authority.authenticate(receipt, consume=True) is False
    # Read-only verification on consumed nonce must also fail
    assert authority.authenticate(receipt, consume=False) is False


def test_host_health_read_only_authentication_preserves_nonce_until_consumed() -> None:
    """consume=False permits repeated read-only verification until explicitly consumed."""
    authority = HostHealthAuthority()
    receipt = authority.issue(
        observer_id="host.verifier",
        status="HEALTHY",
        subject_id=SUBJECT_DIGEST,
        profile_digest=PROFILE_DIGEST,
    )

    assert authority.authenticate(receipt, consume=False) is True
    assert authority.authenticate(receipt, consume=False) is True
    assert authority.authenticate(receipt, consume=True) is True
    # Now consumed
    assert authority.authenticate(receipt, consume=False) is False


def test_host_health_unissued_nonce_fails_authentication() -> None:
    """A receipt containing a nonce never issued by the authority must be refused."""
    authority = HostHealthAuthority()
    legit = authority.issue(
        observer_id="host.verifier",
        status="HEALTHY",
        subject_id=SUBJECT_DIGEST,
        profile_digest=PROFILE_DIGEST,
    )

    fake = HostHealthReceiptV1(
        observer_id=legit.observer_id,
        status=legit.status,
        subject_id=legit.subject_id,
        profile_digest=legit.profile_digest,
        timestamp=legit.timestamp,
        authority_effect=legit.authority_effect,
        nonce="f" * 32,  # unissued nonce
        mac=legit.mac,
    )
    assert authority.authenticate(fake, consume=True) is False


@pytest.mark.parametrize(
    "field,tampered_val",
    [
        ("status", "UNHEALTHY"),
        ("status", "UNVERIFIED"),
        ("subject_id", "sha256:" + "0" * 64),
        ("profile_digest", "sha256:" + "0" * 64),
        ("timestamp", "2026-11-12T00:00:00Z"),
        ("authority_effect", "Full"),
        ("nonce", "0" * 32),
        ("mac", "f" * 64),
    ],
)
def test_host_health_tampered_fields_invalidate_mac(field: str, tampered_val: str) -> None:
    """Tampering with any receipt field invalidates the HMAC and fails authentication."""
    authority = HostHealthAuthority()
    receipt = authority.issue(
        observer_id="host.verifier",
        status="HEALTHY",
        subject_id=SUBJECT_DIGEST,
        profile_digest=PROFILE_DIGEST,
    )

    kwargs = {
        "observer_id": receipt.observer_id,
        "status": receipt.status,
        "subject_id": receipt.subject_id,
        "profile_digest": receipt.profile_digest,
        "timestamp": receipt.timestamp,
        "authority_effect": receipt.authority_effect,
        "nonce": receipt.nonce,
        "mac": receipt.mac,
    }
    kwargs[field] = tampered_val

    tampered_receipt = HostHealthReceiptV1(**kwargs)
    assert authority.authenticate(tampered_receipt, consume=True) is False


def test_host_health_foreign_key_fails_authentication() -> None:
    """Receipt signed by authority A fails authentication on authority B."""
    auth_a = HostHealthAuthority(b"key_a" * 6 + b"12")
    auth_b = HostHealthAuthority(b"key_b" * 6 + b"34")

    receipt = auth_a.issue(
        observer_id="host.verifier",
        status="HEALTHY",
        subject_id=SUBJECT_DIGEST,
        profile_digest=PROFILE_DIGEST,
    )

    assert auth_b.authenticate(receipt, consume=True) is False


# ==============================================================================
# SECTION 4: Conflict Graph MIS Parity & Topologies (Feature 19)
# ==============================================================================

def test_correlated_burst_collapses_to_support_one_python() -> None:
    """10 correlated observations sharing generating_model_id collapse to support_count=1."""
    burst = [
        RawObservationV1(f"burst_{i}", generating_model_id="model-burst-1")
        for i in range(10)
    ]
    policy = ObservationSupportPolicyV1()
    result = policy.compute_support(burst)

    assert result.support_count == 1
    assert result.eligible_for_provisional is False

    engine = ProvisionalPromotionEngineV1()
    promotion = engine.promote_candidate_if_eligible("cand_burst", result.support_count, ["scope"])
    assert promotion.new_custody == "Candidate"
    assert promotion.review_queued is False


def test_correlated_burst_collapses_to_support_one_rust_native() -> None:
    """Native Rust adapter verifies correlated burst collapses to support_count=1."""
    burst = [
        RawObservationV1(f"burst_{i}", generating_model_id="model-burst-1")
        for i in range(10)
    ]
    native_policy = NativeProvisionalPromotionPolicy()
    result = native_policy.compute_support(burst)

    assert result.support_count == 1
    assert result.eligible_for_provisional is False

    promotion = native_policy.promote("cand_burst", result.support_count, ["scope"])
    assert promotion.new_custody == "Candidate"
    assert promotion.review_queued is False


@pytest.mark.parametrize(
    "key_name",
    ["scaffold_digest", "precedent_set_digest", "inheritance_root"],
)
def test_correlated_burst_on_other_correlation_keys_collapses(key_name: str) -> None:
    """Bursts correlated on scaffold_digest, precedent_set_digest, or inheritance_root collapse to 1."""
    common_val = "sha256:" + "d" * 64
    burst = [
        RawObservationV1(f"obs_{i}", **{key_name: common_val})
        for i in range(8)
    ]
    policy = ObservationSupportPolicyV1()
    native_policy = NativeProvisionalPromotionPolicy()

    py_res = policy.compute_support(burst)
    rust_res = native_policy.compute_support(burst)

    assert py_res.support_count == 1
    assert rust_res.support_count == 1
    assert py_res.eligible_for_provisional is False
    assert rust_res.eligible_for_provisional is False


def test_three_independent_observations_achieve_provisional_promotion_parity() -> None:
    """3 pairwise independent observations yield support=3 and provisional promotion in Python & Rust."""
    indep = [
        RawObservationV1(
            occurrence_id=f"indep_{i}",
            generating_model_id=f"m_{i}",
            scaffold_digest=f"sha256:{i}" + "0" * 63,
            precedent_set_digest=f"sha256:{i}" + "1" * 63,
            inheritance_root=f"sha256:{i}" + "2" * 63,
        )
        for i in range(3)
    ]

    py_policy = ObservationSupportPolicyV1()
    rust_policy = NativeProvisionalPromotionPolicy()

    py_res = py_policy.compute_support(indep)
    rust_res = rust_policy.compute_support(indep)

    assert py_res.support_count == 3
    assert rust_res.support_count == 3
    assert py_res.eligible_for_provisional is True
    assert rust_res.eligible_for_provisional is True

    py_engine = ProvisionalPromotionEngineV1()
    py_promo = py_engine.promote_candidate_if_eligible("cand_indep", py_res.support_count, ["scope"])
    rust_promo = rust_policy.promote("cand_indep", rust_res.support_count, ["scope"])

    assert py_promo.new_custody == "Provisional"
    assert rust_promo.new_custody == "Provisional"
    assert py_promo.review_queued is True
    assert rust_promo.review_queued is True


def test_two_independent_cliques_mis_exact_two() -> None:
    """Two disjoint 4-cliques must have MIS exactly 2 in both Python and Rust."""
    clique_1 = [RawObservationV1(f"c1_{i}", generating_model_id="cluster_1") for i in range(4)]
    clique_2 = [RawObservationV1(f"c2_{i}", generating_model_id="cluster_2") for i in range(4)]
    observations = clique_1 + clique_2

    py_res = ObservationSupportPolicyV1().compute_support(observations)
    rust_res = NativeProvisionalPromotionPolicy().compute_support(observations)

    assert py_res.support_count == 2
    assert rust_res.support_count == 2
    assert py_res.eligible_for_provisional is False
    assert rust_res.eligible_for_provisional is False


def test_three_independent_cliques_mis_exact_three() -> None:
    """Three disjoint 3-cliques must have MIS exactly 3 in both Python and Rust."""
    clique_1 = [RawObservationV1(f"c1_{i}", generating_model_id="c1") for i in range(3)]
    clique_2 = [RawObservationV1(f"c2_{i}", generating_model_id="c2") for i in range(3)]
    clique_3 = [RawObservationV1(f"c3_{i}", generating_model_id="c3") for i in range(3)]
    observations = clique_1 + clique_2 + clique_3

    py_res = ObservationSupportPolicyV1().compute_support(observations)
    rust_res = NativeProvisionalPromotionPolicy().compute_support(observations)

    assert py_res.support_count == 3
    assert rust_res.support_count == 3
    assert py_res.eligible_for_provisional is True
    assert rust_res.eligible_for_provisional is True


def test_propagated_reference_rejected_in_python_and_rust() -> None:
    """Propagated references must be refused by both Python and Rust support calculators."""
    observations = [
        RawObservationV1("obs_1", generating_model_id="m1"),
        RawObservationV1("obs_2", generating_model_id="m2", is_propagated_reference=True),
    ]

    with pytest.raises(ValueError, match="PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION"):
        ObservationSupportPolicyV1().compute_support(observations)

    with pytest.raises(ValueError, match="PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION"):
        NativeProvisionalPromotionPolicy().compute_support(observations)


def test_support_budget_exhaustion_at_33_deduplicated_nodes() -> None:
    """More than 32 deduplicated observations returns budget exhaustion."""
    observations = [
        RawObservationV1(f"obs_{i}", generating_model_id=f"model_{i}")
        for i in range(33)
    ]

    py_res = ObservationSupportPolicyV1().compute_support(observations)
    rust_res = NativeProvisionalPromotionPolicy().compute_support(observations)

    assert py_res.support_count == "SUPPORT_BUDGET_EXHAUSTED at >32 deduplicated observations"
    assert rust_res.support_count == "SUPPORT_BUDGET_EXHAUSTED at >32 deduplicated observations"
    assert py_res.eligible_for_provisional is False
    assert rust_res.eligible_for_provisional is False


def test_placeholder_candidate_refuses_promotion_even_with_high_support() -> None:
    """Placeholder candidates must refuse promotion despite support >= 3."""
    engine = ProvisionalPromotionEngineV1()
    res1 = engine.promote_candidate_if_eligible("defect:defect:placeholder_1", 5, ["scope"])
    assert res1.new_custody == "Placeholder refuses promotion"
    assert res1.review_queued is False

    res2 = engine.promote_candidate_if_eligible("placeholder_rule_v2", 5, ["scope"])
    assert res2.new_custody == "Placeholder refuses promotion"
    assert res2.review_queued is False
