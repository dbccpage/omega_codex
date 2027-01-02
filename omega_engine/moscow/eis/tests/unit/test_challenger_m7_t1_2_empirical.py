"""Empirical Challenger 2 Adversarial Stress Suite for Milestone 7 Sub-milestone M7.1.

AuthorityEffect: None.

Adversarially tests and stress-tests:
1. HostHealthAuthority (HMAC verification, single-use replay nonces, tampered signatures, subject digest mismatches, observer restrictions).
2. TwoSignalRegulatorV1 (Signal 1 actionable normalization without idling, Signal 2 authenticated host origin, two-signal collapse).
3. ObservationSupportPolicyV1 (Conflict-graph Maximum Independent Set, occurrence_id deduplication, correlation collapse, propagated reference rejection).
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from omega_engine_epistemic_immune_system.domain.danger_gate import (
    TwoSignalRegulatorV1,
)
from omega_engine_epistemic_immune_system.domain.danger_signals import (
    SignalIndependenceRefusal,
)
from omega_engine_epistemic_immune_system.domain.guard_activation import (
    ActivationRefusal,
    DangerSignalReceiptV1,
    DetectorHitRefV1,
    evaluate_activation,
)
from omega_engine_epistemic_immune_system.domain.host_health import (
    HostHealthAuthority,
    HostHealthReceiptV1,
)
from omega_engine_epistemic_immune_system.domain.provisional_promotion import (
    ObservationSupportPolicyV1,
    RawObservationV1,
)
from omega_engine_epistemic_immune_system.domain.value_objects import (
    DangerDecision,
    DangerSeverity,
    Signal1Match,
    Signal2Danger,
)

# ==============================================================================
# SECTION 1: HostHealthAuthority Adversarial & Stress Testing
# ==============================================================================

class TestHostHealthAuthorityAdversarial:
    """Adversarial challenge for HostHealthAuthority."""

    def test_single_use_nonce_replay_rejected(self) -> None:
        """Verify that a single-use nonce cannot be authenticated more than once."""
        authority = HostHealthAuthority()
        subj = "sha256:" + "a" * 64
        prof = "sha256:" + "b" * 64
        receipt = authority.issue("host.kernel_sensor", "HEALTHY", subj, prof)

        # 1. First authentication succeeds
        assert authority.authenticate(receipt, consume=True) is True

        # 2. Replay authentication fails immediately
        assert authority.authenticate(receipt, consume=True) is False

        # 3. 50 repeated replay attempts all fail consistently
        for _ in range(50):
            assert authority.authenticate(receipt, consume=True) is False

    def test_unissued_nonce_rejected(self) -> None:
        """Verify that fabricated receipts with unissued nonces fail authentication."""
        authority = HostHealthAuthority()
        subj = "sha256:" + "1" * 64
        prof = "sha256:" + "2" * 64

        fake_receipt = HostHealthReceiptV1(
            observer_id="host.hardware",
            status="HEALTHY",
            subject_id=subj,
            profile_digest=prof,
            timestamp="2026-11-11T21:00:00Z",
            authority_effect="None",
            nonce="f" * 32,
            mac="0" * 64,
        )
        assert authority.authenticate(fake_receipt) is False

    def test_cross_authority_replay_rejected(self) -> None:
        """Verify that a receipt issued by Authority A is rejected by Authority B."""
        auth_a = HostHealthAuthority()
        auth_b = HostHealthAuthority()

        receipt_a = auth_a.issue(
            "host.sensor_a",
            "HEALTHY",
            "sha256:" + "1" * 64,
            "sha256:" + "2" * 64,
        )
        # Auth B must reject receipt issued by Auth A (different key and unissued nonce)
        assert auth_b.authenticate(receipt_a) is False

    def test_tampered_mac_rejected(self) -> None:
        """Verify that single-bit and character mutations in HMAC reject the receipt."""
        authority = HostHealthAuthority()
        receipt = authority.issue(
            "host.sensor_main",
            "HEALTHY",
            "sha256:" + "3" * 64,
            "sha256:" + "4" * 64,
        )

        orig_mac = receipt.mac
        # Test 16 arbitrary character alterations in the 64-char hex string
        for idx in range(0, 64, 4):
            corrupt_char = "0" if orig_mac[idx] != "0" else "1"
            corrupted_mac = orig_mac[:idx] + corrupt_char + orig_mac[idx + 1:]
            tampered_receipt = HostHealthReceiptV1(
                observer_id=receipt.observer_id,
                status=receipt.status,
                subject_id=receipt.subject_id,
                profile_digest=receipt.profile_digest,
                timestamp=receipt.timestamp,
                authority_effect=receipt.authority_effect,
                nonce=receipt.nonce,
                mac=corrupted_mac,
            )
            assert authority.authenticate(tampered_receipt) is False, f"Failed at idx {idx}"

    def test_tampered_payload_fields_reject_mac(self) -> None:
        """Verify that altering any semantic field invalidates the HMAC signature."""
        authority = HostHealthAuthority()
        receipt = authority.issue(
            "host.sensor_clean",
            "HEALTHY",
            "sha256:" + "5" * 64,
            "sha256:" + "6" * 64,
        )

        # 1. Alter status
        tampered_status = HostHealthReceiptV1(
            observer_id=receipt.observer_id,
            status="UNHEALTHY",
            subject_id=receipt.subject_id,
            profile_digest=receipt.profile_digest,
            timestamp=receipt.timestamp,
            authority_effect=receipt.authority_effect,
            nonce=receipt.nonce,
            mac=receipt.mac,
        )
        assert authority.authenticate(tampered_status) is False

        # 2. Alter observer_id
        tampered_obs = HostHealthReceiptV1(
            observer_id="host.sensor_attacker",
            status=receipt.status,
            subject_id=receipt.subject_id,
            profile_digest=receipt.profile_digest,
            timestamp=receipt.timestamp,
            authority_effect=receipt.authority_effect,
            nonce=receipt.nonce,
            mac=receipt.mac,
        )
        assert authority.authenticate(tampered_obs) is False

        # 3. Alter subject_id
        tampered_subj = HostHealthReceiptV1(
            observer_id=receipt.observer_id,
            status=receipt.status,
            subject_id="sha256:" + "e" * 64,
            profile_digest=receipt.profile_digest,
            timestamp=receipt.timestamp,
            authority_effect=receipt.authority_effect,
            nonce=receipt.nonce,
            mac=receipt.mac,
        )
        assert authority.authenticate(tampered_subj) is False

        # 4. Alter profile_digest
        tampered_prof = HostHealthReceiptV1(
            observer_id=receipt.observer_id,
            status=receipt.status,
            subject_id=receipt.subject_id,
            profile_digest="sha256:" + "f" * 64,
            timestamp=receipt.timestamp,
            authority_effect=receipt.authority_effect,
            nonce=receipt.nonce,
            mac=receipt.mac,
        )
        assert authority.authenticate(tampered_prof) is False

    def test_forbidden_model_observers_rejected_at_receipt_boundary(self) -> None:
        """Verify that model/agent observers cannot author HostHealth receipts."""
        forbidden_candidates = [
            "MODEL", "model_1", "LLM", "llm_agent", "AGENT_CODER",
            "DETECTOR_V1", "MATCHER_REGEX", "  model.internal  ",
        ]
        for obs in forbidden_candidates:
            with pytest.raises(ValueError, match="cannot be a model observer"):
                HostHealthReceiptV1(
                    observer_id=obs,
                    status="HEALTHY",
                    subject_id="sha256:" + "1" * 64,
                    profile_digest="sha256:" + "2" * 64,
                    timestamp="2026-11-11T21:00:00Z",
                    authority_effect="None",
                    nonce="a" * 32,
                    mac="b" * 64,
                )

    def test_disallowed_status_rejected_at_receipt_boundary(self) -> None:
        """Verify that only closed statuses are admitted."""
        invalid_statuses = ["OK", "PASS", "BYPASS", "GOOD", "WARNING", ""]
        for st in invalid_statuses:
            with pytest.raises(ValueError, match="status must be one of"):
                HostHealthReceiptV1(
                    observer_id="host.sensor",
                    status=st,
                    subject_id="sha256:" + "1" * 64,
                    profile_digest="sha256:" + "2" * 64,
                    timestamp="2026-11-11T21:00:00Z",
                    authority_effect="None",
                    nonce="a" * 32,
                    mac="b" * 64,
                )


# ==============================================================================
# SECTION 2: TwoSignalRegulatorV1 & Guard Activation Adversarial Testing
# ==============================================================================

class TestTwoSignalRegulatorAdversarial:
    """Adversarial challenge for TwoSignalRegulatorV1 and danger signals."""

    def test_signal1_alone_triggers_actionable_normalization_not_idle(self) -> None:
        """Ensure Signal 1 alone does not idle or blindly refuse, but returns normalized content."""
        regulator = TwoSignalRegulatorV1()
        content = "```python\r\ndef compute(x):\r\n    return x * 2\r\n```"
        match = Signal1Match(
            epitope_name="markdown_fence",
            pattern_matched="```python",
            confidence=Fraction(1),
        )

        outcome = regulator.evaluate(content, [match], None, detector_id="det_format_01")
        assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
        assert outcome.action == "DIAGNOSTIC_OR_NORMALIZE"
        assert outcome.normalized_content is not None
        # Must strip carriage returns and markdown fences via normalize_python
        assert "\r" not in outcome.normalized_content
        assert "def compute(x):" in outcome.normalized_content
        assert "```" not in outcome.normalized_content

    def test_signal1_alone_clean_code_normalized(self) -> None:
        """Ensure Signal 1 alone with standard code is normalized deterministically without refusal."""
        regulator = TwoSignalRegulatorV1()
        content = "x =   1 + 2\n"
        match = Signal1Match(epitope_name="whitespace_check", pattern_matched="   ", confidence=Fraction(4, 5))

        outcome = regulator.evaluate(content, [match], None, detector_id="det_ws")
        assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
        assert outcome.action == "DIAGNOSTIC_OR_NORMALIZE"
        assert outcome.normalized_content is not None

    def test_signal2_alone_enforces_monotone_host_refusal(self) -> None:
        """Signal 2 without Signal 1 is diagnostic; the host check keeps the hold."""
        regulator = TwoSignalRegulatorV1()
        content = "def normal(): return 1"
        danger = Signal2Danger(
            danger_type="REPLAY_FAILURE",
            observer_id="host.audit_subsystem",
            severity=DangerSeverity.MEDIUM,
            evidence_digest="sha256:" + "d" * 64,
            defect_count=1,
        )

        outcome = regulator.evaluate(content, [], danger, detector_id="det_any")
        assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
        assert outcome.action == "HOLD_OR_REPAIR"
        assert outcome.normalized_content is None

    def test_signal2_forbidden_model_observer_raises_two_signal_collapse(self) -> None:
        """Ensure Signal 2 requires genuine authenticated host origin, refusing closed model/detector observers."""
        regulator = TwoSignalRegulatorV1()
        content = "def test_fn(): pass"
        match = Signal1Match(epitope_name="det_hit", pattern_matched="test_fn", confidence=Fraction(1))

        # Closed set defined in FORBIDDEN_DANGER_OBSERVERS: MODEL, LLM, AGENT, DETECTOR, MATCHER, derived_from_signal1
        for bad_obs in ["MODEL", "model", "LLM", "llm", "AGENT", "agent", "DETECTOR", "detector", "MATCHER", "matcher", "derived_from_signal1"]:
            danger = Signal2Danger(
                danger_type="MANIFEST_CONTAMINATION",
                observer_id=bad_obs,
                severity=DangerSeverity.HIGH,
                evidence_digest="sha256:" + "1" * 64,
                defect_count=1,
            )
            with pytest.raises(SignalIndependenceRefusal) as exc:
                regulator.evaluate(content, [match], danger, detector_id="det_1")
            assert exc.value.code == "TWO_SIGNAL_COLLAPSE"

    def test_signal2_sharing_detector_id_raises_two_signal_collapse(self) -> None:
        """Ensure danger signal sharing the detector identity raises TWO_SIGNAL_COLLAPSE."""
        regulator = TwoSignalRegulatorV1()
        content = "target code"
        match = Signal1Match(epitope_name="ep", pattern_matched="target", confidence=Fraction(1))
        danger = Signal2Danger(
            danger_type="MALFORMED_PAYLOAD",
            observer_id="detector_alpha",
            severity=DangerSeverity.HIGH,
            evidence_digest="sha256:" + "2" * 64,
            defect_count=1,
        )
        with pytest.raises(SignalIndependenceRefusal) as exc:
            regulator.evaluate(content, [match], danger, detector_id="detector_alpha")
        assert exc.value.code == "TWO_SIGNAL_COLLAPSE"

    def test_guard_activation_subject_mismatch_refused(self) -> None:
        """Ensure evaluate_activation strictly rejects danger signals observing a different subject."""
        hit = DetectorHitRefV1("sha256:" + "1" * 64, "spec_1", "CODE_A", "sha256:" + "a" * 64)
        danger = DangerSignalReceiptV1("MALFORMED_PAYLOAD", "host_obs", "sha256:" + "b" * 64, "sha256:" + "2" * 64)

        with pytest.raises(ActivationRefusal) as exc:
            evaluate_activation("sha256:" + "0" * 64, hit, danger, externally_admitted=True, suspended=False)
        assert exc.value.code == "SUBJECT_MISMATCH"

    def test_guard_activation_hit_as_danger_evidence_refused(self) -> None:
        """Ensure danger receipt citing detector's own hit_id as evidence raises TWO_SIGNAL_COLLAPSE."""
        hit_id = "sha256:" + "1" * 64
        hit = DetectorHitRefV1(hit_id, "spec_1", "CODE_A", "sha256:" + "a" * 64)
        danger = DangerSignalReceiptV1("MALFORMED_PAYLOAD", "host_obs", "sha256:" + "a" * 64, hit_id)

        with pytest.raises(ActivationRefusal) as exc:
            evaluate_activation("sha256:" + "0" * 64, hit, danger, externally_admitted=True, suspended=False)
        assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


# ==============================================================================
# SECTION 3: ObservationSupportPolicyV1 & MIS Conflict-Graph Testing
# ==============================================================================

class TestObservationSupportPolicyAdversarial:
    """Adversarial challenge for ObservationSupportPolicyV1 conflict-graph MIS."""

    def test_identical_occurrence_ids_collapse_to_one(self) -> None:
        """Ensure multiple observations with identical occurrence_id collapse to support count 1."""
        policy = ObservationSupportPolicyV1()
        observations = [
            RawObservationV1(occurrence_id="dup_occ_1", generating_model_id=f"model_{i}", scaffold_digest=f"scaff_{i}")
            for i in range(10)
        ]
        res = policy.compute_support(observations)
        assert res.support_count == 1
        assert res.eligible_for_provisional is False

    def test_identical_correlation_keys_collapse_to_one(self) -> None:
        """Ensure observations with distinct occurrence_ids but identical correlation keys collapse to 1."""
        policy = ObservationSupportPolicyV1()
        observations = [
            RawObservationV1(
                occurrence_id=f"unique_occ_{i}",
                generating_model_id="same_model",
                scaffold_digest="same_scaffold",
                precedent_set_digest="same_precedent",
                inheritance_root="same_root",
            )
            for i in range(8)
        ]
        res = policy.compute_support(observations)
        assert res.support_count == 1
        assert res.eligible_for_provisional is False

    def test_single_key_correlation_burst_forms_clique_yielding_one(self) -> None:
        """Ensure observations sharing even one correlation key (e.g. generating_model_id) collapse to 1."""
        policy = ObservationSupportPolicyV1()
        observations = [
            RawObservationV1(
                occurrence_id=f"occ_{i}",
                generating_model_id="shared_model_burst",
                scaffold_digest=f"unique_scaffold_{i}",
                precedent_set_digest=f"unique_precedent_{i}",
                inheritance_root=f"unique_root_{i}",
            )
            for i in range(6)
        ]
        res = policy.compute_support(observations)
        assert res.support_count == 1
        assert res.eligible_for_provisional is False

    def test_pairwise_independent_observers_yield_exact_mis(self) -> None:
        """Ensure pairwise independent observations yield exact support count and authorize provisional."""
        policy = ObservationSupportPolicyV1()
        # 3 pairwise-independent observations: all correlation keys disjoint
        obs3 = [
            RawObservationV1("occ_a", "model_1", "scaffold_1", "prec_1", "root_1"),
            RawObservationV1("occ_b", "model_2", "scaffold_2", "prec_2", "root_2"),
            RawObservationV1("occ_c", "model_3", "scaffold_3", "prec_3", "root_3"),
        ]
        res3 = policy.compute_support(obs3)
        assert res3.support_count == 3
        assert res3.eligible_for_provisional is True

        # 5 pairwise-independent observations
        obs5 = [
            RawObservationV1(f"occ_{i}", f"m_{i}", f"s_{i}", f"p_{i}", f"r_{i}")
            for i in range(5)
        ]
        res5 = policy.compute_support(obs5)
        assert res5.support_count == 5
        assert res5.eligible_for_provisional is True

    def test_bipartite_correlation_graph_computes_exact_mis(self) -> None:
        """Ensure MIS computation resolves a bipartite conflict graph accurately.

        Construct 2 clusters:
        Cluster A: 2 observations sharing model_A
        Cluster B: 2 observations sharing model_B
        Cluster A observations have no conflict with Cluster B observations.
        MIS must pick 1 from Cluster A + 1 from Cluster B = 2.
        """
        policy = ObservationSupportPolicyV1()
        observations = [
            RawObservationV1("occ_a1", "model_A", "scaff_1", "prec_1", "root_1"),
            RawObservationV1("occ_a2", "model_A", "scaff_2", "prec_2", "root_2"),
            RawObservationV1("occ_b1", "model_B", "scaff_3", "prec_3", "root_3"),
            RawObservationV1("occ_b2", "model_B", "scaff_4", "prec_4", "root_4"),
        ]
        res = policy.compute_support(observations)
        assert res.support_count == 2
        assert res.eligible_for_provisional is False

    def test_propagated_reference_strictly_rejected(self) -> None:
        """Ensure observations marked as propagated references raise ValueError immediately."""
        policy = ObservationSupportPolicyV1()
        obs = [
            RawObservationV1("occ_1", "m_1", "s_1", "p_1", "r_1"),
            RawObservationV1("occ_propagated", "m_2", "s_2", "p_2", "r_2", is_propagated_reference=True),
        ]
        with pytest.raises(ValueError, match="PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION"):
            policy.compute_support(obs)

    def test_empty_observation_list_returns_zero_support(self) -> None:
        """Ensure empty observation input returns support_count = 0 and authority_effect = None."""
        policy = ObservationSupportPolicyV1()
        res = policy.compute_support([])
        assert res.support_count == 0
        assert res.eligible_for_provisional is False
        assert res.authority_effect == "None"
