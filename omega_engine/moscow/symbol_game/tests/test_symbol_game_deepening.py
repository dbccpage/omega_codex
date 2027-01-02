"""
test_symbol_game_deepening.py
=============================

Comprehensive unit tests for the deepened Clean Architecture components of omega_engine_pfp:
- PacketCodec (sealing, canonical JSON, SHA-256 verification)
- ProposalEvaluator (residual drops, contractiveness, kill conditions, ranking)
- SymbolGameEngine (deep facade seam)
- Protocols & Ports compliance

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from omega_engine_pfp import (
    ObstructionScore,
    PacketCodec,
    ProposalEvaluator,
    SymbolGameController,
    SymbolGameEngine,
)
from omega_engine_pfp.domain.evaluator import KillReason
from omega_engine_pfp.domain.exceptions import SymbolGameValidationError
from omega_engine_pfp.domain.models import SymbolGameEnvelope
from omega_engine_pfp.domain.ports.ports import EvaluatorPort, StoragePort
from omega_engine_pfp.functional_boundary import RustFunctionalRequired


def test_packet_codec_seal_and_verify():
    payload = {
        "title": "Discrete Cochain Retraction",
        "dimension": 28,
        "active_residue": [Fraction(2, 5), Fraction(1, 5), Fraction(0)],
    }
    envelope = PacketCodec.seal(payload, packet_family="retraction_turn")

    assert envelope["schema_version"] == "2.0.0"
    assert envelope["packet_family"] == "retraction_turn"
    assert envelope["authority_effect"] == "None"
    assert "payload_sha256" in envelope
    assert "envelope_sha256" in envelope

    is_valid, sha, msg = PacketCodec.verify(envelope)
    assert is_valid is True
    assert sha == envelope["payload_sha256"]
    assert msg == "OK"


def test_packet_codec_tamper_detection():
    payload = {"key": "original_value"}
    envelope = PacketCodec.seal(payload, packet_family="audit_packet")

    # Tamper with payload
    tampered_envelope = dict(envelope)
    tampered_envelope["payload"] = {"key": "tampered_value"}

    is_valid, _, msg = PacketCodec.verify(tampered_envelope)
    assert is_valid is False
    assert "mismatch" in msg


def test_packet_codec_authority_rejection():
    payload = {"key": "val"}
    envelope = PacketCodec.seal(payload, packet_family="audit")

    illegal_envelope = dict(envelope)
    illegal_envelope["authority_effect"] = "FullAdmin"

    is_valid, _, msg = PacketCodec.verify(illegal_envelope)
    assert is_valid is False
    assert "Prohibited authority effect" in msg


def test_packet_codec_verify_refuses_flipped_envelope_byte():
    payload = {"key": "original_value"}
    envelope = PacketCodec.seal(payload, packet_family="audit_packet")
    assert PacketCodec.verify(envelope)[0] is True

    family = envelope["packet_family"]
    flipped = ("X" if family[:1] != "X" else "Y") + family[1:]
    assert flipped != family
    tampered = dict(envelope)
    tampered["packet_family"] = flipped

    is_valid, _, msg = PacketCodec.verify(tampered)
    assert is_valid is False
    assert "Envelope SHA-256 mismatch" in msg


def test_proposal_evaluator_contractive_success():
    evaluator = ProposalEvaluator()
    result = evaluator.evaluate_proposal(
        proposal_id="prop_001",
        initial_mass=Fraction(27, 5),
        final_mass=Fraction(14, 5),
        effort=2,
    )

    assert result.is_admissible is True
    assert result.strict_descent is True
    assert result.kill_reason == KillReason.NONE
    assert result.mass_drop == Fraction(13, 5)
    assert result.efficiency == Fraction(13, 10)
    assert result.authority_effect == "None"


def test_proposal_evaluator_non_contractive_rejection():
    evaluator = ProposalEvaluator()
    result = evaluator.evaluate_proposal(
        proposal_id="prop_002",
        initial_mass=2,
        final_mass=Fraction(9, 2),
        effort=1,
    )

    assert result.is_admissible is False
    assert result.strict_descent is False
    assert result.kill_reason == KillReason.NON_CONTRACTIVE
    assert result.mass_drop < 0


def test_proposal_evaluator_authority_leak_rejection():
    evaluator = ProposalEvaluator()
    result = evaluator.evaluate_proposal(
        proposal_id="prop_003",
        initial_mass=5,
        final_mass=2,
        metadata={"authority_effect": "StateMutation"},
    )

    assert result.is_admissible is False
    assert result.kill_reason == KillReason.AUTHORITY_LEAK


def test_proposal_evaluator_ranking():
    evaluator = ProposalEvaluator()
    p1 = evaluator.evaluate_proposal("p1", 5, 4, effort=1)  # drop 1, eff 1
    p2 = evaluator.evaluate_proposal("p2", 5, 1, effort=1)  # drop 4, eff 4
    p3 = evaluator.evaluate_proposal("p3", 5, 6, effort=1)  # non-contractive

    ranked = evaluator.rank_proposals([p1, p2, p3])
    assert len(ranked) == 2
    assert ranked[0].proposal_id == "p2"
    assert ranked[1].proposal_id == "p1"


def test_symbol_game_engine_facade_seam():
    engine = SymbolGameEngine()

    # 1. Turn execution
    outcome = engine.execute_turn("turn_task_1", "retract discrete cochain")
    assert outcome.purity > 0.0
    assert outcome.authority_effect == "None"

    # 2. Problem solving fails closed: Phi1 and Gamma2 are minted only by
    # omega_engine/crates_rs/omega_functional/src, and no Rust-backed adapter
    # backs the facade yet, so it must refuse rather than report PASSED.
    with pytest.raises(RustFunctionalRequired, match="RUST_FUNCTIONAL_REQUIRED"):
        engine.solve_problem("reduce 1-cochain boundary defect", max_steps=3)

    # 3. Packet sealing and verification
    sealed = engine.seal_packet({"metric": "phi_1", "val": Fraction(0)}, "metric_packet")
    is_valid, _, _ = engine.verify_packet(sealed)
    assert is_valid is True

    # 4. Proposal evaluation
    eval_res = engine.evaluate_proposal("prop_seam", 10, 3)
    assert eval_res.is_admissible is True
    assert eval_res.mass_drop == Fraction(7, 1)


def test_evaluator_port_protocol():
    evaluator = ProposalEvaluator()
    assert isinstance(evaluator, EvaluatorPort)


def test_pfp_01_float_tiny_increase_refused_in_exact_mode():
    from omega_engine_pfp.domain.services.evaluator import (
        EvaluatorConfig,
        EvaluatorRefusalError,
    )

    for evaluator in (
        ProposalEvaluator(),
        ProposalEvaluator(config=EvaluatorConfig(require_exactness=True)),
    ):
        with pytest.raises(EvaluatorRefusalError, match="FLOAT_REFUSED") as exc_info:
            evaluator.evaluate_proposal("probe", 0, 1e-10)
        assert exc_info.value.code == "FLOAT_REFUSED"

    with pytest.raises(EvaluatorRefusalError, match="EXACTNESS_REQUIRED") as exc_info:
        EvaluatorConfig(require_exactness=False)
    assert exc_info.value.code == "EXACTNESS_REQUIRED"

    rop_res = SymbolGameEngine().evaluate_proposal_result("probe", 0, 1e-10)
    assert rop_res.is_failure
    assert getattr(rop_res.error, "code", None) == "FLOAT_REFUSED"


def test_pfp_01_exact_tiny_increase_rejected_as_non_contractive():
    evaluator = ProposalEvaluator()
    result = evaluator.evaluate_proposal("probe", 0, Fraction(1, 10**10))
    assert result.is_admissible is False
    assert result.strict_descent is False
    assert result.kill_reason == KillReason.NON_CONTRACTIVE
    assert result.final_l1_mass == Fraction(1, 10**10)
    assert result.mass_drop == Fraction(-1, 10**10)


def test_pfp_02_equal_masses_reported_as_nonincrease_not_strict_descent():
    evaluator = ProposalEvaluator()
    result = evaluator.evaluate_proposal("probe_equal", 1, 1)
    assert result.is_admissible is True
    assert result.strict_descent is False
    assert result.mass_drop == Fraction(0, 1)
    assert "Nonincrease" in result.details
    assert "Strict descent" not in result.details


def test_pfp_02_negative_masses_refused():
    from omega_engine_pfp.domain.services.evaluator import EvaluatorRefusalError

    evaluator = ProposalEvaluator()
    for init_m, fin_m in ((1, -1), (-1, 1), (0, Fraction(-1, 10**10))):
        with pytest.raises(EvaluatorRefusalError, match="NEGATIVE_L1_MASS") as exc_info:
            evaluator.evaluate_proposal("probe_neg", init_m, fin_m)
        assert exc_info.value.code == "NEGATIVE_L1_MASS"
