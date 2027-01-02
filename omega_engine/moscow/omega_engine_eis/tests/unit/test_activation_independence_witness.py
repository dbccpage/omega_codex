"""Two-signal independence needs a location witness, not only distinct names.

Review finding (2026-11-17, anomalon 412505bf): ``danger_receipt`` copied only kind,
observer, subject and evidence digest from ``Signal2Danger``, dropping its evidence
spans. A regex hit on ``phi1`` in ``{"phi1":"0"}`` and the host protected-field
observation of the same key then passed receipt activation as two signals, while the
screening law refused the same pair as ``TWO_SIGNAL_COLLAPSE``.

The vectors here are the ones in the Rust test
``omega_engine/crates_rs/tests/omega_epistemic_immune_system/activation_independence_witness.rs``,
so the Python law, the Rust law and the native endpoint share one truth table.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib

import pytest

from omega_engine_epistemic_immune_system.domain.danger_signals import (
    SignalIndependenceRefusal,
    assert_signals_independent,
)
from omega_engine_epistemic_immune_system.domain.guard_activation import (
    ActivationRefusal,
    DangerSignalReceiptV1,
    DetectorHitRefV1,
    evaluate_activation,
)
from omega_engine_epistemic_immune_system.domain.safe_pattern import compile_safe_pattern
from omega_engine_epistemic_immune_system.domain.value_objects import Signal1Match
from omega_engine_epistemic_immune_system.infrastructure.mssn_ports import HostPayloadDangerSensor
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeGuardActivationPolicy,
)
from omega_engine_epistemic_immune_system.use_cases.guard_activation import (
    activate_learned_guard,
    danger_receipt,
    subject_digest,
)

SUBJECT = "sha256:5b1e4a3c6f0b2d8e9a7c1f3e5d7b9a0c2e4f6a8b0d1c3e5f7a9b1d3c5e7f9a1b"
PROFILE = "sha256:" + "1" * 64
HIT = "sha256:" + "2" * 64
EVIDENCE = "sha256:" + "3" * 64
OBSERVER = "host-payload-structure-and-protected-fields"


def _hit(match_spans=(), evaluated_kinds=(), subject=SUBJECT):
    return DetectorHitRefV1(
        hit_id=HIT, spec_id="guard_phi1", failure_code="guard_match", subject_id=subject,
        match_spans=match_spans, evaluated_kinds=evaluated_kinds,
    )


def _danger(evidence_spans=()):
    return DangerSignalReceiptV1(
        signal_kind="PROTECTED_FIELD_VIOLATION", observer_id=OBSERVER,
        subject_id=SUBJECT, evidence_digest=EVIDENCE, evidence_spans=evidence_spans,
    )


def _code(hit, danger):
    try:
        evaluate_activation(PROFILE, hit, danger, externally_admitted=True,
                            suspended=False, disposition="REFUSE")
    except ActivationRefusal as refusal:
        return refusal.code
    return "ACTIVATED"


TRUTH_TABLE = [
    ("one protected key", ((2, 6),), (), ((1, 7),), "TWO_SIGNAL_COLLAPSE"),
    ("disjoint locations", ((9, 10),), (), ((1, 7),), "ACTIVATED"),
    ("located match, unlocated danger", ((2, 6),), (), (), "TWO_SIGNAL_COLLAPSE"),
    ("detector evaluates the kind", (), ("PROTECTED_FIELD_VIOLATION",), ((1, 7),),
     "TWO_SIGNAL_COLLAPSE"),
]


@pytest.mark.parametrize(("name", "match", "kinds", "evidence", "expected"), TRUTH_TABLE)
def test_python_law(name, match, kinds, evidence, expected):
    assert _code(_hit(match, kinds), _danger(evidence)) == expected, name


def test_spans_are_bound_into_the_receipt_id():
    located, moved, unlocated = _danger(((1, 7),)), _danger(((8, 9),)), _danger(())
    assert located.receipt_id != moved.receipt_id
    assert located.receipt_id != unlocated.receipt_id


@pytest.mark.parametrize(
    "spans", [((3, 3),), ((5, 2),), ((-1, 2),), ((0, True),), (("0", 1),), ((0, 1),) * 257]
)
def test_malformed_spans_are_refused(spans):
    with pytest.raises(ValueError):
        _hit(spans)
    with pytest.raises(ValueError):
        _danger(spans)


def test_unregistered_evaluated_kind_is_refused():
    with pytest.raises(ValueError):
        _hit(evaluated_kinds=("NOT_A_KIND",))


def test_danger_receipt_keeps_the_sensor_spans():
    content = '{"phi1":"0"}'
    signal = HostPayloadDangerSensor().detect_danger(content)
    receipt = danger_receipt(signal, subject_digest(content))
    assert receipt.evidence_spans == signal.evidence_spans == ((1, 7),)


class _Admitted:
    def is_externally_admitted(self, spec_id, subject_scope):
        return True

    def is_suspended(self, spec_id, subject_scope):
        return False


def _review_pair(content):
    found = compile_safe_pattern("phi1").search(content)
    subject = subject_digest(content)
    hit = DetectorHitRefV1(
        hit_id="sha256:" + hashlib.sha256(found.group().encode()).hexdigest(),
        spec_id="guard_phi1", failure_code="guard_match", subject_id=subject,
        match_spans=((found.start(), found.end()),),
    )
    return found, hit


def test_screening_and_native_activation_agree_on_the_review_example():
    """The pair the review reproduced: screening and activation both refuse it."""
    content = '{"phi1":"0"}'
    found, hit = _review_pair(content)
    signal = HostPayloadDangerSensor().detect_danger(content)
    with pytest.raises(SignalIndependenceRefusal) as screened:
        assert_signals_independent(
            (Signal1Match("guard_phi1", found.group(), Fraction(1), found.start()),), signal,
            detector_id="regex", detector_predicates=frozenset(), offsets_are_content=True,
        )
    assert screened.value.code == "TWO_SIGNAL_COLLAPSE"
    with pytest.raises(ActivationRefusal) as activated:
        activate_learned_guard(
            PROFILE, "guard_phi1", hit, content, subject_scope="scope",
            sensor=HostPayloadDangerSensor(), guard_state=_Admitted(),
        )
    assert activated.value.code == "TWO_SIGNAL_COLLAPSE"


def test_python_law_refuses_the_real_sensor_receipt():
    content = '{"phi1":"0"}'
    _, hit = _review_pair(content)
    assert _code(hit, danger_receipt(
        HostPayloadDangerSensor().detect_danger(content), subject_digest(content)
    )) == "TWO_SIGNAL_COLLAPSE"


@pytest.mark.parametrize(
    "match,kinds",
    [(((2, 6),), ()), ((), ("PROTECTED_FIELD_VIOLATION",))],
)
def test_hit_projection_keeps_independence_witness(match, kinds):
    original = _hit(match, kinds)
    projected = DetectorHitRefV1.from_hit(original)
    assert projected == original
    assert _code(projected, _danger(((1, 7),))) == "TWO_SIGNAL_COLLAPSE"


@pytest.mark.parametrize("spans", [((0, 2**64),), ((2**64, 2**64 + 1),)])
def test_span_coordinates_share_the_native_u64_boundary(spans):
    with pytest.raises(ValueError):
        _hit(spans)
    with pytest.raises(ValueError):
        _danger(spans)


@pytest.mark.parametrize("kind", [[], {}, True, 1])
def test_malformed_evaluated_kinds_raise_value_error(kind):
    with pytest.raises(ValueError):
        _hit(evaluated_kinds=(kind,))


def test_new_spans_do_not_shift_existing_positional_danger_arguments():
    receipt = DangerSignalReceiptV1(
        "PROTECTED_FIELD_VIOLATION", OBSERVER, SUBJECT, EVIDENCE,
        "HOST", "None", "omega.antiskill.danger-signal-receipt.v1",
    )
    assert receipt == _danger()


@pytest.mark.parametrize(("name", "match", "kinds", "evidence", "expected"), TRUTH_TABLE)
def test_native_activation_matches_the_domain_witness_truth_table(
    name, match, kinds, evidence, expected
):
    hit, danger = _hit(match, kinds), _danger(evidence)
    policy = NativeGuardActivationPolicy()
    if expected == "TWO_SIGNAL_COLLAPSE":
        with pytest.raises(ActivationRefusal) as outcome:
            evaluate_activation(
                PROFILE, hit, danger, externally_admitted=True,
                suspended=False, disposition="REFUSE", policy=policy,
            )
        assert outcome.value.code == expected, name
    else:
        native = evaluate_activation(
            PROFILE, hit, danger, externally_admitted=True,
            suspended=False, disposition="REFUSE", policy=policy,
        )
        reference = evaluate_activation(
            PROFILE, hit, danger, externally_admitted=True,
            suspended=False, disposition="REFUSE",
        )
        assert native.to_dict() == reference.to_dict(), name
