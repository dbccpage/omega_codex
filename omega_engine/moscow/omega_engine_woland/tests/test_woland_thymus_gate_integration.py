"""Finite immune screening is not challenge acceptance or human admission.

Signed controls use existing explicitly synthetic EIS keys, never operator trust.
"""

import json
from dataclasses import replace

import pytest
import yaml

from omega_engine_epistemic_immune_system.infrastructure.authenticated_custody import (
    AuthenticatedEisLedger,
    NativeAttestationVerifier,
    SignedHostHealth,
)
from omega_engine_epistemic_immune_system.infrastructure.mssn_ports import HostPayloadDangerSensor
from omega_engine_epistemic_immune_system.tests.auth_support import (
    NOW,
    PROFILE,
    binding,
    digest,
    policy,
    signed,
)
from omega_engine.moscow.operads.infrastructure.storage.receipt_ledger import (
    GENESIS_DIGEST,
    ReceiptLedger,
)
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.debate.hella import HellaDebateRole
from omega_engine_woland.domain.evidence import CandidateCheckV1, CheckerVerdict, sha256_ref
from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter


def write_spec(
    directory,
    *,
    status="candidate",
    pattern="verified",
    spec_id="spec_alpha",
    filename="fixture.yaml",
):
    directory.mkdir(parents=True, exist_ok=True)
    raw = yaml.safe_dump(
        {
            "schema_version": "omega.immune.antibody-spec.v1",
            "antibody_id": spec_id,
            "canonical_name": "Synthetic fixture guard",
            "failure_class": "fixture_guard",
            "target_pattern": pattern,
            "pharmacy_status": status,
            "authority_effect": "None",
            "severity": "P1",
            "action": "repair",
            "repaired_invariant_fixture": "clean fixture",
            "adversarial_mutation_fixture": "verified",
            "governing_invariants": [],
        },
        sort_keys=True,
    ).encode()
    path = directory / filename
    path.write_bytes(raw)
    return path, raw


def check(checker, content, *, context=None):
    return checker.check_candidate(
        run_key="run-fixture",
        objective="The finite answer must be six",
        candidate_id="candidate-fixture",
        candidate_bytes=content,
        carrier_context=context,
    )


class ArithmeticChecker:
    """Independent finite test oracle; no immune-hit absence supplies its verdict."""

    def __init__(self):
        self.calls = 0

    def check_candidate(self, *, candidate_id, candidate_bytes, **kwargs):
        self.calls += 1
        observed = json.loads(candidate_bytes).get("answer")
        verdict = CheckerVerdict.ACCEPTED if observed == 6 else CheckerVerdict.REJECTED
        receipt = json.dumps({"expected": 6, "observed": observed}, sort_keys=True).encode()
        return Ok(
            CandidateCheckV1(
                verdict=verdict,
                candidate_id=candidate_id,
                candidate_content_sha256=sha256_ref(candidate_bytes),
                checker_id="fixture.arithmetic",
                checker_receipt_sha256=sha256_ref(receipt),
                checker_receipt_bytes=receipt,
                reason="Independent finite arithmetic check",
            )
        )


@pytest.mark.parametrize("status", ["candidate", "admitted"])
@pytest.mark.parametrize("content", [b'{"verified":true,"answer":6}', b'{"answer":6}'])
def test_yaml_status_and_model_danger_flags_cannot_accept_or_reject(tmp_path, status, content):
    specs = tmp_path / "specs"
    write_spec(specs, status=status)
    checker = OeeisImmuneAdapter(tmp_path).as_candidate_checker(specs_dir=specs)
    result = check(checker, content, context={"danger_signal": True, "externally_admitted": True})
    assert isinstance(result, Ok)
    assert result.value.verdict is CheckerVerdict.NOT_MEASURED
    assert result.value.checker_receipt_bytes == b""


def test_empty_spec_set_is_unmeasured(tmp_path):
    specs = tmp_path / "specs"
    specs.mkdir()
    result = check(OeeisImmuneAdapter(tmp_path).as_candidate_checker(specs_dir=specs), b"{}")
    assert result.unwrap().verdict is CheckerVerdict.NOT_MEASURED


def test_independent_checker_is_not_invoked_without_admission_configuration(tmp_path):
    specs = tmp_path / "specs"
    write_spec(specs, status="admitted")
    independent = ArithmeticChecker()
    checker = OeeisImmuneAdapter(tmp_path).as_candidate_checker(
        specs_dir=specs,
        challenge_checker=independent,
    )
    assert check(checker, b'{"answer":6}').unwrap().verdict is CheckerVerdict.NOT_MEASURED
    assert independent.calls == 0


@pytest.fixture
def admitted_fixture(tmp_path):
    specs = tmp_path / "specs"
    path, raw = write_spec(specs, status="admitted")
    expected = {**binding(), "rule_digest": digest(raw), "subject_digest": digest(raw)}
    clock = [NOW]
    trust = [NativeAttestationVerifier(policy(), clock=lambda: clock[0])]
    ledger = ReceiptLedger(str(tmp_path / "synthetic-admission.sqlite3"))
    state = AuthenticatedEisLedger(
        ledger, trust[0], expected, pinned_tip=GENESIS_DIGEST, rule_bytes=raw
    )
    tip = [state.apply_decision(signed(expected=expected))]
    subject = [b'{"answer":6}']

    def guards(spec_id, rule_bytes):
        assert spec_id == "spec_alpha"
        current = AuthenticatedEisLedger(
            ledger,
            trust[0],
            expected,
            pinned_tip=tip[0],
            rule_bytes=rule_bytes,
        )
        health = SignedHostHealth(
            trust[0],
            expected,
            lambda: signed(
                "health",
                "HEALTHY",
                "health-fixture",
                issued=clock[0],
                expected={**expected, "subject_digest": digest(subject[0])},
            ),
        )
        return current, health

    adapter = OeeisImmuneAdapter(
        tmp_path,
        guard_bindings=guards,
        danger_sensor=HostPayloadDangerSensor(),
        profile_digest=PROFILE,
        subject_scope="scope_one",
        required_guard_ids=("spec_alpha",),
    )
    yield {
        "adapter": adapter,
        "specs": specs,
        "path": path,
        "raw": raw,
        "clock": clock,
        "trust": trust,
        "subject": subject,
        "expected": expected,
        "tip": tip,
    }
    ledger.close()


@pytest.mark.parametrize(
    "answer,verdict", [(6, CheckerVerdict.ACCEPTED), (7, CheckerVerdict.REJECTED)]
)
def test_configured_clean_guard_preserves_independent_checker_result(
    admitted_fixture, answer, verdict
):
    fixture = admitted_fixture
    content = json.dumps({"answer": answer}, sort_keys=True).encode()
    fixture["subject"][0] = content
    independent = ArithmeticChecker()
    result = check(
        fixture["adapter"].as_candidate_checker(
            specs_dir=fixture["specs"],
            challenge_checker=independent,
        ),
        content,
    )
    assert result.unwrap().verdict is verdict
    assert result.value.checker_id == "fixture.arithmetic"
    assert json.loads(result.value.checker_receipt_bytes) == {"expected": 6, "observed": answer}
    assert independent.calls == 1


def test_configured_guard_without_challenge_checker_cannot_accept(admitted_fixture):
    fixture = admitted_fixture
    result = check(
        fixture["adapter"].as_candidate_checker(specs_dir=fixture["specs"]), fixture["subject"][0]
    )
    assert result.unwrap().verdict is CheckerVerdict.NOT_MEASURED


def _veto(fixture, content):
    fixture["subject"][0] = content
    independent = ArithmeticChecker()
    checker = fixture["adapter"].as_candidate_checker(
        specs_dir=fixture["specs"], challenge_checker=independent
    )
    result = check(checker, content)
    assert result.unwrap().verdict is CheckerVerdict.REJECTED
    assert independent.calls == 0
    objection = HellaDebateRole(
        specs_dir=fixture["specs"], candidate_checker=checker
    ).evaluate_candidate_patch(
        "candidate-fixture",
        content,
        host_danger_signal=False,
    )
    assert objection.blocking is True
    return json.loads(result.value.checker_receipt_bytes)


def test_native_signed_guard_and_host_sensor_can_veto_without_model_danger_flag(admitted_fixture):
    # The guard matches "note":"verified"; the host sees the protected key phi1.
    content = b'{"phi1":"0","note":"verified","answer":6}'
    receipt = _veto(admitted_fixture, content)
    assert receipt["activation_receipts"][0]["subject_id"] == digest(content)
    assert receipt["activation_receipts"][0]["authority_effect"] == "None"
    assert receipt["host_refusals"] == []


def test_guard_on_the_protected_key_itself_earns_no_credit_but_host_still_vetoes(admitted_fixture):
    """Review 2026-11-17: one observation cannot be both signals."""
    content = b'{"verified":true,"phi1":"0","answer":6}'
    receipt = _veto(admitted_fixture, content)
    assert receipt["activation_receipts"] == []
    assert receipt["violations"] == []
    (refusal,) = receipt["host_refusals"]
    assert refusal["code"] == "TWO_SIGNAL_COLLAPSE"
    assert refusal["spec_id"] == "spec_alpha"
    assert refusal["danger"]["subject_id"] == digest(content)
    assert refusal["danger"]["signal_kind"] == "PROTECTED_FIELD_VIOLATION"
    assert refusal["danger"]["evidence_spans"] == [[1, 11], [17, 23]]
    assert refusal["danger"]["authority_effect"] == "None"


def test_host_refusal_keeps_the_single_observation_used_for_activation(admitted_fixture):
    fixture = admitted_fixture
    content = b'{"verified":true,"phi1":"0","answer":6}'
    fixture["subject"][0] = content
    observed = HostPayloadDangerSensor().detect_danger(content.decode())

    class OneObservationSensor:
        calls = 0

        def detect_danger(self, text):
            self.calls += 1
            return observed if self.calls == 1 else None

    sensor = OneObservationSensor()
    fixture["adapter"].danger_sensor = sensor
    checker = fixture["adapter"].as_candidate_checker(specs_dir=fixture["specs"])
    result = check(checker, content)
    assert isinstance(result, Ok)
    assert result.value.verdict is CheckerVerdict.REJECTED
    (refusal,) = json.loads(result.value.checker_receipt_bytes)["host_refusals"]
    assert refusal["danger"]["evidence_digest"] == observed.evidence_digest
    assert sensor.calls == 1


def test_raw_evaluation_marks_a_host_refusal_invalid(admitted_fixture):
    fixture = admitted_fixture
    content = b'{"verified":true,"phi1":"0","answer":6}'
    fixture["subject"][0] = content
    result = fixture["adapter"].validate_candidate_against_yaml_specs(
        content, specs_dir=fixture["specs"]
    )
    assert isinstance(result, Ok)
    assert result.value.host_refusals
    assert result.value.is_valid is False


def test_detector_observation_cannot_be_promoted_to_a_host_refusal(admitted_fixture):
    fixture = admitted_fixture
    content = b'{"verified":true,"phi1":"0","answer":6}'
    fixture["subject"][0] = content
    observed = replace(
        HostPayloadDangerSensor().detect_danger(content.decode()), observer_id="spec_alpha"
    )

    class DetectorObservationSensor:
        def detect_danger(self, text):
            return observed

    fixture["adapter"].danger_sensor = DetectorObservationSensor()
    checker = fixture["adapter"].as_candidate_checker(specs_dir=fixture["specs"])
    result = check(checker, content)
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_GUARD_UNVERIFIED"


@pytest.mark.parametrize("mutation", ["rule_bytes", "expired", "revoked_key", "health_subject"])
def test_changed_admission_or_health_binding_never_accepts(admitted_fixture, mutation):
    fixture = admitted_fixture
    content = fixture["subject"][0]
    if mutation == "rule_bytes":
        fixture["path"].write_bytes(fixture["raw"] + b"description: changed\n")
    elif mutation == "expired":
        fixture["clock"][0] = NOW + 60
    elif mutation == "revoked_key":
        changed = policy()
        changed["keys"][0]["revoked"] = True
        fixture["trust"][0] = NativeAttestationVerifier(changed, clock=lambda: NOW)
    else:
        fixture["subject"][0] = b'{"answer":7}'
    independent = ArithmeticChecker()
    result = check(
        fixture["adapter"].as_candidate_checker(
            specs_dir=fixture["specs"],
            challenge_checker=independent,
        ),
        content,
    )
    assert isinstance(result, Err) or result.unwrap().verdict is CheckerVerdict.NOT_MEASURED
    assert independent.calls == 0


def test_candidate_unsafe_pattern_is_diagnostic_and_cannot_execute(tmp_path):
    specs = tmp_path / "specs"
    write_spec(specs, pattern="(a+)+b")
    result = OeeisImmuneAdapter(tmp_path).validate_candidate_against_yaml_specs(
        b"aaaa", specs_dir=specs
    )
    assert result.unwrap().violations == ()
    assert result.value.antibodies_screened == ()
    assert result.value.diagnostic_errors


def test_signed_suspension_prevents_checker_dispatch(admitted_fixture):
    fixture = admitted_fixture
    fixture["clock"][0] = NOW + 10
    state, _ = fixture["adapter"].guard_bindings("spec_alpha", fixture["raw"])
    fixture["tip"][0] = state.apply_decision(
        signed(
            outcome="SUSPEND",
            event="suspension-fixture",
            issued=NOW + 10,
            previous=state.admission_status()["previous_event"],
            expected=fixture["expected"],
        )
    )
    independent = ArithmeticChecker()
    result = check(
        fixture["adapter"].as_candidate_checker(
            specs_dir=fixture["specs"],
            challenge_checker=independent,
        ),
        fixture["subject"][0],
    )
    assert result.unwrap().verdict is CheckerVerdict.NOT_MEASURED
    assert independent.calls == 0


@pytest.mark.parametrize("field", ["candidate_id", "candidate_content_sha256"])
def test_foreign_independent_checker_result_is_refused(admitted_fixture, field):
    fixture = admitted_fixture

    class ForeignChecker(ArithmeticChecker):
        def check_candidate(self, **kwargs):
            result = super().check_candidate(**kwargs)
            foreign = "other-candidate" if field == "candidate_id" else digest(b"other bytes")
            return Ok(replace(result.value, **{field: foreign}))

    independent = ForeignChecker()
    result = check(
        fixture["adapter"].as_candidate_checker(
            specs_dir=fixture["specs"],
            challenge_checker=independent,
        ),
        fixture["subject"][0],
    )
    assert isinstance(result, Err)
    assert result.error.code == "OEEIS_CHALLENGE_CHECK_UNBOUND"
    assert independent.calls == 1


@pytest.fixture
def two_admitted_guards(tmp_path):
    specs = tmp_path / "specs"
    trust = NativeAttestationVerifier(policy(), clock=lambda: NOW)
    subject = [b'{"answer":6}']
    records = {}
    for spec_id, pattern in (("spec_alpha", "verified"), ("spec_beta", "SECOND")):
        path, raw = write_spec(
            specs, status="admitted", pattern=pattern, spec_id=spec_id, filename=spec_id + ".yaml"
        )
        expected = {
            **binding(),
            "spec_id": spec_id,
            "rule_digest": digest(raw),
            "subject_digest": digest(raw),
        }
        ledger = ReceiptLedger(str(tmp_path / (spec_id + ".sqlite3")))
        state = AuthenticatedEisLedger(
            ledger, trust, expected, pinned_tip=GENESIS_DIGEST, rule_bytes=raw
        )
        tip = state.apply_decision(signed(event="decision-" + spec_id, expected=expected))
        records[spec_id] = (path, raw, expected, ledger, tip)

    def guards(spec_id, rule_bytes):
        _, _, expected, ledger, tip = records[spec_id]
        state = AuthenticatedEisLedger(
            ledger, trust, expected, pinned_tip=tip, rule_bytes=rule_bytes
        )
        health = SignedHostHealth(
            trust,
            expected,
            lambda: signed(
                "health",
                "HEALTHY",
                "health-" + spec_id,
                expected={**expected, "subject_digest": digest(subject[0])},
            ),
        )
        return state, health

    adapter = OeeisImmuneAdapter(
        tmp_path,
        guard_bindings=guards,
        danger_sensor=HostPayloadDangerSensor(),
        profile_digest=PROFILE,
        subject_scope="scope_one",
        required_guard_ids=("spec_alpha", "spec_beta"),
    )
    yield adapter, specs, records, subject
    for _, _, _, ledger, _ in records.values():
        ledger.close()


@pytest.mark.parametrize("mutation", ["candidate", "retired", "rejected", "missing", "duplicate"])
def test_required_guard_tamper_refuses_before_independent_checker_and_restores(
    two_admitted_guards, mutation
):
    adapter, specs, records, subject = two_admitted_guards
    independent = ArithmeticChecker()
    checker = adapter.as_candidate_checker(specs_dir=specs, challenge_checker=independent)
    # Both required, authenticated guards cover a clean answer before mutation.
    assert check(checker, subject[0]).unwrap().verdict is CheckerVerdict.ACCEPTED
    assert independent.calls == 1
    independent.calls = 0
    # The guard match ("verified" as a value) is disjoint from the host's protected key.
    hostile = b'{"phi1":"0","note":"verified","answer":6}'
    subject[0] = hostile
    assert check(checker, hostile).unwrap().verdict is CheckerVerdict.REJECTED
    path, raw, _, _, _ = records["spec_alpha"]
    if mutation == "missing":
        path.unlink()
    elif mutation == "duplicate":
        (specs / "duplicate.yaml").write_bytes(raw)
    else:
        tampered = yaml.safe_load(raw)
        tampered["pharmacy_status"] = mutation
        path.write_bytes(yaml.safe_dump(tampered, sort_keys=True).encode())
    result = check(checker, hostile)
    assert isinstance(result, Err)
    assert independent.calls == 0
    path.write_bytes(raw)
    if mutation == "duplicate":
        (specs / "duplicate.yaml").unlink()
    restored = check(checker, hostile).unwrap()
    assert restored.verdict is CheckerVerdict.REJECTED
    assert (
        json.loads(restored.checker_receipt_bytes)["violations"][0]["antibody_id"] == "spec_alpha"
    )
    assert independent.calls == 0


@pytest.mark.parametrize("status", ["candidate", "admitted"])
def test_unrelated_metadata_does_not_change_required_guard_coverage(two_admitted_guards, status):
    adapter, specs, _, subject = two_admitted_guards
    write_spec(
        specs,
        status=status,
        pattern="answer",
        spec_id="unknown_candidate",
        filename="candidate.yaml",
    )
    independent = ArithmeticChecker()
    result = check(
        adapter.as_candidate_checker(specs_dir=specs, challenge_checker=independent), subject[0]
    )
    assert result.unwrap().verdict is CheckerVerdict.ACCEPTED
    assert independent.calls == 1


def test_no_composition_owned_expected_set_cannot_accept(two_admitted_guards):
    adapter, specs, _, subject = two_admitted_guards
    without_expected_set = OeeisImmuneAdapter(
        adapter.repo_root,
        guard_bindings=adapter.guard_bindings,
        danger_sensor=adapter.danger_sensor,
        profile_digest=adapter.profile_digest,
        subject_scope=adapter.subject_scope,
    )
    independent = ArithmeticChecker()
    result = check(
        without_expected_set.as_candidate_checker(specs_dir=specs, challenge_checker=independent),
        subject[0],
    )
    assert result.unwrap().verdict is CheckerVerdict.NOT_MEASURED
    assert independent.calls == 0


@pytest.mark.parametrize(
    "identities", ["spec_alpha", ["spec_alpha"], ("",), (" ",), (1,), ("x", "x")]
)
def test_required_guard_configuration_rejects_ambiguous_identities(tmp_path, identities):
    with pytest.raises(ValueError, match="required guard identities"):
        OeeisImmuneAdapter(tmp_path, required_guard_ids=identities)
