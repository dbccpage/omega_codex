"""Fixture input custody at the public council bout boundary. AuthorityEffect: None."""
import copy
import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland.domain.fixture_input_context import (
    FixtureInputContextError,
    detach_fixture_input_context,
)
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.domain.specialization import SwarmTypeV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import build_woland_spine, build_woland_swarm
from omega_engine_woland.use_cases import governing_councils_bout_use_case as bout_module
from omega_engine_woland.use_cases.base_swarm.specializations import (
    OmegaEngineGoverningCouncilsSwarm,
)
from omega_engine_woland.use_cases.governing_councils_bout_use_case import (
    GoverningCouncilsBoutUseCase,
)
from omega_engine_woland.use_cases.persistence import recompute_receipt_id

PROVENANCE = {
    "source": "SUPPLIED_REQUEST_CONTEXT",
    "dialogue": "SCRIPTED_CUES",
    "obligations": "SCRIPTED_FIXTURE",
    "derived_conclusions": False,
}


@pytest.fixture(autouse=True)
def _isolated_intelligence_root(tmp_path, monkeypatch):
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


def _context():
    return {
        "session_id": "council-fixture-input",
        "motion_text": (
            "  Consider the exact motion.\r\n" + "bounded premise; " * 200
            + "FINAL MOTION TAIL café / cafe\u0301\n"
        ),
        "evidence": [{
            "locator": "fixture://evidence/one", "sha256": "a" * 64,
            "statement": "Only this retained evidence was supplied.",
        }],
        "dissent": [{"seat_id": "A", "text": "Do not omit this dissent: <unverified>."}],
        "scalars": [True, False, None, 1, 1.0, -0.0, 2**64 + 1, 10**99 + 7],
    }


def _request(context):
    return WolandBoutRequestV1(
        objective="Observe supplied motion, evidence and dissent.",
        task_key="council-input-binding", fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS, carrier_context=context,
    )


def _read(outcome):
    summary = json.loads(Path(outcome.summary_path).read_text(encoding="utf-8"))
    receipt = json.loads(Path(outcome.receipt_path).read_text(encoding="utf-8"))
    return summary, receipt


def _assert_exact_json(actual, expected):
    # Dict equality alone conflates True/1 and 1/1.0 and loses the sign of zero.
    assert json.dumps(actual, sort_keys=True, ensure_ascii=False, allow_nan=False) == json.dumps(
        expected, sort_keys=True, ensure_ascii=False, allow_nan=False,
    )


def _assert_custody(outcome, context):
    summary, receipt = _read(outcome)
    _assert_exact_json(summary["carrier_final"]["input_context"], context)
    assert summary["carrier_final"]["input_context_provenance"] == PROVENANCE
    assert receipt["input_context_provenance"] == PROVENANCE
    assert receipt["fixture_mode"] is True
    assert recompute_receipt_id(Path(outcome.summary_path).parent, native_support=DefaultNativeOperationPort()) == outcome.receipt_id
    evidence = {
        "task_key": summary["task_key"], "objective": summary["objective"],
        "swarm_type": "governing-councils", "motion_votes_cast": 0,
        "retinue_voting_abstention": True, "beats_count": 20,
        "carrier_final": summary["carrier_final"],
    }
    assert receipt["evidence_sha256"] == hashlib.sha256(
        json.dumps(evidence, sort_keys=True, ensure_ascii=False).encode("utf-8"),
    ).hexdigest()
    return summary, receipt


def test_full_motion_evidence_and_dissent_are_retained(tmp_path):
    context = _context()
    result = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort()).execute_bout(
        _request(context), output_dir=tmp_path / "output",
    )
    assert result.is_ok, result
    outcome = result.unwrap()
    summary, _ = _assert_custody(outcome, context)
    summary_path = Path(outcome.summary_path)
    original_bytes = summary_path.read_bytes()
    for replacement in (context["motion_text"] + "!", context["motion_text"][:100]):
        altered = copy.deepcopy(summary)
        altered["carrier_final"]["input_context"]["motion_text"] = replacement
        try:
            summary_path.write_text(json.dumps(altered, ensure_ascii=False), encoding="utf-8")
            assert recompute_receipt_id(summary_path.parent, native_support=DefaultNativeOperationPort()) != outcome.receipt_id
        finally:
            summary_path.write_bytes(original_bytes)


def test_real_named_swarm_preserves_context_without_promoting_supplied_fields(tmp_path):
    context = _context() | {
        "authority_effect": "AUTHORIZED", "motion_votes_cast": 99,
        "retinue_voting_abstention": False, "acts_completed": 999,
        "open_obligations": [{"obligation_id": "FORGED-SUPPLIED-OBLIGATION"}],
        "input_context_provenance": {"derived_conclusions": True},
    }
    spine = build_woland_spine(repo_root=tmp_path, swarm_type=SwarmTypeV1.GOVERNING_COUNCILS)
    swarm = build_woland_swarm(OmegaEngineGoverningCouncilsSwarm, spine=spine)
    result = swarm.run_bout(
        "Observe the full supplied fixture docket.", "composed-council-input",
        fixture_mode=True, carrier_context=context, max_rounds=1,
    )
    assert result.is_ok, result
    outcome = result.unwrap().outcome
    summary, receipt = _assert_custody(outcome, context)
    carrier = summary["carrier_final"]
    assert carrier["acts_completed"] == 7
    assert len(carrier["open_obligations"]) == 2
    assert all(item["obligation_id"] != "FORGED-SUPPLIED-OBLIGATION"
               for item in summary["open_obligations_harvested"])
    for data in (summary, receipt, carrier):
        assert data["authority_effect"] == "None"
        assert data["motion_votes_cast"] == 0
        assert data["retinue_voting_abstention"] is True
    assert outcome.is_check_passed is False
    novella = Path(outcome.novella_path).read_text(encoding="utf-8")
    assert "Supplied context is retained" in novella
    assert "obligations are scripted fixtures" in novella
    assert "neither is a conclusion derived from the supplied context" in novella


def test_context_detaches_before_dialogue_and_accepts_shared_acyclic_values(tmp_path, monkeypatch):
    context = _context()
    context["same_evidence_again"] = context["evidence"]
    expected = copy.deepcopy(context)
    use_case = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())
    real_render = use_case.synthesizer.render_dialogue

    def mutate_caller_then_render(speaker, cue):
        context["motion_text"] = "Changed by caller after admission"
        context["evidence"][0]["statement"] = "Changed nested caller evidence"
        return real_render(speaker, cue)

    monkeypatch.setattr(use_case.synthesizer, "render_dialogue", mutate_caller_then_render)
    result = use_case.execute_bout(_request(context), output_dir=tmp_path / "output")
    assert result.is_ok, result
    assert context != expected
    _assert_custody(result.unwrap(), expected)


def _nested(container_count):
    value = {}
    for _ in range(container_count - 1):
        value = {"nested": value}
    return value


def _invalid_context(case):
    if case == "cycle":
        cyclic = {}
        cyclic["self"] = cyclic
        return cyclic
    if case == "object-subclass":
        class Subclass(dict):
            pass
        return Subclass()
    return {
        "tuple": {"values": (1, 2)}, "integer-key": {1: "would be coerced"},
        "nan": {"number": float("nan")}, "infinity": {"number": float("inf")},
        "surrogate": {"text": "\ud800"}, "too-deep": _nested(33),
        "unicode-byte-limit": {"motion": "é" * 131_072},
        "huge-integer": {"number": 10**5000},
    }[case]


@pytest.mark.parametrize("case", [
    "tuple", "integer-key", "nan", "infinity", "surrogate", "cycle",
    "object-subclass", "too-deep", "unicode-byte-limit", "huge-integer",
])
def test_invalid_context_refused_before_direct_use_case_effects(tmp_path, monkeypatch, case):
    use_case = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    def forbidden(*args, **kwargs):
        pytest.fail("invalid context reached native, path, dialogue, or persistence effects")

    for name in ("Path", "canonical_intelligence_route", "run_directory_name",
                 "content_addressed_receipt_id", "persist_bout_run_folder"):
        monkeypatch.setattr(bout_module, name, forbidden)
    monkeypatch.setattr(bout_module.CharacterOperatorRegistry, "get_operator_package", forbidden)
    monkeypatch.setattr(use_case.synthesizer, "render_dialogue", forbidden)
    monkeypatch.setattr(use_case.valuator, "value_cochains", forbidden)
    before = sorted(tmp_path.rglob("*"))
    result = use_case.execute_bout(_request(_invalid_context(case)), output_dir=tmp_path / "output")
    assert result.is_err
    assert result.unwrap_err().code == "INVALID_FIXTURE_INPUT_CONTEXT"
    assert sorted(tmp_path.rglob("*")) == before


def test_detachment_limits_include_root_depth_and_exact_utf8_json_bytes():
    assert detach_fixture_input_context({}) == {}
    maximum = {"x": "a" * (262_144 - len('{"x":""}'.encode("utf-8")))}
    assert len(json.dumps(maximum, separators=(",", ":")).encode("utf-8")) == 262_144
    assert detach_fixture_input_context(maximum) == maximum
    with pytest.raises(FixtureInputContextError):
        detach_fixture_input_context({"x": maximum["x"] + "a"})
    assert detach_fixture_input_context(_nested(32)) == _nested(32)
    with pytest.raises(FixtureInputContextError):
        detach_fixture_input_context(_nested(33))
