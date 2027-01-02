"""Host validation of self-digestion candidates: replay over recorded host facts only."""

from __future__ import annotations

import json

import pytest

from omega_engine_woland.use_cases import self_digestion as sd

ROLES = frozenset({"koroviev", "bezdomny", "azazello", "host_acceptance"})


def _obs(role, *, blocked=False, failure=None, exit_status=None, findings=()):
    meta = {"role_id": role}
    if failure:
        meta["failure_code"] = failure
    check = {"exit_status": exit_status} if exit_status is not None else None
    return {"action_id": "a", "artifacts": {}, "blocked": blocked, "check": check, "content": "x",
            "findings": list(findings), "intelligence": None, "metadata": meta, "summary": "s", "worker": "w"}


def _bundle(root, name, observations, *, report=False):
    path = root / name
    path.mkdir()
    context = {"run_id": name.split("-")[0], "objective": "task " + name, "executor": "anthropic",
               "observations": observations}
    key = "source_history" if report else "retained_context"
    (path / "summary.json").write_text(json.dumps({key: context}), encoding="utf-8")
    return path


def _candidate(**overrides):
    raw = {"operad_id": "malformed-review-blocks", "kind": "anti_pattern", "seats": ["koroviev"],
           "detector": {"role": "koroviev", "finding_regex": "unverified"},
           "outcome": {"kind": "SEAT_BLOCKED"}, "evidence": ["a" * 32 + "#0"],
           **{name: "text" for name in sd._TEXT}}
    raw.update(overrides)
    return sd.parse_candidate(raw, ROLES)


@pytest.fixture
def corpus(tmp_path):
    a, b, c, d = "a" * 32, "b" * 32, "c" * 32, "d" * 32
    flagged = _obs("koroviev", findings=["Intake hand check (unverified): c4 is false"])
    _bundle(tmp_path, a + "-ddc_store-1", [flagged])
    _bundle(tmp_path, a + "-ddc_complete-2", [flagged, _obs("bezdomny", blocked=True, failure="EXECUTOR_FAILED")])
    _bundle(tmp_path, b + "-ddc_complete-3", [flagged, _obs("azazello", blocked=True)])
    _bundle(tmp_path, c + "-report", [_obs("koroviev", findings=["all claims hold"]),
                                     _obs("host_acceptance", exit_status=0)], report=True)
    _bundle(tmp_path, d + "-ddc_complete-4", [_obs("host_acceptance", exit_status=1)])
    return sd.load_corpus(tmp_path)


def test_corpus_keeps_one_bundle_per_run_and_reads_report_bundles(corpus):
    assert [run.run_id for run in corpus] == ["a" * 32, "b" * 32, "c" * 32, "d" * 32]
    assert corpus[0].bundle.endswith("ddc_complete-2")
    assert corpus[2].observations[1].check_exit == 0
    assert sd.outcome_base_rates(corpus)["SEAT_BLOCKED"] == 2


def test_admitted_only_with_two_runs_and_no_counterexample(corpus):
    verdict = sd.validate(_candidate(), corpus, ())
    assert (verdict.status, verdict.support_runs, verdict.fires_in) == ("ADMITTED", ("a" * 32, "b" * 32), 2)


def test_counterexample_rejects(corpus):
    candidate = _candidate(detector={"role": "koroviev", "finding_regex": "c4|claims"})
    verdict = sd.validate(candidate, corpus, ())
    assert verdict.status == "REJECTED" and verdict.counterexamples == ("c" * 32,)


def test_outcome_must_follow_the_trigger(corpus):
    # The failing check is the trigger itself; nothing after it, so it cannot predict itself.
    candidate = _candidate(detector={"check_failed": True}, outcome={"kind": "HOST_CHECK_FAILED"},
                           evidence=["d" * 32 + "#0"])
    assert sd.validate(candidate, corpus, ()).reason.startswith("OUTCOME_ABSENT_AT_EVIDENCE")


def test_evidence_must_resolve_and_match(corpus):
    assert sd.validate(_candidate(evidence=["e" * 32 + "#0"]), corpus, ()).reason.startswith("EVIDENCE_REF_UNKNOWN")
    assert sd.validate(_candidate(evidence=["c" * 32 + "#0"]), corpus, ()).reason.startswith("DETECTOR_MISSES_EVIDENCE")


def test_single_run_support_stays_candidate(corpus):
    candidate = _candidate(detector={"role": "koroviev", "finding_regex": "unverified"},
                           outcome={"kind": "FAILURE_CODE", "failure_code": "EXECUTOR_FAILED"})
    assert sd.validate(candidate, corpus, ()).status == "REJECTED"  # run b fires without that code
    candidate = _candidate(detector={"failure_code": "EXECUTOR_FAILED"}, outcome={"kind": "SEAT_BLOCKED"},
                           evidence=["a" * 32 + "#1"])
    assert sd.validate(candidate, corpus, ()).reason.startswith("OUTCOME_ABSENT_AT_EVIDENCE")


def test_duplicate_and_vacuous_are_rejected(corpus):
    first = _candidate()
    known = (("other-id", first.detector.to_dict(), first.outcome.to_dict()),)
    assert sd.validate(first, corpus, known).reason == "DUPLICATE: other-id"
    vacuous = _candidate(detector={"blocked": False})
    assert sd.validate(vacuous, corpus, ()).reason.startswith("VACUOUS")


@pytest.mark.parametrize("override", [
    {"seats": ["nobody"]}, {"kind": "skill"}, {"operad_id": "Bad_Id"}, {"detector": {"role": "koroviev"}},
    {"detector": {"finding_regex": "("}}, {"detector": {"blocked": 1}}, {"outcome": {"kind": "PASS"}},
    {"outcome": {"kind": "SEAT_BLOCKED", "failure_code": "X"}}, {"description": "x" * 111}, {"evidence": []},
])
def test_parse_refuses_malformed_candidates(override):
    with pytest.raises(ValueError):
        _candidate(**override)


def test_catalogue_entry_pins_the_witness_excerpt(corpus):
    candidate = _candidate()
    verdict = sd.validate(candidate, corpus, ())
    witness = sd.witness_record(candidate, verdict, corpus, model="m", pass_index=0)
    raw = (json.dumps(witness, indent=1, ensure_ascii=False) + "\n").encode("utf-8")
    entry = sd.catalogue_entry(candidate, verdict, skill_id="woland-x", witness=("w.json", raw),
        instruction=("omega_engine_operads/catalog/contracts/v1/instructions/woland-x.md", b"guidance"), corpus_runs=len(corpus), corpus_digest=sd.corpus_sha256(corpus), model="m")
    assert entry["lesson"]["evidence_excerpt"] in raw.decode("utf-8")
    assert entry["kind"] == "anti_pattern" and entry["witness"] == entry["lesson"]["evidence_excerpt"]
    from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import (
        canonical_bytes,
        parse_typed_capability,
    )
    assert parse_typed_capability(canonical_bytes(entry)).skill_id == "woland-x"


def test_families_pack_eligible_runs_by_executor_within_a_byte_budget(corpus):
    families = sd.families(corpus)
    assert [run.run_id for family in families for run in family] == [r.run_id for r in sorted(
        (r for r in corpus if r.has_signal), key=lambda r: (str(r.executor), r.objective, r.run_id))]
    assert all(len(family) == 1 for family in sd.families(corpus, max_bytes=1))


def test_stop_rule():
    assert sd.should_stop(0, 0) and not sd.should_stop(0, 2) and sd.should_stop(4, 3)
