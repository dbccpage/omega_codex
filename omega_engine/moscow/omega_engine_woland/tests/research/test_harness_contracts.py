import json
from dataclasses import replace

import pytest

from omega_engine_epistemic_immune_system.use_cases.research_memory import (
    FailureObservationV1,
    failure_guidance,
)
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from omega_engine.moscow.operads.domain.autopoiesis.research import EvaluationReceiptV1, ExperimentSpecV1
from omega_engine_prompt_civilization.use_cases.research_selection import decide
from omega_engine_woland.infrastructure.research.harness_evaluator import parse_proposal
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.infrastructure.research.harness_tasks import (
    freeze_tasks,
    participant_task,
    judge,
)
from omega_engine_woland.infrastructure.research.reference_harness import SEARCH, CONTEXT, reference


def spec():
    return ExperimentSpecV1(
        "test-campaign",
        digest("source"),
        digest("checker"),
        digest("split"),
        "test-campaign",
        digest("configuration"),
    )


def receipt(s, c, phase, task, passed, cost=10):
    return EvaluationReceiptV1(
        s.experiment_id,
        s.source,
        c.candidate_id,
        c.parent,
        s.checker,
        s.split,
        s.inner_model,
        s.configuration,
        s.budget_id,
        f"{phase}/{task}/{c.candidate_id}",
        task,
        task,
        "discovery",
        0,
        digest("reply"),
        True,
        passed,
        "HOST_ACCEPTED" if passed else "TYPED_REFUSAL",
        cost,
        (digest("observed"),),
    )


def test_confirmation_and_family_regression_are_real_selection_gates():
    s = spec()
    parent = reference(s.source)
    child = replace(parent, parent=parent.candidate_id, mutation="edited")
    before = [
        receipt(s, parent, "selection", t, False) for t in ("repair", "certificate", "workflow")
    ]
    after = [receipt(s, child, "selection", t, True) for t in ("repair", "certificate", "workflow")]
    confirmation = [
        replace(
            r, occurrence=r.occurrence.replace("selection", "confirmation")
        )
        for r in before + after
    ]
    selected = decide(
        s, parent, child, tuple(before + after), tuple(confirmation), controls_pass=True
    )
    assert selected.selected == child.candidate_id
    assert (
        decide(s, parent, child, tuple(before + after), (), controls_pass=True).selected
        == parent.candidate_id
    )
    assert (
        decide(
            s, parent, child, tuple(before + after), tuple(confirmation), controls_pass=False
        ).selected
        == parent.candidate_id
    )
    with pytest.raises(ValueError, match="FRESH"):
        decide(s, parent, child, tuple(before + after), tuple(before + after), controls_pass=True)
    changed = [replace(r, split=digest("foreign")) for r in confirmation]
    with pytest.raises(ValueError, match="FOREIGN"):
        decide(s, parent, child, tuple(before + after), tuple(changed), controls_pass=True)
    # Two improvements cannot hide a regression in the third family.
    before[0] = replace(before[0], private_pass=True, status="HOST_ACCEPTED")
    after[0] = replace(after[0], private_pass=False, status="TYPED_REFUSAL")
    assert (
        decide(
            s, parent, child, tuple(before + after), tuple(confirmation), controls_pass=True
        ).selected
        == parent.candidate_id
    )


def test_candidate_allowlist_and_exact_types():
    candidate = reference(digest("source"))
    with pytest.raises(ValueError, match="SURFACE"):
        replace(
            candidate,
            files=tuple(sorted({**dict(candidate.files), "../checker.py": "pass"}.items())),
        )
    with pytest.raises(ValueError, match="BOOLEAN"):
        replace(receipt(spec(), candidate, "selection", "repair", False), private_pass=1)
    with pytest.raises(ValueError, match="CEILING"):
        replace(spec(), ceiling=True)
    with pytest.raises(ValueError, match="BUDGET"):
        replace(spec(), budget_id="reset")


def test_memory_uses_candidate_errors_and_benign_controls():
    good = FailureObservationV1("repair", "", digest("repro"), digest("control"), False, False)
    bad = replace(good, signature="TypeError", execution_error=True)
    assert not failure_guidance([bad] + [good] * 6, scope="repair")
    assert failure_guidance([bad] + [good] * 5, scope="repair") == ("TypeError",)
    assert not failure_guidance([bad], scope="unrelated")
    assert not failure_guidance([replace(bad, provider_failure=True)], scope="repair")
    assert not failure_guidance([replace(bad, benign_triggered=True)], scope="repair")
    assert (
        len(failure_guidance([replace(bad, signature=str(i)) for i in range(8)], scope="repair"))
        == 3
    )


def test_reference_policy_records_fork_and_preserves_evidence_references():
    # Only checked-in reference code is executed by this local unit test.
    search = {}
    context = {}
    exec(SEARCH, search)
    exec(CONTEXT, context)
    history = [
        {"strategy": a, "score": i / 5, "evidence": digest(i), "error": "", "code": "print('{}')"}
        for i, a in enumerate(search["ARMS"][:4])
    ]
    state = {
        "seed": 10,
        "root": digest("root"),
        "attempts": history,
        "task": {},
        "memory": [],
        "options": {"diversification": True, "compression": True, "diagnosis": True},
    }
    choice = search["choose"](state)
    assert choice["fork"] and choice["mode"] == "champion_fork"
    assert choice["strategy"] != history[-1]["strategy"]
    projected = json.loads(context["context"](state, choice))
    assert {state["root"], history[-1]["evidence"], history[-2]["evidence"]} <= set(
        projected["evidence_refs"]
    )
    assert len(projected["recent"]) == 2


def test_output_schema_and_diagnosis_are_checked():
    with pytest.raises(ValueError, match="ENVELOPE"):
        parse_proposal('{"code":"print(1)"}', diagnosis=True)
    with pytest.raises(ValueError, match="SUBSTANTIVE"):
        parse_proposal(
            json.dumps({"protocol": "SPK-001", "diagnosis": "fixed a type bug", "code": "pass"}),
            diagnosis=True,
        )
    body = {
        "protocol": "SPK-001",
        "diagnosis": "",
        "code": "import json\nprint(json.dumps({'accepted':True}))\n",
    }
    with pytest.raises(ValueError, match="DIAGNOSIS"):
        parse_proposal(json.dumps(body), diagnosis=True)


def test_partition_counts_and_answer_free_projection():
    tasks = freeze_tasks()
    assert len([t for t in tasks if t["panel"] == "selection"]) == 6
    transfer = [t for t in tasks if t["panel"] == "transfer"]
    assert len(transfer) == 20 and sum(t["family"] == "sql" for t in transfer) == 8
    assert not any(t["family"] == "sql" and t["panel"] != "transfer" for t in tasks)
    assert len({t["id"] for t in tasks}) == len(tasks)
    for task in tasks:
        public = json.dumps(participant_task(task))
        assert "test_databases" not in public and "expected_answer" not in public
        assert set(participant_task(task)) == {"id", "contract", "public_inputs"}
    task = next(t for t in tasks if t["kind"] == "exact_type")
    assert judge(task["kind"], {"value": True}, {"accepted": True})[0] is False
    assert judge(task["kind"], {"value": 4}, {"accepted": 1})[0] is False


def test_cas_tamper_and_occurrence_conflict_fail_closed(tmp_path):
    store = HarnessStore(tmp_path)
    key = store.record("occurrence", {"actual": "reply"})
    with pytest.raises(ValueError, match="CONFLICT"):
        store.record("occurrence", {"actual": "changed"})
    (tmp_path / "objects" / key).write_text("changed")
    with pytest.raises(ValueError, match="DIGEST"):
        list(store.events())
