"""Behavioral controls for applied learning and the sequential feedback loop."""

import hashlib
import json
import sys
import tempfile
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_episode_admission,
    digest_output,
    execute_host_action,
    read_intelligence,
    recheck,
    validate_artifacts,
)
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    advance_until,
    role_observation,
)
from omega_engine_woland.use_cases.teamwork import (
    IntelligenceRead,
    TeamworkObservation,
    next_action,
    observe,
)


@pytest.fixture(autouse=True)
def writable_storage_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def digest_file(path, *, errors=(), context=None):
    path.write_text(json.dumps({
        "receipt_id": "host-digestion", "timestamp_utc": "2026-10-11T18:00:00Z",
        "authority_effect": "None", "total_runs_examined": 1, "total_runs_archived": 0,
        "records": [], "blocked": [], "errors": list(errors), "warnings": [],
        **({"context": context} if context is not None else {}),
    }))


def hashes(*paths):
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def submit(run, **kwargs):
    action = next_action(run)
    result = role_observation(action, **kwargs)
    validate_artifacts(action, result)
    return observe(run, result)


def prepared(tmp_path, *, command=None, allowance=2, learn_after_run=True):
    source, artifact = tmp_path / "input.json", tmp_path / "lesson.txt"
    digest_file(source, errors=["original obstruction"])
    artifact.write_text("repaired")
    ordinal = len(list(tmp_path.glob("episodes-*.sqlite3")))
    run = create_teamwork_run("Repair original task", historical_v3=True, run_id=f"root-{ordinal}",
        intelligence=read_intelligence(source, initial_task_id="original"),
        checker_id="acceptance.v1", check_command=command or (sys.executable, "-c", "print('accepted')"),
        max_repairs=allowance, max_actions=128, learn_after_run=learn_after_run)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(
        run, tmp_path / f"episodes-{ordinal}.sqlite3")})
    run = advance_until(run, kind="build")
    run = submit(run, artifacts=hashes(artifact))
    run = advance_until(run, kind="recheck")
    assert next_action(run).kind == "recheck"
    return run, artifact


def store_before_learning(run, tmp_path):
    assert next_action(run).kind == "ddc_store"
    return observe(run, execute_host_action(run, next_action(run), output_dir=tmp_path / "native"))


def complete_learning(run, tmp_path):
    # The semantic feedback policy rechecks and digests even a no-change lesson.
    # Execute those host operations rather than assuming the old direct finish.
    for kind in ("recheck", "digest"):
        if next_action(run).kind == kind:
            result = execute_host_action(run, next_action(run), output_dir=tmp_path / "native")
            assert not result.blocked and not result.findings
            run = observe(run, result)
    if next_action(run).phase == "learning_review":
        run = submit(run)
    assert next_action(run).kind == "ddc_complete"
    return observe(run, execute_host_action(run, next_action(run), output_dir=tmp_path / "native"))


def finish_learning(run, tmp_path):
    run = store_before_learning(run, tmp_path)
    run = submit(run)
    return complete_learning(run, tmp_path)


def context(action, outputs=None):
    return {"initial_task_id": action.initial_task_id,
            "parent_source_id": action.intelligence.source_id,
            "checker_id": action.checker_id, "checked_artifacts": action.artifacts,
            "output_artifacts": outputs if outputs is not None else action.artifacts}


def ordinary_before_learning(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance

    artifact = tmp_path / "ordinary.txt"
    artifact.write_text("correct")
    command = (sys.executable, "-c",
        f"from pathlib import Path; raise SystemExit(Path({str(artifact)!r}).read_text() != 'correct')")
    # These tests isolate the retained v3 digestion path. Native v4 intake is
    # exercised separately below, and its intergate loop has dedicated controls.
    run = create_teamwork_run("Keep the ordinary original output correct", run_id="ordinary", historical_v3=True,
        acceptance_check=bind_acceptance("ordinary.v1", command), max_actions=128, max_repairs=3)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "ordinary.sqlite3")})
    run = advance_until(run, kind="build")
    run = submit(run, artifacts=hashes(artifact))
    run = advance_until(run, kind="recheck")
    run = observe(run, recheck(next_action(run), run=run))
    assert next_action(run).kind == "ddc_store"
    return run, artifact


def test_v4_native_intake_retains_actual_source_and_refuses_family_or_path_transplant(tmp_path):
    import os

    from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
        bind_acceptance,
        validate_ddc_context,
    )
    from omega_engine_woland.infrastructure.teamwork_native_gates import bind_native_gate_check

    run = create_teamwork_run("Retain stopped original scope", max_actions=5,
        acceptance_check=bind_acceptance("not-executed.v1", (sys.executable, "-c", "raise SystemExit(9)")),
        native_gate_check=bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
            receipt_directory=tmp_path / "native-gates"))
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    action = next_action(run)
    assert run.schema_version == "omega.woland.teamwork.v4" and action.kind == "ddc_store"
    stored = execute_host_action(run, action, output_dir=tmp_path / "native")
    assert stored.intelligence.source_locator == stored.ddc_program.run_path
    assert stored.intelligence.source_id == stored.ddc_program.source_id
    assert stored.intelligence.coverage_gaps == () and stored.intelligence.findings
    assert stored.ddc_program.binding.family_id == "woland-teamwork-v4"
    assert stored.ddc_program.host_observation is not None
    assert stored.ddc_program.host_observation.billing_status == "UNOBSERVED"
    assert stored.ddc_program.host_observation.provider_attempt_count == 0
    assert stored.ddc_program.host_observation.stopped_status == "partial"
    run = observe(run, stored)
    learn = next_action(run)
    assert validate_ddc_context(learn)["fresh_checker_required"] is True
    fabricated = learn.ddc_program.model_copy(update={"host_observation":
        learn.ddc_program.host_observation.model_copy(update={"provider_attempt_count": 1})})
    with pytest.raises(ValueError, match="DDC_HOST_OBSERVATION_MISMATCH"):
        validate_ddc_context(learn.model_copy(update={"ddc_program": fabricated}))
    foreign = learn.ddc_program.model_copy(update={"binding": learn.ddc_program.binding.model_copy(
        update={"family_id": "woland-teamwork-v3"})})
    with pytest.raises(ValueError, match="DDC_REUSE_PREMISES_MISMATCH"):
        validate_ddc_context(learn.model_copy(update={"ddc_program": foreign}))
    with pytest.raises(ValueError, match="DDC_REUSE_PREMISES_MISMATCH"):
        validate_ddc_context(learn.model_copy(update={"source_reads": (
            stored.intelligence.model_copy(update={"source_locator": str(tmp_path / "foreign")}),)}))


def test_ordinary_native_store_attaches_actual_intake_without_rebinding_history(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import validate_ddc_context

    run, artifact = ordinary_before_learning(tmp_path)
    original_observations, original_acceptance = run.observations, run.acceptance_check
    stored = execute_host_action(run, next_action(run), output_dir=tmp_path / "native")
    assert stored.intelligence is not None
    assert stored.intelligence.source_locator == stored.ddc_program.run_path
    assert stored.intelligence.source_id == stored.ddc_program.source_id
    assert stored.intelligence.parent_source_id is None
    assert stored.intelligence.coverage_gaps == ()
    assert getattr(stored.ddc_program, "learning_reply_binding", None) == {
        "consumed_ddc_root": stored.ddc_program.binding.semantic_ddc_root,
        "consumed_procedure_sha256": stored.ddc_program.procedure_sha256}
    summary = json.loads((Path(stored.ddc_program.run_path) / "summary.json").read_bytes())
    assert summary["open_obligations"] == []
    assert summary["reuse_obligations"] == ["Fresh host acceptance of the current candidate is required."]
    assert stored.intelligence.findings == ()
    run = observe(run, stored)
    assert run.intelligence is None and run.acceptance_check == original_acceptance
    assert run.observations[:-1] == original_observations
    action = next_action(run)
    assert action.kind == "learn" and action.initial_task_id == run.run_id
    assert action.artifacts == hashes(artifact)
    assert validate_ddc_context(action)["source_id"] == stored.intelligence.source_id
    assert validate_ddc_context(action)["fresh_checker_required"] is True
    for field, value in (("source_id", "sha256:" + "e" * 64),
                         ("source_locator", str(tmp_path / "unrelated-native-run"))):
        transplanted = action.source_reads[0].model_copy(update={field: value})
        borrowed = action.model_copy(update={"source_reads": (transplanted,)})
        with pytest.raises(ValueError, match="DDC_REUSE_PREMISES_MISMATCH"):
            validate_ddc_context(borrowed)


def test_native_intake_keeps_current_check_obligation_when_admission_is_missing(tmp_path):
    import sqlite3
    from contextlib import closing

    run, _ = ordinary_before_learning(tmp_path)
    with closing(sqlite3.connect(run.episode_binding["path"])) as ledger, ledger:
        ledger.execute("DELETE FROM episodes WHERE action_id = ?", (run.observations[-1].action_id,))
    stored = execute_host_action(run, next_action(run), output_dir=tmp_path / "native")
    summary = json.loads((Path(stored.ddc_program.run_path) / "summary.json").read_bytes())
    assert summary["open_obligations"] == ["Fresh host acceptance of the current candidate is required."]
    assert any("Fresh host acceptance" in finding for finding in stored.intelligence.findings)


def test_current_run_digest_reads_actual_admission_and_preserves_historical_findings(tmp_path):
    import sqlite3
    from contextlib import closing

    from omega_engine_woland.infrastructure.teamwork_intelligence_host import digest_current_run

    run, artifact = ordinary_before_learning(tmp_path)
    run = store_before_learning(run, tmp_path)
    root = next_action(run).intelligence
    assert root.findings == ()  # Verified current scope; future reuse still requires a new check.
    run = submit(run, metadata={"no_change_reason": "The original file remains correct"})
    assert next_action(run).kind == "recheck"
    run = observe(run, recheck(next_action(run), run=run))
    action = next_action(run)
    assert action.kind == "digest"
    result = digest_current_run(run, action, output_dir=tmp_path / "native")
    assert result.findings == result.intelligence.coverage_gaps == ()
    report = json.loads(Path(result.intelligence.source_locator).read_bytes())
    assert report["context"]["source_reads"][0]["findings"] == list(root.findings)
    assert report["context"]["admitted_check"]["source_id"] == run.acceptance_check.source_id
    assert result.intelligence.parent_source_id == root.source_id
    assert report["context"]["checked_artifacts"] == hashes(artifact)
    completed = complete_learning(observe(run, result), tmp_path)
    from omega_engine_woland.infrastructure.teamwork_cleanup_host import _readback

    assert completed.work_status == "completed" and _readback(completed) == hashes(artifact)
    # A retained PASS-shaped observation without its continuing admission is unavailable.
    with closing(sqlite3.connect(run.episode_binding["path"])) as ledger, ledger:
        ledger.execute("DELETE FROM episodes WHERE action_id = ?", (run.observations[-1].action_id,))
    with pytest.raises(ValueError, match="DIGESTION_EPISODE_MISMATCH"):
        digest_current_run(run, action, output_dir=tmp_path / "unadmitted")
    assert not (tmp_path / "unadmitted").exists()


def test_rejected_ddc_consumption_finishes_native_failure_without_false_completion(tmp_path):
    from omega_engine_woland.use_cases.teamwork_pfp import (
        check_teamwork_reply,
        prepare_teamwork_turn,
    )

    run, _ = ordinary_before_learning(tmp_path)
    run = store_before_learning(run, tmp_path)
    action = next_action(run)
    turn = prepare_teamwork_turn(action)
    answer = {"summary": "Synthetic wrong procedure reference", "findings": [], "lessons": [],
        "no_change_reason": "Synthetic negative control", "consumed_ddc_root": action.ddc_program.binding.semantic_ddc_root,
        "consumed_procedure_sha256": action.plan_sha256}
    raw = json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode()
    rejected = check_teamwork_reply(action, turn, raw, worker="synthetic local fixture")
    assert rejected.blocked and rejected.metadata["failure_code"] == "DDC_CONSUMPTION_MISMATCH"
    run = observe(run, rejected)
    assert next_action(run).kind == "digest" and run.work_status == "blocked"
    run = observe(run, execute_host_action(run, next_action(run), output_dir=tmp_path / "native"))
    assert next_action(run).kind == "ddc_complete"
    run = complete_learning(run, tmp_path)
    assert run.work_status == "blocked" and "bezdomny" in run.retinue_coverage["missing"]
    assert next_action(run) is None
    assert run.observations[-1].ddc_program is not None
    assert run.observations[-3].metadata["pfp"]["raw_reply_sha256"] == hashlib.sha256(raw).hexdigest()


def test_candidate_without_application_cannot_reach_recheck(tmp_path):
    source = tmp_path / "source.json"
    digest_file(source, errors=["fix this"])
    run = create_teamwork_run("Original", historical_v3=True, intelligence=read_intelligence(source, initial_task_id="original"),
                         checker_id="check", check_command=("check",))
    run = advance_until(run, kind="build")
    with pytest.raises(ValueError, match="APPLICATION_REQUIRED"):
        submit(run, content="Proposed repair only")


def test_real_recheck_and_wrong_lesson_return_to_same_task(tmp_path):
    run, original = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    child, report = tmp_path / "digester-lesson.txt", tmp_path / "report.json"
    child.write_text("archive means closed")
    action = next_action(run)
    digest_file(report, errors=["Wrong lesson: archive is not closure"],
                context=context(action, hashes(original, child)))
    run = observe(run, digest_output(action, report))
    assert next_action(run).kind == "repair"
    assert next_action(run).initial_task_id == "original"
    assert next_action(run).intelligence.parent_source_id == run.intelligence.source_id
    child.write_text("Recheck the original task; archive is not closure")
    run = submit(run, artifacts=hashes(original, child))
    run = advance_until(run, kind="recheck")
    run = observe(run, recheck(next_action(run), run=run))
    action = next_action(run)
    report = tmp_path / "final-report.json"
    digest_file(report, context=context(action))
    run = observe(run, digest_output(action, report))
    run = finish_learning(run, tmp_path)
    assert run.work_status == "completed"
    assert run.evidence_verdict == "OPEN_RESIDUAL"
    assert next(item.check for item in reversed(run.observations) if item.check).artifacts == hashes(original, child)


@pytest.mark.parametrize("field,value", [("initial_task_id", "other"), ("source_id", "stale"),
    ("checker_id", "other-checker"), ("command", ("other",))])
def test_transplanted_check_refused(tmp_path, field, value):
    run, _ = prepared(tmp_path)
    result = recheck(next_action(run), run=run)
    forged = result.model_copy(update={"check": result.check.model_copy(update={field: value})})
    with pytest.raises(ValueError, match="CHECK_BINDING_MISMATCH"):
        observe(run, forged)


def test_changed_artifact_or_source_cannot_reuse_check(tmp_path):
    run, artifact = prepared(tmp_path)
    action = next_action(run)
    artifact.write_text("regressed")
    with pytest.raises(ValueError, match="ARTIFACT_CHANGED"):
        recheck(action, run=run)
    artifact.write_text("repaired")
    run = observe(run, recheck(action, run=run))
    action = next_action(run)
    report = tmp_path / "report.json"
    digest_file(report, context=context(action))
    artifact.write_text("regressed after check")
    with pytest.raises(ValueError, match="ARTIFACT_CHANGED"):
        digest_output(action, report)


def test_nonzero_and_missing_checker_keep_work_open(tmp_path):
    run, _ = prepared(tmp_path, command=(sys.executable, "-c", "raise SystemExit(1)"))
    result = recheck(next_action(run), run=run)
    assert result.check.exit_status == 1
    assert next_action(observe(run, result)).kind == "repair"
    run, _ = prepared(tmp_path, command=(str(tmp_path / "missing-executable"),))
    assert observe(run, recheck(next_action(run), run=run)).work_status == "blocked"


def test_source_mutation_wrong_context_and_mutation_during_check_refused(tmp_path):
    run, artifact = prepared(tmp_path)
    action = next_action(run)
    source = tmp_path / "input.json"
    saved = source.read_bytes()
    digest_file(source, errors=["changed evidence"])
    with pytest.raises(ValueError, match="SOURCE_CHANGED"):
        recheck(action, run=run)
    source.write_bytes(saved)
    run = observe(run, recheck(action, run=run))
    action = next_action(run)
    report = tmp_path / "wrong-context.json"
    wrong = context(action)
    wrong["initial_task_id"] = "other task"
    digest_file(report, context=wrong)
    with pytest.raises(ValueError, match="DIGESTION_CONTEXT_MISMATCH"):
        digest_output(action, report)
    command = (sys.executable, "-c", f"from pathlib import Path; Path({str(artifact)!r}).write_text('mutation')")
    run, _ = prepared(tmp_path, command=command)
    observed = recheck(next_action(run), run=run)
    assert observed.blocked and "ARTIFACT_CHANGED" in observed.summary


def test_incomplete_intake_and_unchecked_descendant_cannot_close(tmp_path):
    source = IntelligenceRead(initial_task_id="root", source_id="source", source_locator="missing",
                              coverage_gaps=("unreadable",))
    run = create_teamwork_run("Original", historical_v3=True, intelligence=source, checker_id="check", check_command=("check",))
    assert run.work_status == "blocked"
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    action = next_action(run)
    child, report = tmp_path / "unreviewed-child.txt", tmp_path / "report.json"
    child.write_text("candidate only")
    digest_file(report, context=context(action, hashes(artifact, child)))
    with pytest.raises(ValueError, match="UNCHECKED_DESCENDANT"):
        digest_output(action, report)


def test_exhaustion_is_partial_and_repair_cannot_drop_child(tmp_path):
    run, artifact = prepared(tmp_path, allowance=0,
        command=(sys.executable, "-c", "raise SystemExit(1)"))
    assert observe(run, recheck(next_action(run), run=run)).work_status == "partial"
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    child, report = tmp_path / "child.txt", tmp_path / "report.json"
    child.write_text("wrong")
    action = next_action(run)
    digest_file(report, errors=["wrong"], context=context(action, hashes(artifact, child)))
    run = observe(run, digest_output(action, report))
    with pytest.raises(ValueError, match="APPLICATION_REQUIRED"):
        submit(run, artifacts=hashes(artifact))


def test_ancestor_source_mutation_after_child_intake_invalidates_reuse(tmp_path):
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    action = next_action(run)
    report = tmp_path / "child-report.json"
    digest_file(report, errors=["new lesson"], context=context(action))
    run = observe(run, digest_output(action, report))
    assert len(next_action(run).source_reads) == 2
    digest_file(tmp_path / "input.json", errors=["root evidence changed"])
    with pytest.raises(ValueError, match="SOURCE_CHANGED"):
        submit(run, artifacts=hashes(artifact))


def test_new_extractor_interpretation_refuses_reuse_of_identical_source_bytes(tmp_path, monkeypatch):
    from types import SimpleNamespace

    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host

    run, artifact = prepared(tmp_path)
    original_bytes = (tmp_path / "input.json").read_bytes()
    monkeypatch.setattr(host, "read_run_findings", lambda _path, **_kwargs: SimpleNamespace(
        findings=["original obstruction", "Newly understood descendant defect"],
        coverage_gaps=[], parse_residuals=[]))
    with pytest.raises(ValueError, match="SOURCE_INTERPRETATION_CHANGED"):
        recheck(next_action(run), run=run)
    assert (tmp_path / "input.json").read_bytes() == original_bytes
    assert artifact.read_text() == "repaired"


def test_cli_runs_frozen_host_check_and_actual_final_digest(tmp_path, capsys):
    from omega_engine_woland.entrypoints.teamwork_cli import main
    source, artifact = tmp_path / "input.json", tmp_path / "lesson.txt"
    state, result_file, reply_file = tmp_path / "state.json", tmp_path / "result.json", tmp_path / "reply.json"
    digest_file(source, errors=["repair original"])
    assert main(["start", "--state", str(state), "--source", str(source),
        "--historical-v3",
        "--initial-task-id", "original", "--objective", "repair original", "--checker-id", "acceptance.v1",
        "--max-actions", "128",
        "--check-command", sys.executable, "-c", "print('accepted')"]) == 0
    artifact.write_text("applied")
    from omega_engine_woland.use_cases.teamwork import TeamworkRun
    from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn

    assert main(["check", "--state", str(state)]) == 0
    submitted_roles = []
    while True:
        run = TeamworkRun.model_validate_json(state.read_text())
        action = next_action(run)
        if action.kind == "recheck":
            break
        submitted_roles.append(action.role_id)
        result = TeamworkObservation(action_id=action.action_id, worker="IDE session",
            summary="Applied actual repair" if not run.observations else "Reviewed current bytes",
            artifacts=hashes(artifact))
        result_file.write_text(result.model_dump_json())
        fields = prepare_teamwork_turn(action).prompt.response_schema["properties"]
        answer = "Proposed repair" if action.kind == "build" else {"summary": "Reviewed current bytes", "findings": []}
        reply_file.write_text(json.dumps({
            **{key: fields[key]["const"] for key in ("task_id", "attempt_id", "input_sha256")},
            "answer": answer,
        }))
        options = ["--host-result", str(result_file)] if action.kind == "build" else []
        assert main(["submit", "--state", str(state), "--raw-reply", str(reply_file), *options]) == 0
    assert len(submitted_roles) == 20
    assert main(["submit", "--state", str(state), "--result", str(result_file)]) == 2
    assert main(["recheck", "--state", str(state)]) == 0
    run = TeamworkRun.model_validate_json(state.read_text())
    report = tmp_path / "final.json"
    digest_file(report, context=context(next_action(run)))
    assert main(["digest", "--state", str(state), "--source", str(report)]) == 0
    assert main(["ddc-store", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0
    action = next_action(TeamworkRun.model_validate_json(state.read_text()))
    assert action.role_id == "bezdomny" and action.kind == "learn"
    turn = prepare_teamwork_turn(action)
    reply_file.write_text(json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": {
            "summary": "Retained the actual scoped check and digestion observations", "findings": [],
            "lessons": ["A roster alone is not observed participation."],
            "no_change_reason": "Existing guidance already covers this fixture.",
            "consumed_ddc_root": action.ddc_program.binding.semantic_ddc_root,
            "consumed_procedure_sha256": action.ddc_program.procedure_sha256}}))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply_file)]) == 0
    assert main(["recheck", "--state", str(state)]) == 0
    assert main(["digest", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0
    action = next_action(TeamworkRun.model_validate_json(state.read_bytes()))
    assert action.phase == "learning_review"
    turn = prepare_teamwork_turn(action)
    reply_file.write_text(json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": {
            "summary": "Reviewed the actual fixture learning and digestion", "findings": []}}))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply_file)]) == 0
    assert main(["ddc-complete", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0
    assert TeamworkRun.model_validate_json(state.read_text()).work_status == "completed"
    before = state.read_bytes()
    assert main(["submit", "--state", str(state), "--result", str(result_file)]) == 2
    assert state.read_bytes() == before


def test_new_digestion_run_learns_only_after_original_recheck_and_digest(tmp_path):
    run, _ = prepared(tmp_path, learn_after_run=True)
    run = observe(run, recheck(next_action(run), run=run))
    report = tmp_path / "final-report.json"
    digest_file(report, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), report))
    run = store_before_learning(run, tmp_path)
    assert next_action(run).kind == "learn"
    run = submit(run, metadata={"no_change_reason": "The existing owner already covers this repair."})
    run = complete_learning(run, tmp_path)
    assert run.work_status == "completed"


def test_applied_post_run_learning_requires_fresh_check_and_digest(tmp_path):
    artifact = tmp_path / "lesson.txt"
    command = (sys.executable, "-c",
        f"from pathlib import Path; raise SystemExit(Path({str(artifact)!r}).read_text() != 'repaired')")
    run, artifact = prepared(tmp_path, command=command, learn_after_run=True)
    run = observe(run, recheck(next_action(run), run=run))
    report = tmp_path / "before-learning.json"
    digest_file(report, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), report))
    run = store_before_learning(run, tmp_path)
    assert next_action(run).kind == "learn"
    artifact.write_text("regression introduced while applying learning")
    run = submit(run, artifacts=hashes(artifact), metadata={"changed_paths": [str(artifact)]})
    assert next_action(run).kind == "recheck"
    assert next_action(run).initial_task_id == "original"
    run = observe(run, recheck(next_action(run), run=run))
    assert next_action(run).kind == "repair"
    artifact.write_text("repaired")
    run = submit(run, artifacts=hashes(artifact))
    run = advance_until(run, kind="recheck")
    run = observe(run, recheck(next_action(run), run=run))
    repaired = tmp_path / "after-repair.json"
    digest_file(repaired, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), repaired))
    run = complete_learning(run, tmp_path)
    assert run.work_status == "completed"
    assert sum(item.metadata.get("role_id") == "bezdomny" for item in run.observations) == 1
    assert next(item.check for item in reversed(run.observations) if item.check).artifacts == hashes(artifact)


def test_benign_learning_edit_is_rechecked_without_recursive_learning(tmp_path):
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    report = tmp_path / "before-learning.json"
    digest_file(report, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), report))
    run = store_before_learning(run, tmp_path)
    child = tmp_path / "reusable-rule.txt"
    child.write_text("Check outputs again after applying a lesson.")
    run = submit(run, artifacts=hashes(artifact, child), metadata={"changed_paths": [str(child)]})
    run = observe(run, recheck(next_action(run), run=run))
    final = tmp_path / "after-learning.json"
    digest_file(final, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), final))
    run = complete_learning(run, tmp_path)
    assert run.work_status == "completed"
    assert run.evidence_verdict == "OPEN_RESIDUAL"
    assert next(item.check for item in reversed(run.observations) if item.check).artifacts == hashes(artifact, child)


@pytest.mark.parametrize("malformed", [[], {"context": []}, {"context": {"output_artifacts": {"bad": 4}}}])
def test_malformed_digestion_output_refuses_cleanly(tmp_path, malformed):
    run, _ = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    report = tmp_path / "malformed.json"
    report.write_text(json.dumps(malformed))
    with pytest.raises(ValueError, match="DIGESTION_CONTEXT_MISMATCH"):
        digest_output(next_action(run), report)


def test_malformed_descendant_hash_refused(tmp_path):
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    action = next_action(run)
    report = tmp_path / "bad-hash.json"
    digest_file(report, errors=["child"], context=context(action, {str(artifact): 12}))
    with pytest.raises(ValueError, match="ARTIFACT_HASHES_INVALID"):
        digest_output(action, report)
