"""Evaluator counts, immutable requests, replay, and typed boundary failures."""

import hashlib
import uuid
from dataclasses import replace

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine.moscow.operads.application.ddc_execution.meta_operad_engine import (
    MetaOperadEngineUseCase,
)
from omega_engine.moscow.operads.domain.ddc_execution.colour_signature import ColourSignature
from omega_engine.moscow.operads.domain.ddc_execution.evaluation_outcome import EvaluationOutcome
from omega_engine.moscow.operads.domain.ddc_execution.operad_operation import OperadOperation
from omega_engine.moscow.operads.domain.ddc_execution.permission_denied_error import PermissionDeniedError
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import digest
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_artifact_custody import (
    FileArtifactCustody,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_input_snapshots import (
    FileInputSnapshots,
)
from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
    DESCRIPTOR,
    SKILL,
    grant_for,
    new_trace,
    record,
    request,
)


class Registry:
    def resolve_operation(self, skill_id):
        return Ok(OperadOperation(SKILL, "Synthetic", ColourSignature(("Receipt",), "Diagram"), 1))

    def check_agent_license(self, agent_id, skill_id):
        if agent_id not in (None, "fixture"):
            return Err(PermissionDeniedError(agent_id, "Not licensed"))
        return Ok(None)


class Evaluator:
    def __init__(self, root, descriptor=DESCRIPTOR, effect=None):
        self.root = root
        self.descriptor = descriptor
        self.calls = 0
        self.descriptions = 0
        self.observed = []
        self.effect = effect

    def describe(self, skill_id):
        self.descriptions += 1
        return Ok(self.descriptor)

    def evaluate(self, skill_id, snapshots, output_hint=None, *, history=None):
        self.calls += 1
        self.observed.append((snapshots, history))
        if self.effect is not None:
            return self.effect(snapshots, history)
        body = b"output"
        (self.root / "output.txt").write_bytes(body)
        return Ok(EvaluationOutcome(2, 1, "output.txt", hashlib.sha256(body).hexdigest(), 0))


def setup_engine(root, *, descriptor=DESCRIPTOR, effect=None):
    store, trace_id = new_trace(root)
    evaluator = Evaluator(root, descriptor, effect)
    engine = MetaOperadEngineUseCase(
        registry=Registry(),
        traces=store,
        evaluator=evaluator,
        artifacts=FileArtifactCustody(root),
        inputs=FileInputSnapshots(root),
        clock=lambda: "2026-10-28T12:00:00+00:00",
    )
    return engine, evaluator, store, trace_id


def execute(engine, operation_id, inputs=("input",), **kwargs):
    return engine.execute_morphism(SKILL, inputs, "fixture", operation_id=operation_id, **kwargs)


def test_committed_retry_replays_original_result_without_evaluation(tmp_path):
    engine, evaluator, store, _ = setup_engine(tmp_path)
    first_id, second_id = str(uuid.uuid4()), str(uuid.uuid4())
    first = execute(engine, first_id).unwrap()
    assert execute(engine, second_id, ("second",)).is_ok
    retry = execute(engine, first_id).unwrap()
    assert retry == first
    assert retry.trace.total_runs == 1 and store.load_trace(SKILL).unwrap().total_runs == 2
    assert evaluator.calls == 2
    changed = execute(engine, first_id, ("changed",))
    assert changed.error.code == "OPERATION_ID_CONFLICT" and evaluator.calls == 2


def test_live_evaluator_requires_caller_id_and_licensed_agent(tmp_path):
    engine, evaluator, _, _ = setup_engine(tmp_path)
    assert execute(engine, None).error.code == "OPERATION_ID_REQUIRED"
    assert execute(engine, "not-a-uuid").is_err
    assert (
        engine.execute_morphism(SKILL, ["input"], operation_id=str(uuid.uuid4())).error.code
        == "PERMISSION_DENIED"
    )
    assert (
        engine.execute_morphism(
            SKILL, ["input"], "unlicensed", operation_id=str(uuid.uuid4())
        ).error.code
        == "PERMISSION_DENIED"
    )
    assert evaluator.calls == 0


def test_dry_run_does_not_describe_evaluator_or_touch_trace(tmp_path):
    engine, evaluator, store, _ = setup_engine(tmp_path)
    before = {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}
    engine.traces = None
    engine.inputs = None
    result = engine.execute_morphism(SKILL, [], dry_run=True)
    after = {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}
    assert result.unwrap().status == "DRY_RUN_PLAN"
    assert evaluator.calls == 0 and evaluator.descriptions == 0 and before == after


def test_known_refusal_persists_and_replays_without_evaluation(tmp_path):
    engine, evaluator, store, trace_id = setup_engine(
        tmp_path, effect=lambda *_: Err(TraceError("FIXTURE_REFUSED", "Observed failure"))
    )
    operation_id = str(uuid.uuid4())
    assert execute(engine, operation_id).error.code == "FIXTURE_REFUSED"
    assert execute(engine, operation_id).error.detail == "Observed failure"
    assert evaluator.calls == 1 and store.load_trace(SKILL).unwrap().total_runs == 0
    assert engine.status(SKILL, trace_id, operation_id, "fixture").unwrap().state == "REFUSED"


@pytest.mark.parametrize("message", ("\x00" * 2048, "\\" * 2048, '"\\\n' * 1024, "\n\t" * 1024))
def test_escaped_evaluator_refusal_is_terminal_and_replayable(tmp_path, message):
    engine, evaluator, store, trace_id = setup_engine(
        tmp_path, effect=lambda *_: Err(TraceError("KNOWN_REFUSAL", message))
    )
    operation_id = str(uuid.uuid4())
    first = execute(engine, operation_id)
    retried = execute(engine, operation_id)
    assert first.error.code == retried.error.code == "KNOWN_REFUSAL"
    assert first.error.detail == retried.error.detail
    assert message.startswith(first.error.detail)
    assert first.error.detail != message
    assert evaluator.calls == 1 and store.load_trace(SKILL).unwrap().total_runs == 0
    assert engine.status(SKILL, trace_id, operation_id, "fixture").unwrap().state == "REFUSED"


def test_status_retrieves_committed_result_without_old_dependencies(tmp_path):
    engine, evaluator, _, trace_id = setup_engine(
        tmp_path, descriptor=replace(DESCRIPTOR, input_kind="file")
    )
    (tmp_path / "input.txt").write_bytes(b"old input")
    operation_id = str(uuid.uuid4())
    outcome = execute(engine, operation_id, ("input.txt",)).unwrap()
    (tmp_path / "input.txt").unlink()
    (tmp_path / "output.txt").unlink()
    engine.evaluator = None
    engine.inputs = None
    engine.artifacts = None
    engine.registry.resolve_operation = None
    status = engine.status(SKILL, trace_id, operation_id, "fixture").unwrap()
    assert status.record == outcome.record and status.report == outcome.trace
    assert evaluator.calls == 1
    assert engine.status(SKILL, trace_id, operation_id, None).error.code == "PERMISSION_DENIED"


def test_evaluator_consumes_immutable_file_snapshot_even_if_file_changes(tmp_path):
    engine, evaluator, store, trace_id = setup_engine(
        tmp_path, descriptor=replace(DESCRIPTOR, input_kind="file")
    )
    path = tmp_path / "input.txt"
    path.write_bytes(b"before")
    reserve = store.reserve

    def mutate_after_snapshot(item):
        path.write_bytes(b"after")
        return reserve(item)

    store.reserve = mutate_after_snapshot
    operation_id = str(uuid.uuid4())
    assert execute(engine, operation_id, ("input.txt",)).is_ok
    snapshots, history = evaluator.observed[0]
    assert type(snapshots) is tuple and snapshots[0].content == b"before" and history is None
    assert execute(engine, operation_id, ("input.txt",)).error.code == "OPERATION_ID_CONFLICT"
    assert evaluator.calls == 1
    assert store.status(SKILL, trace_id, operation_id).unwrap().state == "COMMITTED"


def test_programmer_exception_leaves_unknown_and_never_evaluates_again(tmp_path):
    def defect(*_):
        raise RuntimeError("programmer defect")

    engine, evaluator, store, trace_id = setup_engine(tmp_path, effect=defect)
    operation_id = str(uuid.uuid4())
    with pytest.raises(RuntimeError, match="programmer defect"):
        execute(engine, operation_id)
    assert execute(engine, operation_id).error.code == "OUTCOME_UNKNOWN"
    assert (
        evaluator.calls == 1
        and store.status(SKILL, trace_id, operation_id).unwrap().state == "OUTCOME_UNKNOWN"
    )


@pytest.mark.parametrize(
    "phase", ("before_journal_publish", "journal_published", "journal_removed", "ack")
)
def test_persistence_failure_never_repeats_evaluation(tmp_path, phase):
    engine, evaluator, store, trace_id = setup_engine(tmp_path)

    def effect(snapshots, history):
        (tmp_path / "output.txt").write_bytes(b"output")

        def fail(selected):
            if selected == phase:
                raise OSError("injected append persistence failure")

        store.phase_hook = fail
        return Ok(EvaluationOutcome(2, 1, "output.txt", hashlib.sha256(b"output").hexdigest(), 0))

    evaluator.effect = effect
    operation_id = str(uuid.uuid4())
    result = execute(engine, operation_id)
    assert result.is_err
    assert result.error.code == (
        "TRACE_IO_ERROR" if phase == "before_journal_publish" else "TRACE_COMMIT_PENDING"
    )
    store.phase_hook = None
    retried = execute(engine, operation_id)
    if phase == "before_journal_publish":
        assert retried.error.code == "OUTCOME_UNKNOWN"
    else:
        assert retried.is_ok and retried.value.trace.total_runs == 1
    assert evaluator.calls == 1


def test_history_dependent_evaluation_uses_pin_and_refuses_intervening_run(tmp_path):
    descriptor = replace(DESCRIPTOR, history_mode="pinned")
    engine, evaluator, store, trace_id = setup_engine(tmp_path, descriptor=descriptor)
    original = store.status(SKILL).unwrap()
    operation_id = str(uuid.uuid4())
    assert execute(engine, operation_id).error.code == "TRACE_SNAPSHOT_REQUIRED"

    def effect(snapshots, history):
        assert history == original.report
        other = grant_for(store, request(trace_id, text="intervening"))
        assert store.append_run(other, record("intervening")).is_ok
        (tmp_path / "output.txt").write_bytes(b"output")
        return Ok(EvaluationOutcome(2, 1, "output.txt", hashlib.sha256(b"output").hexdigest(), 0))

    evaluator.effect = effect
    result = execute(engine, operation_id, expected_report_digest=original.report_digest)
    assert result.error.code == "STALE_TRACE_STATE"
    assert (
        execute(engine, operation_id, expected_report_digest=original.report_digest).error.code
        == "STALE_TRACE_STATE"
    )
    assert evaluator.calls == 1 and store.load_trace(SKILL).unwrap().total_runs == 1
    assert store.status(SKILL, trace_id, operation_id).unwrap().state == "REFUSED"


@pytest.mark.parametrize(
    "change",
    [
        dict(residual_before=float("nan")),
        dict(residual_after=-1),
        dict(residual_before=10**1000),
        dict(findings_count=True),
        dict(output_sha256="invalid"),
        dict(output_path="missing.txt"),
        dict(findings_count=1),
    ],
)
def test_invalid_observations_become_replayable_terminal_errors(tmp_path, change):
    valid = EvaluationOutcome(2, 1, "output.txt", hashlib.sha256(b"output").hexdigest(), 0)
    engine, evaluator, store, trace_id = setup_engine(
        tmp_path, effect=lambda *_: Ok(replace(valid, **change))
    )
    operation_id = str(uuid.uuid4())
    first = execute(engine, operation_id)
    retry = execute(engine, operation_id)
    assert first.is_err and retry.error.code == first.error.code and evaluator.calls == 1
    assert store.status(SKILL, trace_id, operation_id).unwrap().state == "REFUSED"
    assert store.load_trace(SKILL).unwrap().total_runs == 0


def test_logical_capacity_refuses_before_evaluator_entry(tmp_path):
    engine, evaluator, store, trace_id = setup_engine(tmp_path)
    for _ in range(32):
        reserved = store.reserve(request(trace_id))
        if reserved.is_err:
            assert reserved.error.code == "TRACE_CAPACITY"
            break
    assert execute(engine, str(uuid.uuid4())).error.code == "TRACE_CAPACITY"
    assert evaluator.calls == 0


@pytest.mark.parametrize(
    "label", ("../outside.txt", "input.txt:alternate", "input.txt.", "input.txt ", "input\x00.txt")
)
def test_file_snapshots_reject_path_aliases(tmp_path, label):
    result = FileInputSnapshots(tmp_path).prepare([label], replace(DESCRIPTOR, input_kind="file"))
    assert result.is_err and result.error.code == "TRACE_PATH_UNSAFE"


def test_source_and_descriptor_change_cannot_reuse_operation_id(tmp_path):
    engine, evaluator, _, _ = setup_engine(tmp_path)
    operation_id = str(uuid.uuid4())
    assert execute(engine, operation_id).is_ok
    evaluator.descriptor = replace(
        DESCRIPTOR, implementation_digest=digest(b"changed implementation")
    )
    assert execute(engine, operation_id).error.code == "OPERATION_ID_CONFLICT"
    evaluator.descriptor = replace(DESCRIPTOR, source_digest=digest(b"changed source"))
    assert execute(engine, operation_id).error.code == "TRACE_IDENTITY_MISMATCH"
    assert evaluator.calls == 1


@pytest.mark.parametrize(
    "descriptor",
    (replace(DESCRIPTOR, max_run_bytes=128), replace(DESCRIPTOR, max_output_path_bytes=4)),
)
def test_declared_output_and_run_bounds_fail_terminally(tmp_path, descriptor):
    engine, evaluator, store, trace_id = setup_engine(tmp_path, descriptor=descriptor)
    operation_id = str(uuid.uuid4())
    assert execute(engine, operation_id).error.code == "EVALUATOR_CONTRACT_VIOLATION"
    assert execute(engine, operation_id).error.code == "EVALUATOR_CONTRACT_VIOLATION"
    assert (
        evaluator.calls == 1
        and store.status(SKILL, trace_id, operation_id).unwrap().state == "REFUSED"
    )
