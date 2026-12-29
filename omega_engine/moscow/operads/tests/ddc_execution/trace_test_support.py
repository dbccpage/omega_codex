"""Synthetic trace fixtures; never touches repository evidence."""

import hashlib
import uuid
from pathlib import Path
from omega_engine.moscow.operads.domain.ddc_execution.artifact_output import ArtifactOutput
from omega_engine.moscow.operads.domain.ddc_execution.evaluator_descriptor import EvaluatorDescriptor
from omega_engine.moscow.operads.domain.ddc_execution.execution_run_record import ExecutionRunRecord
from omega_engine.moscow.operads.domain.ddc_execution.input_snapshot import InputSnapshot
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import digest
from omega_engine.moscow.operads.domain.ddc_execution.trace_request import TraceRequest
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_trace_registration import (
    FileTraceRegistration,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage

SKILL = "trace-fixture"
SIGNATURE = "(Receipt) -> Diagram"
SOURCE = digest(b"synthetic-skill")
DESCRIPTOR = EvaluatorDescriptor(digest(b"evaluator"), digest(b"configuration"), SOURCE)


def layout(root: Path, *, legacy: bool = False):
    for host in (".agents", ".claude", ".codex"):
        (root / host / "skills" / SKILL).mkdir(parents=True)
    (root / "omega_engine_operads" / "registry").mkdir(parents=True)
    registration = FileTraceRegistration(root)
    assert registration.establish_cutover({SKILL: SOURCE} if legacy else {}).is_ok
    return FileTraceStorage(root)


def new_trace(root: Path):
    store = layout(root)
    created = store.register_trace(SKILL, SIGNATURE, SOURCE)
    assert created.is_ok, created
    assert store.initialize_trace(SKILL, created.value).is_ok
    return store, created.value


def request(
    trace_id: str,
    *,
    operation_id: str | None = None,
    descriptor=DESCRIPTOR,
    expected=None,
    text="input",
):
    return TraceRequest(
        trace_id,
        operation_id or str(uuid.uuid4()),
        SKILL,
        "fixture",
        SIGNATURE,
        descriptor,
        (InputSnapshot(text, text.encode()),),
        None,
        expected,
    )


def record(text="input", timestamp="2026-10-28T12:00:00+00:00"):
    return ExecutionRunRecord(
        timestamp,
        SKILL,
        ("Receipt",),
        "Diagram",
        (text,),
        ArtifactOutput("output.txt", hashlib.sha256(b"output").hexdigest()),
        2.0,
        1.0,
        -1.0,
        True,
        0,
    )


def grant_for(store, item):
    reserved = store.reserve(item)
    assert reserved.is_ok, reserved
    grant = reserved.value.grant
    assert grant is not None
    assert grant.consume().is_ok
    return grant
