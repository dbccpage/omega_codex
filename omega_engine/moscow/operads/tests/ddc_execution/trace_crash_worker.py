"""Abrupt-exit subprocess used at exact persistence barriers."""

import os
import sys
from pathlib import Path
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage
from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
    SKILL,
    SIGNATURE,
    SOURCE,
    grant_for,
    record,
    request,
)

root, action, phase, trace_id, operation_id, *extra = sys.argv[1:]
store = FileTraceStorage(Path(root))


def stop_at(name):
    if name == phase:
        os._exit(73)


if action in ("append", "refusal"):
    grant = grant_for(store, request(trace_id, operation_id=operation_id))
    store.phase_hook = stop_at
    result = (
        store.append_run(grant, record())
        if action == "append"
        else store.record_refusal(grant, TraceError("FIXTURE_REFUSED", "known refusal"))
    )
else:
    store.phase_hook = stop_at
    if action == "reserve":
        result = store.reserve(request(trace_id, operation_id=operation_id))
    elif action == "initialize":
        result = store.initialize_trace(SKILL, trace_id)
    elif action == "adopt":
        result = store.adopt_trace(SKILL, SIGNATURE, SOURCE, extra[0])
    else:
        result = store.recover(SKILL)
print(repr(result))
raise SystemExit(0 if result.is_ok else 1)
