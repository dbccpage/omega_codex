"""Bounded failure presentation must retain the actual final refusal."""

from __future__ import annotations

import pytest

from omega_engine_governance.infrastructure.cicd_process_flow.review_contracts import (
    BoundedProcessResult,
)
from omega_engine_governance.infrastructure.cicd_process_flow.review_local_ci_receipt import (
    child_refusal,
)


@pytest.mark.parametrize("stream", ["stderr", "stdout"])
def test_long_diagnostic_keeps_prefix_and_final_required_refusal(stream):
    prefix = "advisory traceback: import failed\n"
    tail = "local_ci: REFUSED: REQUIRED_GATE_NONPASS: required gate rule_gate_v1 did not pass"
    diagnostic = prefix + "middle" * 2000 + tail
    values = {"stdout": "", "stderr": ""}
    values[stream] = diagnostic
    error = child_refusal("local_ci", BoundedProcessResult(returncode=2, **values))
    assert error is not None and error.code == "CHILD_EXIT_NONZERO"
    assert prefix in error.detail and tail in error.detail
    assert "[diagnostic middle omitted]" in error.detail
    assert len(error.detail) < 900


def test_short_failure_preserves_existing_text():
    error = child_refusal("local_ci", BoundedProcessResult(2, "", "failure"))
    assert error is not None
    assert error.detail == "local_ci exited 2: failure"


@pytest.mark.parametrize(
    ("result", "code"),
    [
        (BoundedProcessResult(2, "", "failure", timed_out=True), "CHILD_TIMEOUT"),
        (BoundedProcessResult(2, "", "failure", overflow_stream="stderr"), "CHILD_OUTPUT_OVERFLOW"),
    ],
)
def test_timeout_and_overflow_remain_refusals(result, code):
    error = child_refusal("local_ci", result)
    assert error is not None and error.code == code


def test_zero_exit_is_not_converted_to_failure_by_diagnostic_text():
    assert child_refusal("local_ci", BoundedProcessResult(0, "", "warning")) is None
