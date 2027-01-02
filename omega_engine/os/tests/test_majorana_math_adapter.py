"""Refusal and evidence-custody checks for the canonical native math seam."""

from unittest.mock import Mock

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.majorana_math import (
    NativeMathRefusal,
    call_native,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal


def test_native_math_success_preserves_full_outcome_and_exact_payload():
    host = Mock(spec=RustSymbolGameHost)
    outcome = {
        "success": True,
        "action": "math_rational_matrix",
        "result": {"value": "1/3"},
        "schema": "native-test-receipt",
        "evidence": {"request_digest": "abc123"},
    }
    host.invoke_runtime.return_value = Ok(outcome)
    payload = {"operation": "determinant", "matrix": {"rows": 1, "cols": 1, "data": [["1/3"]]}}
    result = call_native("math_rational_matrix", payload, host=host)
    assert result == {"value": "1/3"}
    assert result.outcome == outcome
    assert result.outcome["evidence"] == {"request_digest": "abc123"}
    with pytest.raises(TypeError):
        result.outcome["schema"] = "changed"
    host.invoke_runtime.assert_called_once_with("math_rational_matrix", payload)


def test_native_transport_refusal_keeps_its_code_and_original_evidence():
    host = Mock(spec=RustSymbolGameHost)
    refusal = Refusal(
        "HOST_TIMEOUT", "native process exceeded deadline", details=(("seconds", "300"),)
    )
    host.invoke_runtime.return_value = Err(refusal)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_gf2_matrix", {"operation": "rank"}, host=host)
    assert caught.value.code == "HOST_TIMEOUT"
    assert caught.value.outcome is refusal
    assert "deadline" in str(caught.value)
    host.invoke_runtime.assert_called_once()


def test_native_mathematical_refusal_keeps_full_native_outcome():
    host = Mock(spec=RustSymbolGameHost)
    outcome = {
        "success": False,
        "error": {"code": "INVALID_MATRIX"},
        "result": None,
        "action": "math_rational_matrix",
    }
    host.invoke_runtime.return_value = Ok(outcome)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_rational_matrix", {}, host=host)
    assert caught.value.code == "NATIVE_MATH_REFUSED"
    assert caught.value.outcome == outcome
    assert "INVALID_MATRIX" in str(caught.value)


@pytest.mark.parametrize("result", [None, [], 1, True, "1/3"])
def test_native_math_refuses_non_object_results(result):
    host = Mock(spec=RustSymbolGameHost)
    outcome = {"success": True, "result": result}
    host.invoke_runtime.return_value = Ok(outcome)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_rational_matrix", {}, host=host)
    assert caught.value.code == "NATIVE_MATH_RESULT_SHAPE"
    assert caught.value.outcome == outcome
