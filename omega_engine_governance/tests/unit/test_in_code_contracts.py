"""Unit tests for Python in-code contract engine.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest
from pydantic import ValidationError

from omega_engine_governance.contracts.in_code_contracts import (
    ContractViolationError,
    InCodeContractEnvelope,
    StrictContractModel,
    ViolationKind,
    ensure,
    require,
)


class SamplePacket(StrictContractModel):
    packet_id: str
    cycle: int
    score: float


@require(lambda a, b: b != 0, "denominator cannot be zero", "urn:omega:math:safe_div")
@ensure(lambda result: result >= 0, "result must be non-negative", "urn:omega:math:safe_div")
def safe_divide_positive(a: int, b: int) -> int:
    return a // b


def test_in_code_precondition_success():
    assert safe_divide_positive(10, 2) == 5


def test_in_code_precondition_failure():
    with pytest.raises(ContractViolationError) as exc_info:
        safe_divide_positive(10, 0)
    err = exc_info.value
    assert err.kind == ViolationKind.PRECONDITION
    assert "denominator cannot be zero" in str(err)
    assert err.contract_id == "urn:omega:math:safe_div"
    assert err.context["b"] == 0


def test_in_code_postcondition_failure():
    with pytest.raises(ContractViolationError) as exc_info:
        safe_divide_positive(-10, 2)
    err = exc_info.value
    assert err.kind == ViolationKind.POSTCONDITION
    assert "result must be non-negative" in str(err)


def test_strict_contract_model():
    packet = SamplePacket(packet_id="urn:omega:pkt:1", cycle=10, score=0.95)
    assert packet.cycle == 10

    # Extra fields are strictly forbidden
    with pytest.raises(ValidationError):
        SamplePacket(packet_id="urn:omega:pkt:1", cycle=10, score=0.95, extra_field="forbidden")

    # Dynamic JSON schema draft 2020-12 emitted without static YAML file
    schema = SamplePacket.export_json_schema()
    assert "properties" in schema
    assert "packet_id" in schema["properties"]


def test_python_type_state_progression():
    raw = InCodeContractEnvelope.create("urn:omega:pkt:data", 42)

    # Verification passes
    verified = raw.verify(lambda val: val > 0, "value must be positive")
    admitted = verified.admit()
    assert admitted.unwrap() == 42


def test_python_type_state_failure():
    raw = InCodeContractEnvelope.create("urn:omega:pkt:data", -10)
    with pytest.raises(ContractViolationError) as exc_info:
        raw.verify(lambda val: val > 0, "value must be positive")
    assert exc_info.value.kind == ViolationKind.TYPE_STATE
