"""Finite native consumers: explicit carriers, independent replay, no fallback."""
from fractions import Fraction as Q
import os
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.coda_adapter import CodaEvaluationAdapter
from omega_engine_woland.infrastructure.estates.coda_lggr import CodaPortAdapter, LggrPortAdapter


def binding(task="one"):
    return dict(source_id="public:" + task, candidate_id="candidate:" + task,
                question="Measure this explicit finite carrier: " + task,
                operation_id="woland.finite-carrier.v1", checker_id="independent-rational-replay.v1")


def test_native_required_missing_host_never_calls_reference(monkeypatch):
    monkeypatch.setenv("OMEGA_SYMBOL_GAME_HOST", str(Path(".scratch/no-such-native-owner.exe").absolute()))
    monkeypatch.setattr(CodaEvaluationAdapter, "_certified_phi1", lambda *args: pytest.fail("reference fallback"))
    result = CodaPortAdapter().evaluate("one", [Q(1)], [[Q(1)]], [], binding=binding())
    assert result.is_err
    assert CodaPortAdapter().evaluate("one", [Q(1)], binding=binding()).is_err


def test_explicit_reference_uses_separately_verified_oracle(monkeypatch):
    """Reference is the separately verified native oracle; it is not Python Phi1."""
    from omega_engine_woland.tests.test_coda_native_subprocess import _MockedL1Host, _solve_ok, _verify_ok
    monkeypatch.delenv("OMEGA_CODA_BIN", raising=False)
    oracle = _MockedL1Host(_solve_ok(["1"], ["0"], "0"), _verify_ok("0"))
    result = CodaPortAdapter(adapter=CodaEvaluationAdapter(mode="reference", l1_host=oracle)).evaluate(
        "reference", [Q(1)], [[Q(1)]], [])
    assert result.is_ok and result.value.phi1 == 0
    assert [name for name, _ in oracle.calls] == ["exact_solve_l1_primal_dual", "verify_l1_certificate"]


@pytest.mark.parametrize("x,d0,d1,grade", [
    (["1"], [["1"]], [], "ExactRepair"),
    (["1"], [["0"]], [], "CoherentResidual"),
    (["1"], [["0"]], [["1"]], "NonclosedDefect"),
])
def test_actual_native_coda_distinguishes_finite_grades(x, d0, d1, grade):
    result = CodaPortAdapter().evaluate("one", list(map(Q, x)),
        [[Q(c) for c in row] for row in d0], [[Q(c) for c in row] for row in d1], binding=binding())
    assert result.is_ok, result.error if result.is_err else None
    assert result.value.grade == grade
    assert result.value.native_evidence["binding"] == binding()


def carrier(twist="0"):
    return {"vertices": ["a", "b"], "edges": [["a", "b"], ["b", "a"]],
            "matrices": [[["1", twist], ["0", "1"]], [["1", "0"], ["0", "1"]]],
            "cycle": [0, 1], "edge_threshold": "1", "cycle_threshold": "0"}


def test_actual_native_lggr_uses_matrices_not_supplied_green_flags():
    port = LggrPortAdapter()
    good = port.evaluate({"invented": 0}, 0, carrier=carrier(), binding=binding())
    bad = port.evaluate({"invented": 1}, 1, carrier=carrier("1"), binding=binding("two"))
    assert good.is_ok and bad.is_ok
    assert good.value.gluing_defect_delta == 0
    assert bad.value.gluing_defect_delta == -1
    assert not good.value.detector_adequacy_certified
    assert bad.value.native_evidence["binding"] == binding("two")
    assert port.evaluate({"invented": 1}, 1).is_err


def test_bad_dimensions_refuse_before_native_success():
    assert CodaPortAdapter().evaluate("one", [Q(1)], [[Q(1)], [Q(2)]], [], binding=binding()).is_err
    bad = carrier()
    bad["matrices"][0] = [["1"]]
    assert LggrPortAdapter().evaluate({}, 0, carrier=bad, binding=binding()).is_err


def test_transplanted_and_forged_primal_dual_are_refused():
    from copy import deepcopy
    from omega_engine_operations.domain.rop.result import Ok
    original = CodaPortAdapter().evaluate("one", [Q(1)], [[Q(0)]], [], binding=binding()).unwrap()
    wire = original.native_evidence["response"]

    class RetainedHost:
        def __init__(self, response):
            self.response = response
        def invoke_runtime_with_file(self, *args, **kwargs):
            return Ok({"success": True, "result": {"refusal": None, "outcome": self.response}})

    transplanted = CodaPortAdapter(host=RetainedHost(wire)).evaluate(
        "two", [Q(1)], [[Q(0)]], [], binding=binding("two"))
    assert transplanted.is_err and "BINDING_MISMATCH" in transplanted.error.message
    forged = deepcopy(wire)
    forged["dual_witness"] = ["0"]
    result = CodaPortAdapter(host=RetainedHost(forged)).evaluate(
        "one", [Q(1)], [[Q(0)]], [], binding=binding())
    assert result.is_err and "WITNESS_INVALID" in result.error.message
