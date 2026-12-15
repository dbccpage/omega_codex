"""Typed refusals of the pinned native graph functional transport.

Counterexamples from the study (``adapters/native_functional.py`` at
``30609de2c``):

* a native refusal (exit 2, ``{"status": "REFUSE", "reason": ...}``) became
  ``NativeFunctionalUnavailable("native graph evaluator refused")`` and the
  evaluator's reason was dropped.

The subprocess is replaced by a transport double; no native binary runs here.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from fractions import Fraction

import pytest

from omega_engine_woland.infrastructure.providers.adapters import native_functional as nf

VERTICES = ["a", "b", "c"]
EDGES = [("a", "b", 1), ("b", "c", 1), ("a", "c", 1)]
ALL_CLAIMS = {("a", "b"): 1, ("b", "c"): 1, ("a", "c"): Fraction(2)}


@pytest.fixture
def pinned(monkeypatch: pytest.MonkeyPatch, tmp_path):
    binary = tmp_path / "solve_graph_phi1.bin"
    binary.write_bytes(b"transport double; never executed")
    monkeypatch.setenv("OMEGA_FUNCTIONAL_GRAPH_BIN", str(binary))
    monkeypatch.setenv("OMEGA_FUNCTIONAL_GRAPH_SHA256", hashlib.sha256(binary.read_bytes()).hexdigest())
    calls: list[dict] = []

    def reply(returncode: int, stdout: str, stderr: str = ""):
        def run(argv, **kwargs):
            calls.append(json.loads(kwargs["input"]))
            return subprocess.CompletedProcess(argv, returncode, stdout, stderr)

        monkeypatch.setattr(nf.subprocess, "run", run)
        return calls

    return reply


@pytest.mark.parametrize("missing", [("a", "b"), ("b", "c"), ("a", "c")])
def test_an_unasserted_edge_carries_the_declared_zero_claim(pinned, missing) -> None:
    """The L1 game's stated convention: an edge a proposer does not assert has claim 0."""
    result = {"phi1": "0", "gauge": {"a": "0", "b": "0", "c": "0"}, "forests_checked": 3}
    calls = pinned(0, json.dumps({"status": "PASS", "result": result}))
    claims = {edge: value for edge, value in ALL_CLAIMS.items() if edge != missing}
    nf.compute_graph_phi1(VERTICES, EDGES, claims)
    sent = {(edge["u"], edge["v"]): edge["claim"] for edge in calls[0]["edges"]}
    assert sent[missing] == "0"


def test_a_claim_on_an_undeclared_edge_is_refused(pinned) -> None:
    calls = pinned(0, json.dumps({"status": "PASS", "result": {}}))
    claims = dict(ALL_CLAIMS)
    claims[("c", "d")] = 1
    with pytest.raises(nf.NativeFunctionalInputRefused):
        nf.compute_graph_phi1(VERTICES, EDGES, claims)
    assert calls == []


def test_an_explicit_zero_claim_is_sent_as_asserted(pinned) -> None:
    result = {"phi1": "0", "gauge": {"a": "0", "b": "0", "c": "0"}, "forests_checked": 3}
    calls = pinned(0, json.dumps({"status": "PASS", "result": result}))
    claims = {("a", "b"): 0, ("b", "c"): 0, ("a", "c"): 0}
    value, gauge = nf.compute_graph_phi1(VERTICES, EDGES, claims)
    assert value == 0 and gauge == {"a": 0, "b": 0, "c": 0}
    assert [edge["claim"] for edge in calls[0]["edges"]] == ["0", "0", "0"]


@pytest.mark.parametrize(
    ("returncode", "stdout"),
    [
        (2, json.dumps({"status": "REFUSE", "reason": "forest budget exceeded"})),
        (0, json.dumps({"status": "REFUSE", "reason": "forest budget exceeded"})),
    ],
)
def test_a_native_refusal_keeps_its_reason(pinned, returncode, stdout) -> None:
    pinned(returncode, stdout, "trace line")
    with pytest.raises(nf.NativeFunctionalRefusal) as caught:
        nf.compute_graph_phi1(VERTICES, EDGES, ALL_CLAIMS)
    refusal = caught.value
    assert refusal.code == "NATIVE_FUNCTIONAL_REFUSAL"
    assert refusal.reason == "forest budget exceeded"
    assert refusal.returncode == returncode
    assert "forest budget exceeded" in str(refusal)
    assert refusal.stderr == "trace line"
    assert not isinstance(refusal, nf.NativeFunctionalUnavailable)


def test_a_nonzero_exit_without_an_envelope_keeps_the_raw_output(pinned) -> None:
    pinned(101, "thread 'main' panicked", "stack")
    with pytest.raises(nf.NativeFunctionalRefusal) as caught:
        nf.compute_graph_phi1(VERTICES, EDGES, ALL_CLAIMS)
    assert caught.value.returncode == 101
    assert caught.value.stdout == "thread 'main' panicked"
    assert "exit status 101" in caught.value.reason


def test_a_nonzero_exit_with_a_pass_envelope_is_not_a_result(pinned) -> None:
    result = {"phi1": "0", "gauge": {"a": "0", "b": "0", "c": "0"}, "forests_checked": 3}
    pinned(2, json.dumps({"status": "PASS", "result": result}))
    with pytest.raises(nf.NativeFunctionalRefusal):
        nf.compute_graph_phi1(VERTICES, EDGES, ALL_CLAIMS)


@pytest.mark.parametrize("bad", [0.5, True, "1"])
def test_float_bool_and_string_claims_are_refused(pinned, bad) -> None:
    pinned(0, "{}")
    claims = dict(ALL_CLAIMS)
    claims[("a", "b")] = bad
    with pytest.raises(TypeError):
        nf.compute_graph_phi1(VERTICES, EDGES, claims)
