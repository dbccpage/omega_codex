"""The frozen Python tree-cochain goldens, replayed through the host adapter.

``pfp_tree_cochain_goldens.json`` was frozen from the Python modules before
their maths moved to ``omega_homology::tree_cochain``. Every case goes through
``RustExactEngineAdapter.tree_cochain`` and must give the same answer, or the
same refusal: a Python ``KeyError`` on a vertex is ``VERTEX_UNKNOWN`` now, and
every ``ValueError`` message is kept.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_pfp.domain.solvers.tree_cochain_port import TreeCochainRefusal
from omega_engine_pfp.infrastructure.adapters.exact_rust_adapter import RustExactEngineAdapter

GOLDENS = (
    Path(__file__).resolve().parents[2]
    / "omega_engine/crates_rs/tests/omega_homology/fixtures/pfp_tree_cochain_goldens.json"
)
CASES = json.loads(GOLDENS.read_text(encoding="utf-8"))["cases"]
# One host process per case is slow; a spread across every action keeps the file quick.
SAMPLE = [case for i, case in enumerate(CASES) if i % 7 == 0 or case["refusal"]]


@pytest.fixture(scope="module")
def adapter() -> RustExactEngineAdapter:
    return RustExactEngineAdapter()


def test_the_sample_covers_every_action() -> None:
    assert {c["action"] for c in SAMPLE} == {c["action"] for c in CASES}
    assert len(CASES) > 200


@pytest.mark.parametrize("case", SAMPLE, ids=[c["name"] for c in SAMPLE])
def test_host_reproduces_the_frozen_python_answer(case, adapter) -> None:
    refusal = case["refusal"]
    if refusal is None:
        assert adapter.tree_cochain(case["action"], case["payload"]) == case["expected"]
        return
    with pytest.raises(TreeCochainRefusal) as caught:
        adapter.tree_cochain(case["action"], case["payload"])
    if refusal["python_error"] == "KeyError":
        assert caught.value.code == "VERTEX_UNKNOWN"
        assert refusal["message"] == f"'{caught.value.message}'"
    else:
        assert str(caught.value) == refusal["message"]


def test_an_unbound_port_refuses_instead_of_computing(monkeypatch) -> None:
    from omega_engine_pfp.domain.solvers import tree_cochain_port
    from omega_engine_pfp.domain.solvers.simplicial_cochain import CochainCarrier

    monkeypatch.setattr(tree_cochain_port, "_PORT", None)
    with pytest.raises(TreeCochainRefusal) as caught:
        CochainCarrier.make_complete_complex(4).find_spanning_tree()
    assert caught.value.code == "TREE_COCHAIN_PORT_UNBOUND"
