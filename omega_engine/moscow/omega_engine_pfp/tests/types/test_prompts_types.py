"""Typed-contract tests for the PFP prompts folder.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest
import yaml
from pydantic import ValidationError

from omega_engine_pfp.domain.rewriting import prompt_containment as C

_here = Path(__file__).resolve()
ROOT = _here.parents[2] / "infrastructure" / "yaml"

CATALOG = yaml.safe_load((ROOT / "prompts/schemas/template_schema_containment.yaml").read_text("utf-8"))
H = "d" * 64


def _node(cardinality=1, children=(), kind="decompose") -> dict:
    return {
        "mutation_kind": kind,
        "prompt_ref": "p",
        "cardinality": cardinality,
        "children": list(children),
        "authority_effect": "None",
    }


def test_containment_yaml_example_validates():
    node = C.ExpansionNode.model_validate(CATALOG["example"], strict=False)
    assert node.cardinality == 3
    assert [m.value for m in C.MutationKind] == CATALOG["mutation_kinds"]
    assert [s.value for s in C.PipelineStage] == CATALOG["pipeline_order"]
    assert C.MAX_DEPTH == CATALOG["max_depth"]


def _chain(depth: int) -> dict:
    node = _node()
    for _ in range(depth):
        node = _node(cardinality=node["cardinality"] + 1, children=[node])
    return node


def test_depth_bound():
    assert C.ExpansionNode.model_validate(_chain(5), strict=False).depth() == 5
    with pytest.raises(ValidationError, match="max_depth"):
        C.ExpansionNode.model_validate(_chain(6), strict=False)


@pytest.mark.parametrize(
    "data",
    [
        _node(cardinality=2),
        _node(cardinality=1, children=[_node()]),
        _node(cardinality=True),
        _node(kind="invented"),
        {**_node(), "authority_effect": "Grant"},
        {**_node(), "prompt_ref": ""},
    ],
)
def test_malformed_node_rejected(data):
    with pytest.raises(ValidationError):
        C.ExpansionNode.model_validate(data, strict=False)
