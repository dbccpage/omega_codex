import pytest

from omega_engine_prompt_civilization.use_cases.genealogy import LineageEdgeV1, RelationshipType
from omega_engine_prompt_civilization.use_cases.immunity import _extract_inheritance_edges


@pytest.mark.parametrize("edge", [("p", "c"), ["p", "c"]])
def test_bare_edge_is_refused(edge):
    with pytest.raises(ValueError, match="^CAUSAL_WITNESS_REQUIRED:"):
        _extract_inheritance_edges([edge])


def test_witnessed_edge_is_extracted():
    edge = LineageEdgeV1(
        parent_id="p", child_id="c", relationship=RelationshipType.DIRECT_MUTATION,
        witness_receipt={"receipt_id": "test:p->c"},
    )
    assert _extract_inheritance_edges([edge]) == [("p", "c")]
