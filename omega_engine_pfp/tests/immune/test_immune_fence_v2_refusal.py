"""Native fence preserves typed v2 refusals and rejects malformed failures."""
import pytest
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.infrastructure.immune_fence import ImmuneFenceRefusal, NativeImmuneFenceRenderer


class Host:
    def __init__(self, outcome):
        self.outcome = outcome

    def invoke_runtime(self, action, payload):
        return Ok({"schema_version": "v2", "action": action, "authority_effect": None, **self.outcome})


def test_v2_refusal_becomes_immune_fence_refusal():
    refusal = {"code": "IMMUNE_FENCE_ANCHOR_COUNT", "message": "expected 1 anchor, found 2", "locus": "immune_fence_render", "details": {}}
    with pytest.raises(ImmuneFenceRefusal) as error:
        NativeImmuneFenceRenderer(Host({"success": False, "result": None, "refusal": refusal})).render({"anchors": []})
    assert error.value.code == "IMMUNE_FENCE_ANCHOR_COUNT"
    assert str(error.value) == "IMMUNE_FENCE_ANCHOR_COUNT: expected 1 anchor, found 2"


def test_v1_error_string_still_refuses():
    with pytest.raises(ImmuneFenceRefusal) as error:
        NativeImmuneFenceRenderer(Host({"success": False, "error": "IMMUNE_FENCE_ANCHOR_COUNT: found 2"})).render({})
    assert error.value.code == "IMMUNE_FENCE_ANCHOR_COUNT"


@pytest.mark.parametrize("outcome", [{"success": False}, {"success": False, "refusal": {"code": None, "message": None}}])
def test_failure_without_valid_refusal_is_malformed(outcome):
    with pytest.raises(ImmuneFenceRefusal) as error:
        NativeImmuneFenceRenderer(Host(outcome)).render({})
    assert error.value.code == "IMMUNE_FENCE_OUTCOME_MALFORMED"
    assert "None" not in str(error.value)
