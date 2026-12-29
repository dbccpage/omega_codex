"""PFP operad declarations must preserve ordered host/model boundaries."""

import pytest

from omega_engine.moscow.operads.application.pfp_staged_operad import (
    StagedOperadProfile,
    staged_host_step,
    staged_inventory,
    validate_stages,
)


PROFILE = StagedOperadProfile(11, frozenset({1, 5, 7, 8, 9, 10}), "pfp-staged.0.3")


def test_subset_inventory_preserves_stage_order_and_host_bindings():
    inventory = staged_inventory((1, 2, 5), profile=PROFILE)
    skill = inventory.skills[0]
    assert [op.op_id for op in skill.ops] == [
        "pfp.staged.stage-1.v1", "pfp.staged.stage-2.v1", "pfp.staged.stage-5.v1"
    ]
    assert [op.inputs for op in skill.ops] == [
        ("State.StageFrame0",), ("State.StageFrame1",), ("State.StageFrame2",)
    ]
    assert [op.binding.kind for op in skill.ops] == ["host", "pfp_turn", "host"]


@pytest.mark.parametrize("stages", [(), (2,), (1, True), (1, 1), (1, 12)])
def test_invalid_stage_subsets_refuse(stages):
    with pytest.raises(ValueError):
        validate_stages(stages, profile=PROFILE)


def test_host_step_refuses_model_stages_and_out_of_bounds_frames():
    with pytest.raises(ValueError, match="PFP_HOST_STAGE_REQUIRED"):
        staged_host_step(2, 1, profile=PROFILE, controller_bound=True)
    with pytest.raises(ValueError, match="PFP_STAGE_FRAME_OUT_OF_RANGE"):
        staged_host_step(1, 12, profile=PROFILE, controller_bound=True)
