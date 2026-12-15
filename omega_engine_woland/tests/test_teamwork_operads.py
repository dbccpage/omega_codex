"""Attached self-digestion operads reach only their named seats and leave old briefs unchanged."""

import hashlib
import json

import pytest

from omega_engine_woland.entrypoints import teamwork_cli
from omega_engine_woland.infrastructure.teamwork_retinue import load_retinue_plan
from omega_engine_woland.tests.test_teamwork import reply, start_teamwork
from omega_engine_woland.use_cases.teamwork import AttachedOperad, TeamworkBrief, drive_teamwork
from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn

GUIDANCE = "# Hand checks are not acceptance\n\nSay acceptance is unverified until the host check runs.\n"
OPERAD = AttachedOperad(skill_id="woland-hand-check", seats=("koroviev",),
    instruction_sha256=hashlib.sha256(GUIDANCE.encode("utf-8")).hexdigest(), guidance=GUIDANCE)


def test_a_brief_without_operads_keeps_its_original_bytes():
    assert "operads" not in TeamworkBrief(deliverable="x").model_dump(mode="json")
    assert "operads" in TeamworkBrief(deliverable="x", operads=(OPERAD,)).model_dump(mode="json")


def test_guidance_must_match_its_recorded_digest():
    with pytest.raises(ValueError, match="ATTACHED_OPERAD_DIGEST_MISMATCH"):
        AttachedOperad(skill_id="woland-x", seats=("koroviev",), instruction_sha256="0" * 64, guidance=GUIDANCE)


def test_only_named_seats_read_the_operad():
    prompts = {}

    def host(action):
        if action.communication == "pfp" and action.role_id not in prompts:
            prompts[action.role_id] = prepare_teamwork_turn(action).prompt.user
        return reply(action)

    brief = TeamworkBrief(deliverable="hello", response_profile="compact-v2", operads=(OPERAD,))
    drive_teamwork(start_teamwork("Write hello", run_id="operads", brief=brief, max_actions=64,
        retinue_plan=load_retinue_plan()), host)
    assert "Hand checks are not acceptance" in prompts["koroviev"]
    others = [role for role, text in prompts.items() if role != "koroviev"]
    assert others and all("Hand checks are not acceptance" not in prompts[role] for role in others)


def test_registry_loader_refuses_a_changed_instruction(tmp_path):
    (tmp_path / "omega_engine_operads").mkdir()
    instruction = tmp_path / "guide.md"
    instruction.write_text(GUIDANCE, encoding="utf-8", newline="\n")
    registry = tmp_path / "registry.json"
    entry = {"skill_id": "woland-hand-check", "seats": ["koroviev"], "instruction_path": "guide.md",
             "instruction_sha256": OPERAD.instruction_sha256}
    registry.write_text(json.dumps({"schema_version": "omega.woland.prompt-family-operads.v1",
        "families": {"woland-teamwork-v4": [entry]}}), encoding="utf-8")
    assert teamwork_cli._attached_operads(registry) == (OPERAD,)
    instruction.write_text(GUIDANCE + "edited\n", encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="ATTACHED_OPERAD_DIGEST_MISMATCH"):
        teamwork_cli._attached_operads(registry)
