"""Bounded preparation at the real PFP boundary; old captures stay immutable."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.native_gate_check import native_digest
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.use_cases.teamwork import TeamworkAction, TeamworkBrief
from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn


FIXTURE = Path(__file__).parent / "fixtures/teamwork/compact_v003_long_ddc.json"
FIXTURE_SHA = "79f3fcf5371d97d11aaf1f0cf11586d2bee7ed5a3b544f1805f2b8f9ec06500c"


def retained_action():
    raw = FIXTURE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FIXTURE_SHA
    return TeamworkAction.model_validate(json.loads(raw)["action"])


def bounded(action):
    brief = TeamworkBrief.model_validate({**action.brief.model_dump(mode="python"),
                                        "context_profile": "bounded-v1"})
    return action.model_copy(update={"brief": brief})


def packet(turn):
    return {"system": turn.prompt.system, "user": turn.prompt.user,
            "response_schema": turn.prompt.response_schema, "binding": turn.binding}


def packet_size(turn):
    return len(json.dumps(packet(turn), sort_keys=True, separators=(",", ":"),
                          ensure_ascii=False, allow_nan=False).encode("utf-8"))


def context(turn):
    return json.loads(turn.prompt.user)["input"]["context"]


def test_learning_context_view_is_bounded_and_retains_original_bindings():
    original = retained_action()
    before = original.model_dump_json()
    old = prepare_teamwork_turn(original, observe=False)
    action = bounded(original)
    turn = prepare_teamwork_turn(action, observe=False)
    assert packet_size(old) > 65536
    assert packet_size(turn) <= 65536
    public = context(turn)
    full = context(old)
    assert public["context_profile"] == "omega.woland.context.bounded.v1"
    assert public["candidate"] == full["candidate"]
    assert public["findings"] == full["findings"]
    for key in ("constraints", "acceptance", "deliverable", "skills", "anti_skills"):
        assert public["brief"][key] == full["brief"][key]
    for key in ("checker_id", "check_command", "check_source_id", "check_source_paths",
                "evaluations_used", "evaluation_limit"):
        assert public[key] == full[key]
    assert public["ddc_program"]["learning_reply_binding"] == original.ddc_program.learning_reply_binding
    assert public["ddc_program"]["binding"] == original.ddc_program.binding.model_dump(mode="json")
    assert public["ddc_program"]["certificate_text_included"] is False
    assert json.loads(turn.prompt.user)["answer_schema"] == json.loads(old.prompt.user)["answer_schema"]
    assert json.loads(turn.prompt.user)["input"]["prompt"] == json.loads(old.prompt.user)["input"]["prompt"]
    assert original.model_dump_json() == before
    assert FIXTURE_SHA == hashlib.sha256(FIXTURE.read_bytes()).hexdigest()


def test_referenced_historical_text_is_bound_not_silently_dropped():
    original = retained_action()
    rows = deepcopy(original.role_contributions)
    rows[0]["summary"] = "Earlier observation λ " * 8000
    action = bounded(original.model_copy(update={"role_contributions": rows}))
    before = action.model_dump_json()
    turn = prepare_teamwork_turn(action, observe=False)
    public = context(turn)
    first = public["role_contributions"][0]
    assert first["summary_reference"]["sha256"] == hashlib.sha256(rows[0]["summary"].encode()).hexdigest()
    assert first["summary_reference"]["utf8_bytes"] == len(rows[0]["summary"].encode())
    assert len(first["summary"].encode()) <= 768
    assert packet_size(turn) <= 65536
    changed = deepcopy(rows)
    changed[0]["summary"] += " changed after the visible prefix"
    other = prepare_teamwork_turn(action.model_copy(update={"role_contributions": changed}), observe=False)
    assert other.binding["input_sha256"] != turn.binding["input_sha256"]
    assert action.model_dump_json() == before


def test_current_requirements_and_findings_are_never_clipped_to_fit():
    action = bounded(retained_action())
    action = action.model_copy(update={"findings": ("required unresolved finding " * 5000,)})
    with pytest.raises(ValueError, match="PFP_CONTEXT_BUDGET_EXCEEDED"):
        prepare_teamwork_turn(action, observe=False)


def test_fresh_factory_defaults_to_bounded_but_explicit_legacy_is_preserved():
    fresh = create_teamwork_run("A bounded task", acceptance_check=fixture_acceptance())
    assert fresh.brief.context_profile == "bounded-v1"
    old = create_teamwork_run("A retained policy", acceptance_check=fixture_acceptance(),
        brief=TeamworkBrief(context_profile="legacy-v1"))
    assert old.brief.context_profile == "legacy-v1"
    assert "context_profile" not in old.brief.model_dump(mode="json")
    assert "context_profile" not in retained_action().brief.model_dump(mode="json")


def test_legacy_prompt_and_reply_binding_remain_byte_exact():
    retained = json.loads(FIXTURE.read_bytes())
    turn = prepare_teamwork_turn(retained_action(), observe=False)
    expected = retained["expected_v1"]
    assert turn.binding == expected["binding"]
    assert hashlib.sha256(turn.prompt.system.encode()).hexdigest() == expected["system_sha256"]
    assert hashlib.sha256(turn.prompt.user.encode()).hexdigest() == expected["user_sha256"]
    assert native_digest(turn.prompt.response_schema) == expected["response_schema_sha256"]


def test_known_legacy_operation_sources_replay_but_unknown_or_new_profile_do_not():
    from omega_engine_woland.infrastructure.operad_binding import operation_binding
    original = retained_action()
    binding = operation_binding(original.role_id, "0.6.0")
    binding["source_sha256"] = {
        "omega_engine_woland/use_cases/teamwork_pfp.py": "4b4aa24f17aafd68a33c0d12315556d3c7fb168cf1444185f96641969b4e018a",
        "omega_engine_woland/infrastructure/operad_binding.py": "e7cef6b2e3c4df86dc7c2a449c90f54e8b9857ff2263e5f183bddcd7f07be13a"}
    action = original.model_copy(update={"operation_binding": binding, "operation_required": True})
    assert prepare_teamwork_turn(action, observe=False).binding
    unknown = deepcopy(binding)
    unknown["source_sha256"]["omega_engine_woland/use_cases/teamwork_pfp.py"] = "a" * 64
    with pytest.raises(ValueError, match="OPERATION_SOURCE_CHANGED"):
        prepare_teamwork_turn(action.model_copy(update={"operation_binding": unknown}), observe=False)
    with pytest.raises(ValueError, match="OPERATION_SOURCE_CHANGED"):
        prepare_teamwork_turn(bounded(action), observe=False)
    mixed = operation_binding(original.role_id, "0.6.0")
    mixed["source_sha256"]["omega_engine_woland/infrastructure/operad_binding.py"] = binding["source_sha256"][
        "omega_engine_woland/infrastructure/operad_binding.py"]
    with pytest.raises(ValueError, match="OPERATION_SOURCE_CHANGED"):
        prepare_teamwork_turn(bounded(original.model_copy(update={"operation_binding": mixed})), observe=False)


def test_bounded_view_preserves_guidance_after_the_duplicate_brief():
    action = bounded(retained_action())
    action = action.model_copy(update={"instructions": action.instructions + "\nDENY_EXTERNAL_PROVIDER: keep this suffix."})
    assert "DENY_EXTERNAL_PROVIDER: keep this suffix." in prepare_teamwork_turn(action, observe=False).prompt.system


def test_cli_uses_new_default_and_records_explicit_legacy(tmp_path, capsys):
    import sys
    from omega_engine_woland.entrypoints.teamwork_cli import main
    checker = tmp_path / "original_check.py"
    checker.write_text("raise SystemExit(0)\n", encoding="utf-8")
    for profile in (None, "legacy-v1"):
        state = tmp_path / ((profile or "default") + ".json")
        args = ["start", "--objective", "Keep the original task", "--state", str(state),
            "--checker-id", "projection.original.v1", "--checker-source", str(checker),
            "--forge-organization", "off", "--density-dimension", "28"]
        if profile:
            args += ["--context-profile", profile]
        assert main([*args, "--check-command", sys.executable, str(checker)]) == 0
        capsys.readouterr()
        brief = json.loads(state.read_bytes())["brief"]
        assert brief.get("context_profile", "legacy-v1") == (profile or "bounded-v1")
