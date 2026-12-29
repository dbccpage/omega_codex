import json

from omega_engine.moscow.operads.infrastructure.ddc_execution.registry import FileOperadRegistry


def test_missing_canonical_registry_does_not_use_host_projection(tmp_path):
    host = tmp_path / ".agents" / "skill_operads"
    host.mkdir(parents=True)
    (host / "agent_capability_slices.json").write_text(
        json.dumps({"agents": {}}), encoding="utf-8"
    )
    registry = FileOperadRegistry(tmp_path)

    assert registry.directory == tmp_path / "omega_engine_operads/skill_operad/json"
    assert registry.check_agent_license(None, "example").is_err
