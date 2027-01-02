from __future__ import annotations

from omega_engine_governance.domain.swarm_control.epic_integration_id_map import (
    EpicIntegrationMapRegistry,
)


def test_epic_integration_map_registry_completeness() -> None:
    registry = EpicIntegrationMapRegistry.create_canonical_mapping_67_76()
    assert len(registry.obligations) == 10
    epic_ids = [o.epic_id for o in registry.obligations]
    assert epic_ids == list(range(67, 77))

    for obligation in registry.obligations:
        assert obligation.status == "AUTOMATED"
        assert obligation.bound_test_file.startswith("test_")

    assert len(registry.registry_digest) == 64
