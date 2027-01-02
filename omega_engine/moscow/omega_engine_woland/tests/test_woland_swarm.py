"""Integration tests for omega_engine_woland package and end-to-end 7-act bout execution."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.domain.specialization import SwarmTypeV1
from omega_engine_woland.infrastructure.estates.null_estate import NullEstateAdapter
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import build_woland_spine
from omega_engine_woland.use_cases.bout_service import WolandSwarmService


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def test_service_without_native_execution_refuses_typed(tmp_path: Path) -> None:
    result = WolandSwarmService(repo_root=tmp_path, native_support=DefaultNativeOperationPort()).execute_bout(
        WolandBoutRequestV1(task_key="ws_no_factory", objective="no native execution")
    )
    assert result.unwrap_err().code == "WOLAND_NATIVE_EXECUTION_UNBOUND"


@pytest.mark.parametrize("max_rounds", [0, 11, True])
def test_bout_request_rejects_invalid_round_limits(max_rounds: object) -> None:
    with pytest.raises((TypeError, ValueError)):
        WolandBoutRequestV1(
            task_key="invalid_round_limit",
            objective="reject an invalid bound",
            max_rounds=max_rounds,  # type: ignore[arg-type]
        )


def test_woland_swarm_spine_swarm_type_port_disconnection(tmp_path: Path) -> None:
    # 1. Base open-topic spine licenses all ports
    open_spine = build_woland_spine(repo_root=tmp_path, swarm_type=SwarmTypeV1.OPEN_TOPIC)
    assert open_spine.swarm_type == SwarmTypeV1.OPEN_TOPIC
    assert not isinstance(open_spine.coda, NullEstateAdapter)
    assert not isinstance(open_spine.lggr, NullEstateAdapter)

    # 2. Software-dev narrows ports, disconnecting math ports (coda, lggr)
    dev_spine = build_woland_spine(repo_root=tmp_path, swarm_type=SwarmTypeV1.SOFTWARE_DEV)
    assert dev_spine.swarm_type == SwarmTypeV1.SOFTWARE_DEV
    assert isinstance(dev_spine.coda, NullEstateAdapter)
    assert isinstance(dev_spine.lggr, NullEstateAdapter)
    assert dev_spine.coda.probe(str(tmp_path)).connected is False
    assert dev_spine.lggr.probe(str(tmp_path)).connected is False
    # But non-math ports remain active
    assert not isinstance(dev_spine.immune, NullEstateAdapter)
    assert not isinstance(dev_spine.genealogy, NullEstateAdapter)




@pytest.mark.parametrize("injected", ["turn_executor", "candidate_checker"])
def test_spine_refuses_an_injected_python_bout_port(tmp_path: Path, injected: str) -> None:
    with pytest.raises(ValueError, match="^WOLAND_PYTHON_BOUT_RETIRED:"):
        build_woland_spine(repo_root=tmp_path, **{injected: object()})
