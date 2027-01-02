"""The retired WAS shadow adapter must refuse, typed; its models stay validated.

Dispatch and replay evaluated LicensedTerm values from the retired Python
higher-operad kernel. Both now return RUNTIME_RETIRED without evaluating. The
kernel-free HostCapability model keeps its own boundary checks.

AuthorityEffect: None.
"""

import pytest

from omega_engine_operations.domain.rop.result import Err, Refusal
from omega_engine_operating_system.adapters.oeop_shadow import (
    HostCapability,
    WasShadowHostAdapter,
)

LOCUS = "omega_engine_operating_system.adapters.oeop_shadow"


def _capability() -> HostCapability:
    return HostCapability(capability_id="cap_read", resource_kind="memory")


def _assert_runtime_retired(result) -> None:
    assert isinstance(result, Err)
    assert result.is_err and not result.is_ok
    refusal = result.unwrap_err()
    assert type(refusal) is Refusal
    assert refusal.code == "RUNTIME_RETIRED"
    assert refusal.locus == LOCUS
    assert "omega_engine/crates_rs/omega_operad_theory" in refusal.message
    with pytest.raises(ValueError):
        result.unwrap()


def test_dispatch_refuses_as_runtime_retired_without_evaluating() -> None:
    adapter = WasShadowHostAdapter()
    _assert_runtime_retired(adapter.dispatch(object(), _capability(), {"x": 1}))


def test_replay_verify_refuses_as_runtime_retired() -> None:
    adapter = WasShadowHostAdapter()
    _assert_runtime_retired(adapter.replay_verify(object(), object(), _capability()))


def test_write_capabilities_are_still_refused_not_evaluated() -> None:
    adapter = WasShadowHostAdapter()
    write_capability = HostCapability(
        capability_id="cap_write",
        resource_kind="memory",
        read_only=False,
    )
    _assert_runtime_retired(adapter.dispatch(object(), write_capability))


def test_host_capability_stays_a_plain_type() -> None:
    assert HostCapability.__bases__ == (object,)


def test_host_capability_keeps_its_boundary_checks() -> None:
    with pytest.raises(ValueError, match="finite"):
        HostCapability(capability_id="cap_inf", resource_kind="memory", timeout_seconds=float("inf"))
    with pytest.raises(ValueError, match="finite"):
        HostCapability(capability_id="cap_bool", resource_kind="memory", timeout_seconds=True)
    with pytest.raises(ValueError, match="boolean"):
        HostCapability(capability_id="cap_type", resource_kind="memory", read_only=1)  # type: ignore[arg-type]
