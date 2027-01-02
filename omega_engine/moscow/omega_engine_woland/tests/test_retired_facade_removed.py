"""The retired Woland facade is gone, not kept as an always-refusing stub.

`omega_engine_woland/facade.py` only ever returned a `RUNTIME_RETIRED` refusal
after the Python higher-operad kernel was retired, and nothing outside tests
called it. It and its package-root re-export are removed; the Woland seat
profile it used to sit beside is unaffected.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util

import omega_engine_woland
from omega_engine_woland.domain import stage_ports as oeas_ports
from omega_engine_woland.profile import woland_seat_requirements_v1


def test_the_facade_module_no_longer_exists() -> None:
    assert importlib.util.find_spec("omega_engine_woland.facade") is None


def test_the_package_root_does_not_export_the_retired_entry_point() -> None:
    for retired in (
        "validate_woland_facade_request",
        "WolandFacadeRequestV1",
        "WolandFacadeValidationV1",
    ):
        assert retired not in omega_engine_woland.__all__
        assert not hasattr(omega_engine_woland, retired)


def test_woland_profile_and_stage_ports_are_intact() -> None:
    seats = {item.seat_id: item for item in woland_seat_requirements_v1()}
    assert len(seats) == 15
    assert seats["techne-developer"].required_operations == (
        "techne-code-python-principal-developer",
    )
    port_names = {name for name in dir(oeas_ports) if name.endswith("PortV1")}
    assert port_names == {
        "ContinuationPortV1",
        "EventPortV1",
        "HostPortV1",
        "MemoryPortV1",
        "ModelPortV1",
        "SchedulerPortV1",
        "SeatPortV1",
        "SkillPortV1",
        "ToolPortV1",
        "ValuatorPortV1",
    }
