"""S(n) tower stage checks through the native host (`pfp_sn_stage_checks`).

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_pfp.domain.ports.pfp_tower_port import (
    PfpTowerUnavailable,
    get_pfp_tower_port,
    set_pfp_tower_port,
)
from omega_engine_pfp.domain.stages.demos import DemoSpec
from omega_engine_pfp.infrastructure.adapters.pfp_tower_rust import RustPfpTowerAdapter
from omega_engine_pfp.infrastructure.pilot_runners.adversarial_gate_suite import run_demo_sn_000

EXPECTED_CHECKS = [
    "stage_s0_ground_inertia",
    "stage_s1_subsingleton",
    "stage_s2_collapse",
    "stage_s3_separation",
    "stage_s4_orbit_closure",
    "stage_s5_oriented_lift",
    "stage_s6_retraction_identity",
]


def test_the_seven_stage_checks_hold_in_order():
    answer = get_pfp_tower_port().sn_checks()
    assert [row["name"] for row in answer["checks"]] == EXPECTED_CHECKS
    assert all(row["passed"] is True and row["observed"] == "True" for row in answer["checks"])
    assert answer["ground_inertia"] is True
    assert answer["separation"] is None


def test_s3_separation_refuses_a_collapsed_pair():
    tower = get_pfp_tower_port()
    assert tower.sn_checks(("a", "b"))["separation"] is True
    assert tower.sn_checks(("a", "a"))["separation"] is False


def test_demo_sn_000_reports_the_native_checks():
    spec = DemoSpec(id="demo_sn_000", title="S(n)", seed="sn")
    receipt = run_demo_sn_000(spec)
    assert receipt.all_passed is True
    assert receipt.terminal_status == "Exact"
    assert [c.name for c in receipt.checks] == EXPECTED_CHECKS


def test_a_failed_host_is_a_typed_refusal():
    class Broken:
        def invoke_runtime(self, action, payload):
            raise OSError("no host")

    previous = get_pfp_tower_port()
    set_pfp_tower_port(RustPfpTowerAdapter(host=Broken()))
    try:
        with pytest.raises(PfpTowerUnavailable, match="PFP_TOWER_HOST_UNAVAILABLE"):
            get_pfp_tower_port().sn_checks()
    finally:
        set_pfp_tower_port(previous)
