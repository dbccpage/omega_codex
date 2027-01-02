"""Unit tests for PromptWorkbenchController.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_prompt_civilization.controllers.workbench_controller import (
    PromptWorkbenchController,
)


def test_workbench_controller_ops_catalogue():
    ctrl = PromptWorkbenchController()
    catalog = ctrl.ops_catalogue()
    assert "catalog_version" in catalog
    assert int(catalog["catalog_version"]) >= 1
    assert "operations" in catalog
    assert len(catalog["operations"]) > 0


def test_workbench_controller_choose_family():
    ctrl = PromptWorkbenchController()
    choice = ctrl.choose_family("Prove that 1 + 1 = 2 in Lean 4.")
    assert choice["id"] == "generic.v1"
    assert "reason" in choice


def test_workbench_controller_prepare_check_package_receipt():
    ctrl = PromptWorkbenchController()
    # 1. Prepare
    run = ctrl.prepare({"seed": "Write a poem about rust.", "mode": "offline"})
    assert run["schema_version"] == "omega.pfp.workbench-run.v1"
    assert "run_id" in run
    assert run["family"]["id"] == "generic.v1"

    # 2. Check
    check = ctrl.check(run, raw_reply="Rust is safe and fast.")
    assert "checks" in check or "verdict" in check or "checks_ran" in check

    # 3. Package
    pkg = ctrl.package(run)
    assert pkg["status"] == "PACKAGED"
    assert "zip_base64" in pkg
    assert "manifest" in pkg

    # 4. Receipt
    rcpt = ctrl.receipt(run)
    assert rcpt["schema_version"] == "omega.pfp.workbench-run.v1"
    assert rcpt["run_id"] == run["run_id"]


def test_workbench_controller_apply_healthy_refusal_on_unknown():
    ctrl = PromptWorkbenchController()
    with pytest.raises(ValueError, match="OP_UNKNOWN"):
        ctrl.apply_healthy("A short candidate prompt.", op_ids=["unknown_op_id"])


def test_workbench_controller_refusal_raises():
    ctrl = PromptWorkbenchController()
    with pytest.raises(ValueError):
        # Invalid mode should trigger typed refusal from native crate
        ctrl.prepare({"seed": "Invalid", "mode": "nonexistent_mode"})


def test_workbench_controller_prepare_keyword_seed():
    """Verify prepare succeeds when called with keyword seed and defaults to offline mode."""
    ctrl = PromptWorkbenchController()
    run = ctrl.prepare(seed="Analyze matrix eigenvalues.")
    assert run["schema_version"] == "omega.pfp.workbench-run.v1"
    assert "run_id" in run
    assert run["seed_text"] == "Analyze matrix eigenvalues."
    assert run["mode_granted"] == "offline"


def test_workbench_controller_prepare_keyword_seed_and_mode():
    """Verify prepare accepts explicit mode via keyword argument."""
    ctrl = PromptWorkbenchController()
    run = ctrl.prepare(seed="Analyze matrix eigenvalues.", mode="offline")
    assert run["schema_version"] == "omega.pfp.workbench-run.v1"
    assert run["mode_granted"] == "offline"


def test_workbench_controller_prepare_all_keywords():
    """Verify prepare marshals all keyword arguments into request and envelope cleanly."""
    ctrl = PromptWorkbenchController()
    test_nonce = "1234567890abcdef1234567890abcdef"
    run = ctrl.prepare(
        seed="Supplier A: $100. Supplier B: $120.",
        mode="offline",
        nonce=test_nonce,
        family="generic.v1",
    )
    assert run["nonce"] == test_nonce
    assert run["family"]["id"] == "generic.v1"


def test_workbench_controller_prepare_missing_seed_refuses():
    """Verify prepare without seed or request raises typed REQUEST_INVALID missing seed."""
    ctrl = PromptWorkbenchController()
    with pytest.raises(ValueError, match="missing field `seed`"):
        ctrl.prepare()


def test_workbench_controller_choose_family_string_and_dict():
    """Verify choose_family accepts both string identifiers and mappings."""
    ctrl = PromptWorkbenchController()
    # String choice
    res_str = ctrl.choose_family("Sample text", choice="generic.v1")
    assert res_str["id"] == "generic.v1"
    assert res_str["forced"] is True

    # Dict choice
    res_dict = ctrl.choose_family("Sample text", choice={"id": "generic.v1"})
    assert res_dict["id"] == "generic.v1"
    assert res_dict["forced"] is True

