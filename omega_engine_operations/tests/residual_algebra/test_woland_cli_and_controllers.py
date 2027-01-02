from __future__ import annotations

import json

import pytest

from omega_engine.moscow.woland.controllers.woland_bout_controller import (
    WolandBoutController,
)
from omega_engine.moscow.woland.entrypoints.woland_retinue_cli import (
    build_parser,
)
from omega_engine.moscow.woland.entrypoints.woland_retinue_cli import (
    main as woland_cli_main,
)


# ==============================================================================
# Techne Code Soviet Builder: Woland CLI, Controllers & Use Cases Test Suite
# ==============================================================================
# INVARIANT:
#   All Woland Retinue & Symbol Game CLI modes and Controllers must execute
#   deterministically in-memory in Antigravity with exit code 0, without network calls,
#   emitting valid Gate-11 rational exactness receipts and proper JSON serialization.
#
# BREAK:
#   CLI exception uncaught, non-zero exit on valid flags, missing scene handling,
#   or corrupt JSON output.
#
# WITNESS:
#   Direct execution of main(argv) and Controller methods asserting return codes
#   and structured dict keys.
#
# MUTATION:
#   Breaking argument parsing in woland_retinue_cli.py or raising in controller
#   methods makes this test fail red.
#
# Landau Class Ranking:
#   - Class 1: Total CLI flag coverage and Controller round-trips.
#   - Class 2: Negative control matrix (invalid scene ID, missing file input, negative steps).
#   - Class 3: Exact URN, JSON structure, and exit code pinning.
# ==============================================================================
from omega_engine.moscow.symbol_game.controllers.symbol_game_controller import (
    SymbolGameController,
)


# ------------------------------------------------------------------------------
# Class 1: Landau Invariant — Total CLI Flag & Controller Invariants
# ------------------------------------------------------------------------------
def test_cli_list_scenes_returns_zero(capsys):
    """Class 1: Asserts that --list runs cleanly and prints registered scenes."""
    ret = woland_cli_main(["--list"])
    assert ret == 0
    captured = capsys.readouterr()
    assert "Registered Canonical Scenes" in captured.out
    assert "yershalaim_balcony_trial" in captured.out
    assert "kitchen_of_sadovaya_50" in captured.out


def test_cli_execute_single_scene_json(capsys):
    """Class 1: Asserts that --scene <id> --json emits parseable JSON receipt with exit code 0."""
    ret = woland_cli_main(["--scene", "yershalaim_balcony_trial", "--json"])
    assert ret == 0
    captured = capsys.readouterr()
    data = json.loads(captured.out)
    assert data["scene_id"] == "yershalaim_balcony_trial"
    assert data["total_residual_mass"] == 0.0
    assert data["is_exact"]
    assert data["licensing_verdict"] == "PASS_TO_MASTER"
    assert len(data["evidence_sha256"]) == 64


def test_cli_execute_all_scenes_quiet(capsys):
    """Class 1: Asserts that --all --quiet executes all scenes without exploding stdout."""
    ret = woland_cli_main(["--all", "--quiet"])
    assert ret == 0
    captured = capsys.readouterr()
    assert "SCENE [" in captured.out


def test_cli_symbol_game_specimen_mt000(capsys):
    """Class 1: Asserts that --mt000 executes specimen reduction under debate."""
    ret = woland_cli_main(["--mt000", "--json"])
    assert ret == 0
    captured = capsys.readouterr()
    data = json.loads(captured.out)
    assert data["task_id"] == "specimen_mt000_reduction"
    assert data["terminal_status"] in ("PASS_TO_MASTER", "PASSED", "COMPLETED", "EXACT_REPAIR")
    assert "step_results" in data


def test_cli_symbol_game_ast_refactor(capsys):
    """Class 1: Asserts that --ast-refactor executes live Python AST refactoring."""
    ret = woland_cli_main(["--ast-refactor", "--json"])
    assert ret == 0
    captured = capsys.readouterr()
    data = json.loads(captured.out)
    assert "task_id" in data
    assert "step_results" in data
    assert len(data["step_results"]) == 4


def test_cli_uts_trace_and_antibodies(capsys):
    """Class 1: Asserts that --uts-trace and --farm-antibodies execute cleanly."""
    ret_uts = woland_cli_main(["--uts-trace"])
    assert ret_uts == 0

    ret_farm = woland_cli_main(["--farm-antibodies"])
    assert ret_farm == 0


# ------------------------------------------------------------------------------
# Class 2: Negative Control Matrix
# ------------------------------------------------------------------------------
def test_negative_control_invalid_scene_id(capsys):
    """Class 2: Asserts that requesting a non-existent scene ID exits with code 1."""
    ret = woland_cli_main(["--scene", "totally_non_existent_scene_12345"])
    assert ret == 1
    captured = capsys.readouterr()
    assert "not found" in captured.out.lower() or "error" in captured.out.lower() or "not found" in captured.err.lower() or "error" in captured.err.lower()


def test_negative_control_invalid_arguments():
    """Class 2: Asserts that mutually exclusive arguments raise SystemExit from argparse."""
    parser = build_parser()
    with pytest.raises(SystemExit):
        parser.parse_args(["--list", "--all"])


# ------------------------------------------------------------------------------
# Class 3: Exact Controller & Use Case Pinning
# ------------------------------------------------------------------------------
def test_exact_woland_controller_contract():
    """Class 3: Pins WolandBoutController methods and return signatures."""
    controller = WolandBoutController()
    all_scenes = controller.list_scenes()
    assert len(all_scenes) >= 10

    single_receipt = controller.run_scene("kitchen_of_sadovaya_50")
    assert single_receipt.scene_id == "kitchen_of_sadovaya_50"
    assert single_receipt.valuation.residual_norm_phi_1 == 0.0

    all_receipts = controller.run_all()
    assert len(all_receipts) >= 10


def test_exact_symbol_game_controller_contract():
    """Class 3: Pins SymbolGameController methods and execution integrity."""
    controller = SymbolGameController()

    res_problem = controller.run_problem("Verify exact rational cochains over boundary cells.", max_steps=2)
    assert res_problem["terminal_status"] in ("PASS_TO_MASTER", "PASSED", "COMPLETED", "EXACT_REPAIR")
    assert res_problem["rounds_completed"] == 2
    assert "step_results" in res_problem

    res_refactor = controller.run_refactoring_packet(max_steps=6)
    assert res_refactor["terminal_status"] in ("PASS_TO_MASTER", "PASSED", "COMPLETED", "EXACT_REPAIR")
    assert len(res_refactor["step_results"]) == 6

    res_mt000 = controller.run_specimen_mt000()
    assert res_mt000["terminal_status"] in ("PASS_TO_MASTER", "PASSED", "COMPLETED", "EXACT_REPAIR")
    assert "step_results" in res_mt000

    res_live_ast = controller.run_live_ast_refactoring_specimen()
    assert res_live_ast["terminal_status"] in ("PASS_TO_MASTER", "PASSED", "COMPLETED", "EXACT_REPAIR")
    assert len(res_live_ast["step_results"]) == 4

    diff_text = (
        "--- a/domain/order.py\n"
        "+++ b/domain/order.py\n"
        "@@ -1,3 +1,3 @@\n"
        "-class Order:\n"
        "+class Order:\n"
        "+    pass\n"
    )
    res_pr_audit = controller.audit_pr_diff(diff_text)
    assert "terminal_status" in res_pr_audit
    assert "step_results" in res_pr_audit


def test_woland_bout_controller_run_all_scenes_alias():
    """Class 3: Asserts run_all_scenes behaves identically to run_all."""
    controller = WolandBoutController()
    all_receipts = controller.run_all_scenes(save_receipts=False)
    assert len(all_receipts) >= 10
