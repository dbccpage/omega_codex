"""Verification test suite for ProductMgmtBoutUseCase and Sprint Lifecycle orchestration.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.domain.specialization import SwarmTypeV1
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import (
    build_product_mgmt_use_case,
    build_woland_service,
)
from omega_engine_woland.use_cases.product_mgmt_bout_use_case import (
    PRODUCT_MGMT_RETINUE_MAP,
    ProductMgmtBoutUseCase,
)

FORBIDDEN_HYPE_WORDS = (
    "proves",
    "guarantees",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "merely",
    "obviously",
    "weaponized",
)

MOJIBAKE_ARTIFACTS = (
    "Ã",
    "Â",
    "â€™",
    "â€œ",
    "â€",
    "\ufffd",
)


@pytest.fixture(autouse=True)
def _intelligence_root_is_tmp(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Pin run output to tmp_path even when --basetemp sits inside a git worktree."""
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


def test_product_mgmt_retinue_mapping_completeness() -> None:
    """Verify Product Planning Retinue personas, operators, and roles are declared."""
    expected_keys = {
        "woland",
        "liudmila",
        "jeremy",
        "yaroslava",
        "koroviev",
        "begemot",
        "master",
        "margarita",
    }
    assert expected_keys.issubset(set(PRODUCT_MGMT_RETINUE_MAP.keys()))

    for key, mapping in PRODUCT_MGMT_RETINUE_MAP.items():
        assert mapping.persona, f"persona missing for {key}"
        assert mapping.cognitive_operator.startswith("E_"), f"invalid operator for {key}"
        assert mapping.residual_sort, f"residual_sort missing for {key}"
        assert mapping.software_dev_role, f"role missing for {key}"
        assert mapping.description, f"description missing for {key}"


def test_product_mgmt_fixture_execution(tmp_path: Path) -> None:
    """Execute a product planning sprint bout in fixture mode and verify backlog receipt."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ProductMgmtBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="pm_task_alpha",
        objective="Groom sprint backlog, verify Definition of Done, and record retrospective scars",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.PRODUCT_MGMT,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok
    outcome = res.unwrap()

    assert outcome.task_key == "pm_task_alpha"
    assert outcome.swarm_type == "product-mgmt"
    assert outcome.authority_effect == "None"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.disposition == "HOLD"
    assert outcome.terminal_verdict == "SPRINT_DELIVERY_SEALED"
    assert not outcome.is_check_passed

    run_folder = output_dir / "runs" / "pm_task_alpha"
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "summary.json").is_file()
    assert (run_folder / "dda_actions.jsonl").is_file()
    assert (run_folder / "sprint_manifest.json").is_file()

    summary_data = json.loads((run_folder / "summary.json").read_text(encoding="utf-8"))
    assert summary_data["swarm_type"] == "product-mgmt"
    assert summary_data["authority_effect"] == "None"
    assert summary_data["terminal_verdict"] == "SPRINT_DELIVERY_SEALED"
    assert summary_data["total_beats"] == 16

    receipt_data = json.loads((run_folder / "receipt.json").read_text(encoding="utf-8"))
    assert receipt_data["schema"] == "omega.woland.product-mgmt-bout.v1"
    assert receipt_data["authority_effect"] == "None"

    manifest_data = json.loads((run_folder / "sprint_manifest.json").read_text(encoding="utf-8"))
    assert manifest_data["authority_effect"] == "None"
    assert manifest_data["committed_points"] > 0
    assert manifest_data["completed_points"] >= 0
    assert len(manifest_data["tickets"]) >= 1


def test_product_mgmt_novella_bulgakovian_authenticity_and_beats(tmp_path: Path) -> None:
    """Verify novella.md includes all 7 Acts, authentic dialogue with guillemets, and Bulgakovian maxims."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = build_product_mgmt_use_case(tmp_path)

    request = WolandBoutRequestV1(
        task_key="pm_task_theatre",
        objective="Orchestrate sprint planning session with Bulgakovian Retinue",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.PRODUCT_MGMT,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    novella_path = output_dir / "runs" / "pm_task_theatre" / "novella.md"
    content = novella_path.read_text(encoding="utf-8")

    # Check 7 Acts
    for act_num in range(1, 8):
        assert f"Act {act_num}" in content or f"Act {['I', 'II', 'III', 'IV', 'V', 'VI', 'VII'][act_num - 1]}" in content

    # Check the three Bulgakovian maxims
    assert "Manuscripts don't burn" in content
    assert "Cowardice is the most terrible vice" in content
    assert "Freshness is only one: the first, and it is also the last" in content

    # Check guillemets
    assert "«" in content and "»" in content

    # Check key characters
    assert "Woland" in content
    assert "Liudmila" in content
    assert "Jeremy" in content
    assert "Yaroslava" in content
    assert "Koroviev" in content
    assert "Begemot" in content
    assert "Margarita" in content


def test_product_mgmt_mojibake_and_encoding_integrity(tmp_path: Path) -> None:
    """Verify all generated files decode strictly under UTF-8 and contain zero Mojibake."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ProductMgmtBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="pm_task_mojibake",
        objective="Verify UTF-8 encoding stability across product management artifacts",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.PRODUCT_MGMT,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "pm_task_mojibake"
    for filename in ("novella.md", "receipt.json", "summary.json", "dda_actions.jsonl", "sprint_manifest.json"):
        filepath = run_folder / filename
        raw_bytes = filepath.read_bytes()
        text = raw_bytes.decode("utf-8")
        for bad in MOJIBAKE_ARTIFACTS:
            assert bad not in text, f"Mojibake artifact '{bad}' found in {filename}"


def test_product_mgmt_claim_hygiene(tmp_path: Path) -> None:
    """Verify generated novella, summary, and receipt contain zero forbidden hype verbs."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ProductMgmtBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="pm_task_hygiene",
        objective="Audit sprint planning artifacts and strip unwarranted promotional hype",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.PRODUCT_MGMT,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "pm_task_hygiene"
    for filename in ("novella.md", "summary.json", "receipt.json", "sprint_manifest.json"):
        text = (run_folder / filename).read_text(encoding="utf-8").lower()
        for forbidden in FORBIDDEN_HYPE_WORDS:
            assert forbidden not in text, f"Forbidden hype word '{forbidden}' found in {filename}"


def test_product_mgmt_via_woland_service(tmp_path: Path) -> None:
    """Verify calling service.execute_bout with swarm_type=product-mgmt delegates to ProductMgmtBoutUseCase."""
    service = build_woland_service(tmp_path)
    request = WolandBoutRequestV1(
        task_key="pm_task_service",
        objective="Execute sprint lifecycle bout and test backlog crystallization",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.PRODUCT_MGMT,
    )

    res = service.execute_bout(request)
    assert res.is_ok
    outcome = res.unwrap()
    assert outcome.swarm_type == "product-mgmt"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.terminal_verdict == "SPRINT_DELIVERY_SEALED"
    assert Path(outcome.novella_path).is_file()
    assert Path(outcome.receipt_path).is_file()


def test_product_mgmt_via_cli_alias(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Verify CLI product-mgmt alias executes bout and outputs valid receipt."""
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "product-mgmt",
            "--objective",
            "Plan sprint backlog and enforce Definition of Done",
            "--fixture",
            "--task-key",
            "pm_task_cli_test",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert "swarm_type=product-mgmt" in out
    assert "status=BOUNDED_RESIDUAL" in out

    run_folder = (
        tmp_path / "_ic" / "woland" / "runs" / "pm_task_cli_test"
        if (tmp_path / "_ic" / "woland" / "runs" / "pm_task_cli_test").is_dir()
        else tmp_path / "_intelligence" / "_woland" / "runs" / "pm_task_cli_test"
    )
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "sprint_manifest.json").is_file()
