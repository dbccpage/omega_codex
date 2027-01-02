"""Verification test suite for SoftwareDevBoutUseCase and Section 4 Retinue Mapping.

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
    build_software_dev_use_case,
    build_woland_service,
)
from omega_engine_woland.use_cases.software_dev_bout_use_case import (
    SOFTWARE_DEV_RETINUE_MAP,
    SoftwareDevBoutUseCase,
)


@pytest.fixture(autouse=True)
def _intelligence_root_is_tmp(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Pin run output to tmp_path even when --basetemp sits inside a git worktree."""
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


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


def test_retinue_role_mapping_completeness() -> None:
    """Verify that all 16 Bulgakovian Retinue personas from Section 4 are declared."""
    expected_keys = {
        "woland",
        "koroviev",
        "begemot",
        "azazello",
        "hella",
        "master",
        "margarita",
        "bezdomny",
        "bengalsky",
        "jeremy",
        "liudmila",
        "polina",
        "yaroslava",
        "stravinsky",
        "ratslayer",
        "pilate",
    }
    assert set(SOFTWARE_DEV_RETINUE_MAP.keys()) == expected_keys

    for key, mapping in SOFTWARE_DEV_RETINUE_MAP.items():
        assert mapping.persona, f"persona missing for {key}"
        assert mapping.cognitive_operator.startswith("E_"), f"invalid operator for {key}"
        assert mapping.residual_sort, f"residual_sort missing for {key}"
        assert mapping.software_dev_role, f"software_dev_role missing for {key}"
        assert isinstance(mapping.mapped_skills, tuple), f"mapped_skills must be tuple for {key}"
        assert mapping.description, f"description missing for {key}"


def test_software_dev_bout_use_case_fixture_execution(tmp_path: Path) -> None:
    """Execute a software dev bout in fixture mode and verify generated artifacts."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = SoftwareDevBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="sd_task_alpha",
        objective="Refactor matrix transposition to zero-allocation Rust kernel with Clean Architecture boundary checks",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.SOFTWARE_DEV,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok
    outcome = res.unwrap()

    assert outcome.task_key == "sd_task_alpha"
    assert outcome.swarm_type == "software-dev"
    assert outcome.authority_effect == "None"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.disposition == "HOLD"
    assert outcome.terminal_verdict == "FIXTURE_PASS_TO_MASTER"

    run_folder = output_dir / "runs" / "sd_task_alpha"
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "summary.json").is_file()
    assert (run_folder / "dda_actions.jsonl").is_file()

    summary_data = json.loads((run_folder / "summary.json").read_text(encoding="utf-8"))
    assert summary_data["swarm_type"] == "software-dev"
    assert summary_data["authority_effect"] == "None"
    assert len(summary_data["retinue_characters_invoked"]) >= 10
    assert summary_data["techne_skills_invoked"] == []
    assert len(summary_data["techne_skills_declared"]) >= 5
    assert len(summary_data['executed_operations']) == summary_data['total_beats']


def test_software_dev_novella_bulgakovian_authenticity_and_beats(tmp_path: Path) -> None:
    """Verify novella.md includes all 7 Acts, authentic dialogue with guillemets, and Bulgakovian maxims."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = build_software_dev_use_case(tmp_path)

    request = WolandBoutRequestV1(
        task_key="sd_task_theatre",
        objective="Verify discrete deformation calculus and eliminate comment slop across omega_engine crates",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.SOFTWARE_DEV,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    novella_path = output_dir / "runs" / "sd_task_theatre" / "novella.md"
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

    # Check key characters are present
    assert "Woland" in content
    assert "Koroviev" in content
    assert "Begemot" in content
    assert "Hella" in content
    assert "The Master" in content
    assert "Margarita" in content


def test_software_dev_mojibake_and_encoding_integrity(tmp_path: Path) -> None:
    """Verify all generated files decode strictly under UTF-8 and contain zero Mojibake."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = SoftwareDevBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="sd_task_mojibake_check",
        objective="Verify Russian quotation marks and Cyrillic character encoding stability",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.SOFTWARE_DEV,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "sd_task_mojibake_check"
    for filename in ("novella.md", "receipt.json", "summary.json", "dda_actions.jsonl"):
        filepath = run_folder / filename
        raw_bytes = filepath.read_bytes()
        text = raw_bytes.decode("utf-8")
        for bad in MOJIBAKE_ARTIFACTS:
            assert bad not in text, f"Mojibake artifact '{bad}' found in {filename}"


def test_software_dev_claim_hygiene(tmp_path: Path) -> None:
    """Verify generated novella, summary, and receipt contain zero forbidden hype verbs."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = SoftwareDevBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="sd_task_hygiene",
        objective="Audit code contracts and eliminate unearned claims",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.SOFTWARE_DEV,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "sd_task_hygiene"
    for filename in ("novella.md", "summary.json", "receipt.json"):
        text = (run_folder / filename).read_text(encoding="utf-8").lower()
        for forbidden in FORBIDDEN_HYPE_WORDS:
            assert forbidden not in text, f"Forbidden hype word '{forbidden}' found in {filename}"


def test_software_dev_via_woland_service(tmp_path: Path) -> None:
    """Verify calling service.execute_bout with swarm_type=software-dev delegates to SoftwareDevBoutUseCase."""
    service = build_woland_service(tmp_path)
    request = WolandBoutRequestV1(
        task_key="sd_task_service",
        objective="Build clean architecture boundary filters for the stage generic runtime",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.SOFTWARE_DEV,
    )

    res = service.execute_bout(request)
    assert res.is_ok
    outcome = res.unwrap()
    assert outcome.swarm_type == "software-dev"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert Path(outcome.novella_path).is_file()
    assert Path(outcome.receipt_path).is_file()


def test_software_dev_via_cli_alias(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Verify CLI software-dev alias executes software dev bout and outputs valid receipt."""
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "software-dev",
            "--objective",
            "Refactor Rust crate interfaces to zero allocation pattern",
            "--fixture",
            "--task-key",
            "sd_task_cli_test",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert "swarm_type=software-dev" in out
    assert "status=BOUNDED_RESIDUAL" in out

    run_folder = tmp_path / "_ic" / "woland" / "runs" / "sd_task_cli_test"
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "receipt.json").is_file()
