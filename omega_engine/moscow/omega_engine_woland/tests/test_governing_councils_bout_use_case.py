"""Verification test suite for GoverningCouncilsBoutUseCase and Non-Interference Protocols.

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
    build_governing_councils_use_case,
    build_woland_service,
)
from omega_engine_woland.use_cases.governing_councils_bout_use_case import (
    GOVERNING_COUNCILS_RETINUE_MAP,
    GoverningCouncilsBoutUseCase,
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


def test_governing_councils_retinue_mapping_completeness() -> None:
    """Verify Bulgakovian Retinue personas for council attendance are declared."""
    expected_keys = {
        "woland",
        "koroviev",
        "begemot",
        "azazello",
        "hella",
        "master",
        "margarita",
        "jeremy",
        "liudmila",
        "polina",
        "yaroslava",
        "stravinsky",
        "ratslayer",
        "pilate",
    }
    assert expected_keys.issubset(set(GOVERNING_COUNCILS_RETINUE_MAP.keys()))

    for key, mapping in GOVERNING_COUNCILS_RETINUE_MAP.items():
        assert mapping.persona, f"persona missing for {key}"
        assert mapping.cognitive_operator.startswith("E_"), f"invalid operator for {key}"
        assert mapping.residual_sort, f"residual_sort missing for {key}"
        assert mapping.software_dev_role, f"role missing for {key}"
        assert mapping.description, f"description missing for {key}"


def test_governing_councils_fixture_execution(tmp_path: Path) -> None:
    """Execute a council attendance bout in fixture mode and verify non-voting receipt."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="gc_task_alpha",
        objective="Observe Curious Council weekly docket review and inspect architectural fences",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok
    outcome = res.unwrap()

    assert outcome.task_key == "gc_task_alpha"
    assert outcome.swarm_type == "governing-councils"
    assert outcome.authority_effect == "None"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.disposition == "HOLD"
    assert outcome.terminal_verdict == "COUNCIL_ATTENDANCE_SEALED"
    assert not outcome.is_check_passed

    run_folder = output_dir / "runs" / "gc_task_alpha"
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "summary.json").is_file()
    assert (run_folder / "dda_actions.jsonl").is_file()
    assert (run_folder / "open_obligations.jsonl").is_file()

    summary_data = json.loads((run_folder / "summary.json").read_text(encoding="utf-8"))
    assert summary_data["swarm_type"] == "governing-councils"
    assert summary_data["authority_effect"] == "None"
    assert summary_data["motion_votes_cast"] == 0
    assert summary_data["retinue_voting_abstention"] is True
    assert len(summary_data["open_obligations_harvested"]) >= 1

    receipt_data = json.loads((run_folder / "receipt.json").read_text(encoding="utf-8"))
    assert receipt_data["schema"] == "omega.woland.governing-councils-bout.v1"
    assert receipt_data["motion_votes_cast"] == 0
    assert receipt_data["retinue_voting_abstention"] is True

    # Check open_obligations.jsonl format
    lines = (run_folder / "open_obligations.jsonl").read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) >= 1
    first_obl = json.loads(lines[0])
    assert "obligation_id" in first_obl
    assert "council" in first_obl
    assert "description" in first_obl
    assert "severity" in first_obl


def test_governing_councils_novella_bulgakovian_authenticity_and_beats(tmp_path: Path) -> None:
    """Verify novella.md includes all 7 Acts, authentic dialogue with guillemets, and Bulgakovian maxims."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = build_governing_councils_use_case(tmp_path)

    request = WolandBoutRequestV1(
        task_key="gc_task_theatre",
        objective="Attend High Council deliberations on Nomos compliance and Blackrod boundaries",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    novella_path = output_dir / "runs" / "gc_task_theatre" / "novella.md"
    content = novella_path.read_text(encoding="utf-8")

    # Check all 7 Acts
    for act_num in range(1, 8):
        assert f"Act {act_num}" in content or f"Act {['I', 'II', 'III', 'IV', 'V', 'VI', 'VII'][act_num - 1]}" in content

    # Check the three Bulgakovian maxims
    assert "Manuscripts don't burn" in content
    assert "Cowardice is the most terrible vice" in content
    assert "Freshness is only one: the first, and it is also the last" in content

    # Check non-interference statement
    assert "motion votes cast" in content.lower()

    # Check Russian guillemets
    assert "«" in content and "»" in content

    # Check key characters
    assert "Woland" in content
    assert "Koroviev" in content
    assert "Begemot" in content
    assert "Pontius Pilate" in content


def test_governing_councils_mojibake_and_encoding_integrity(tmp_path: Path) -> None:
    """Verify all generated files decode strictly under UTF-8 and contain zero Mojibake."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="gc_task_mojibake",
        objective="Verify UTF-8 encoding stability across council observation outputs",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "gc_task_mojibake"
    for filename in ("novella.md", "receipt.json", "summary.json", "dda_actions.jsonl", "open_obligations.jsonl"):
        filepath = run_folder / filename
        raw_bytes = filepath.read_bytes()
        text = raw_bytes.decode("utf-8")
        for bad in MOJIBAKE_ARTIFACTS:
            assert bad not in text, f"Mojibake artifact '{bad}' found in {filename}"


def test_governing_councils_claim_hygiene(tmp_path: Path) -> None:
    """Verify generated novella, summary, and receipt contain zero forbidden hype verbs."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = GoverningCouncilsBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="gc_task_hygiene",
        objective="Inspect council resolutions for unwarranted promotional claims",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "gc_task_hygiene"
    for filename in ("novella.md", "summary.json", "receipt.json", "open_obligations.jsonl"):
        text = (run_folder / filename).read_text(encoding="utf-8").lower()
        for forbidden in FORBIDDEN_HYPE_WORDS:
            assert forbidden not in text, f"Forbidden hype word '{forbidden}' found in {filename}"


def test_governing_councils_via_woland_service(tmp_path: Path) -> None:
    """Verify calling service.execute_bout with swarm_type=governing-councils delegates to GoverningCouncilsBoutUseCase."""
    service = build_woland_service(tmp_path)
    request = WolandBoutRequestV1(
        task_key="gc_task_service",
        objective="Attend Logos Council session and observe operad registration discussion",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.GOVERNING_COUNCILS,
    )

    res = service.execute_bout(request)
    assert res.is_ok
    outcome = res.unwrap()
    assert outcome.swarm_type == "governing-councils"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.terminal_verdict == "COUNCIL_ATTENDANCE_SEALED"
    assert Path(outcome.novella_path).is_file()
    assert Path(outcome.receipt_path).is_file()


def test_governing_councils_via_cli_alias(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Verify CLI governing-councils alias executes bout and outputs valid receipt."""
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "governing-councils",
            "--objective",
            "Attend Curious Council review of sprint backlog and verify non-voting protocol",
            "--fixture",
            "--task-key",
            "gc_task_cli_test",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert "swarm_type=governing-councils" in out
    assert "status=BOUNDED_RESIDUAL" in out

    run_folder = (
        tmp_path / "_ic" / "woland" / "runs" / "gc_task_cli_test"
        if (tmp_path / "_ic" / "woland" / "runs" / "gc_task_cli_test").is_dir()
        else tmp_path / "_intelligence" / "_woland" / "runs" / "gc_task_cli_test"
    )
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "open_obligations.jsonl").is_file()
