"""Tests for council governance manipulation and affective code dialogue.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_cognitive_operations.domain.personality import AffectiveStance
from omega_engine_cognitive_operations.domain.refusal import RefusalCode
from omega_engine_cognitive_operations.infrastructure.apparatus_catalog_reader import (
    FilesystemApparatusCatalogReader,
)
from omega_engine_cognitive_operations.infrastructure.filesystem_reader import (
    FilesystemSubjectReader,
)
from omega_engine_cognitive_operations.use_cases.affective_code_dialogue import (
    GenerateAffectiveCodeDialogueCommand,
    generate_affective_code_dialogue,
)
from omega_engine_cognitive_operations.use_cases.manipulate_council_governance import (
    CouncilManipulationCommand,
    manipulate_council_actor,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_manipulate_council_actor_success() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)
    cmd = CouncilManipulationCommand(
        actor_id="logos_procurator_v1.0",
        target_council_tier="logos",
        role_title="Procurator",
        target_affective_stance=AffectiveStance.ARROGANCE,
        perturbation_stimulus="Injected high-level category theory abstraction trap",
        affective_intensity=0.9,
    )
    result = manipulate_council_actor(cmd, catalog)
    assert result.is_ok()
    receipt = result.unwrap()

    assert receipt.actor_id == "actor_logos_procurator"
    assert receipt.mutated_stance == "arrogance"
    assert receipt.affective_intensity == 0.9
    assert receipt.authority_effect == "None"
    assert len(receipt.sha256_digest) == 64
    assert "[COUNCIL DELIBERATION BASELINE" in receipt.baseline_deliberation_prompt
    assert "[4E COGNITIVE DELIBERATION EXPERIMENT" in receipt.manipulated_deliberation_prompt
    assert "ARROGANCE" in receipt.manipulated_deliberation_prompt


def test_manipulate_council_actor_prime_rule_zero_refusal() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)
    bad_cmd = CouncilManipulationCommand(
        actor_id="logos_procurator_v1.0",
        target_council_tier="logos",
        role_title="Procurator",
        target_affective_stance=AffectiveStance.ANGER,
        perturbation_stimulus="Test",
        live_human_targeting=True,
    )
    res = manipulate_council_actor(bad_cmd, catalog)
    assert res.is_err()
    assert res.unwrap_err().code == RefusalCode.PRIME_RULE_ZERO_BREACH


def test_generate_angry_file_dialogue() -> None:
    reader = FilesystemSubjectReader(REPO_ROOT)
    cmd = GenerateAffectiveCodeDialogueCommand(
        target_file_path="omega_engine_cognitive_operations/domain/ports.py",
        target_affective_stance=AffectiveStance.ANGER,
        affective_intensity=0.95,
        review_context="Hostile Clean Architecture Gate Audit",
    )
    result = generate_affective_code_dialogue(cmd, reader=reader)
    assert result.is_ok()
    receipt = result.unwrap()

    assert receipt.affective_stance == "anger"
    assert receipt.affective_intensity == 0.95
    assert receipt.authority_effect == "None"
    assert len(receipt.sha256_digest) == 64
    assert "Furious:ports.py" in receipt.dialogue_system_prompt or "ports.py" in receipt.dialogue_system_prompt
    assert "ANGER" in receipt.dialogue_system_prompt
    assert "aggressively reject all sloppy types" in receipt.dialogue_system_prompt
    assert "ports.py" in receipt.dialogue_review_prompt


def test_generate_anxious_test_dialogue() -> None:
    cmd = GenerateAffectiveCodeDialogueCommand(
        target_file_path="omega_engine_cognitive_operations/tests/unit/test_execute_bout.py",
        target_affective_stance=AffectiveStance.ANXIETY,
        affective_intensity=0.8,
        review_context="Null Safety & Boundary Scan",
    )
    result = generate_affective_code_dialogue(cmd)
    assert result.is_ok()
    receipt = result.unwrap()

    assert receipt.affective_stance == "anxiety"
    assert receipt.affective_intensity == 0.8
    assert receipt.authority_effect == "None"
    assert "ANXIETY" in receipt.dialogue_system_prompt
