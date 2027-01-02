"""Unit tests for Competence Ladder, ActorStateV1, and surgical critical failure writer.

`EPIC-OE-PERSONA-001` and `SPEC-OE-PERSONA-001`.
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest
import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import FORMS_SUBPATH
from omega_engine_governance.domain.actor_corpus import competence_ladder as cl
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.use_cases.actor_corpus.competence_ladder import build

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_competence_ladder_covers_all_actors_and_all_stages() -> None:
    ladder, actors = build(REPO_ROOT, corpus=FileActorCorpus())
    assert len(actors) == 317
    assert len(ladder) == 317
    assert set(actors[0].actor_id for actors in [actors]).issubset(set(ladder.keys()))

    inhabited_stages = set(ladder.values())
    assert inhabited_stages == set(cl.COMPETENCE_STAGES)


def test_competence_stage_is_orthogonal_to_role_rank() -> None:
    ladder, actors = build(REPO_ROOT, corpus=FileActorCorpus())
    # The build() function internally calls check_role_independence
    cl.check_role_independence(ladder, actors)

    # Explicitly verify that each major role has diverse competence stages
    procurators = [a for a in actors if "procurator" in a.role]
    procurator_stages = {ladder[a.actor_id] for a in procurators}
    assert len(procurator_stages) > 1, "procurators must span multiple competence stages"

    secretaries = [a for a in actors if "secretary" in a.role]
    secretary_stages = {ladder[a.actor_id] for a in secretaries}
    assert len(secretary_stages) > 1, "secretaries must span multiple competence stages"


def test_falsifier_role_dependent_competence_fails_independence_check() -> None:
    """Falsifier for SPEC-OE-PERSONA-001:

    A competence field that is a function of role must fail an independence check.
    """
    _, actors = build(REPO_ROOT, corpus=FileActorCorpus())

    # Construct a corrupted ladder where competence is purely a function of role
    corrupted_ladder: dict[str, str] = {}
    for a in actors:
        if "procurator" in a.role:
            corrupted_ladder[a.actor_id] = "rector"
        elif "curator" in a.role:
            corrupted_ladder[a.actor_id] = "practitioner"
        else:
            corrupted_ladder[a.actor_id] = "visitor"

    with pytest.raises(cl.CompetenceIndependenceViolation):
        cl.check_role_independence(corrupted_ladder, actors)


def test_actor_state_v1_roundtrip_outside_dossiers() -> None:
    state = cl.ActorStateV1(
        actor_id="actor_analusis_secretary",
        mood="vigilant",
        fatigue=0.25,
        stress_level="moderate",
        posture="defensive_deliberation",
        active_tensions=("ten_01", "ten_04"),
        updated_at_utc="2026-10-02T12:00:00Z",
    )

    canonical = state.to_canonical()
    restored = cl.ActorStateV1.from_canonical(canonical)
    assert restored == state
    assert restored.authority_effect == "None"


def test_surgical_critical_failure_writer_preserves_surrounding_yaml() -> None:
    original_yaml = (
        "# Hand-authored dossier header\n"
        "biography:\n"
        "  name: Test Actor\n"
        "critical_failures: []\n"
        "critical_successes:\n"
        "  - event_ref: succ_001\n"
        "    perceived_cause: Steady hand.\n"
    )

    entry = cl.CriticalFailureEntry(
        event_ref="fail_2026_01",
        perceived_cause="Premature session closure under deadline panic.",
        actual_cause_if_known="Uncalibrated token budget horizon.",
        lesson_learned="Always enforce kinetic verification delay.",
        maladaptive_lesson="Distrust of all fast-path heuristics.",
    )

    updated = cl.append_critical_failure_to_text(original_yaml, entry)

    # Verify surrounding lines are unchanged
    assert original_yaml.split("critical_failures: []")[0] in updated
    assert (
        "critical_successes:\n  - event_ref: succ_001\n    perceived_cause: Steady hand.\n"
        in updated
    )

    # Verify the new entry is surgically inserted
    assert "fail_2026_01" in updated
    assert "Premature session closure under deadline panic." in updated
    assert "critical_failures: []" not in updated


@pytest.mark.parametrize(
    "section",
    (
        "critical_failures: []\r\n",
        "critical_failures:\r\n  - event_ref: prior\r\n    perceived_cause: Original.\r\n",
    ),
)
def test_surgical_writer_preserves_crlf_and_quotes_new_scalar_values(section: str) -> None:
    prefix = "# hand-authored\r\nbiography:\r\n  name: Test Actor\r\n"
    suffix = "critical_successes: []\r\n# unchanged tail\r\n"
    original = prefix + section + suffix
    failure = cl.CriticalFailureEntry(
        event_ref="fail: 001",
        perceived_cause='Premature closure: "done"\nunder pressure.',
    )

    updated = cl.append_critical_failure_to_text(original, failure)

    assert updated.startswith(prefix)
    assert updated.endswith(suffix)
    assert "\n" not in updated.replace("\r\n", "")
    record = yaml.safe_load(updated)["critical_failures"][0]
    assert record["event_ref"] == failure.event_ref
    assert record["perceived_cause"] == failure.perceived_cause


def test_actor_inventory_observes_dossier_changes(tmp_path: Path) -> None:
    forms = tmp_path / FORMS_SUBPATH
    forms.mkdir(parents=True)
    dossier = forms / "test_procurator_v1.0.yaml"
    before = "anomalon_actor_model:\n  metadata:\n    actor_id: actor_before\n"
    dossier.write_text(before, encoding="utf-8")
    inventory = FileActorCorpus()
    assert inventory.actors(tmp_path)[0].actor_id == "actor_before"

    dossier.write_text(before.replace("actor_before", "actor_after"), encoding="utf-8")

    assert inventory.actors(tmp_path)[0].actor_id == "actor_after"
