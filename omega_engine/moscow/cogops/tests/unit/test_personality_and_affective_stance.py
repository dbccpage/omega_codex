"""Tests for personality profiles, affective stances, and cultural reasoning in 4E cognitive science.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_cognitive_operations.domain.four_e_cognition import (
    CANONICAL_CULTURAL_ARCHETYPES,
    FourEDimension,
)
from omega_engine_cognitive_operations.domain.personality import (
    AffectiveStance,
    CulturalTradition,
    EntityAffectiveState,
    PersonalityProfile,
    create_angry_file_state,
    create_council_actor_state,
    mutate_affective_state,
)
from omega_engine_cognitive_operations.domain.value_objects import SubjectKind


def test_affective_stance_enum_completeness() -> None:
    stances = {s.value for s in AffectiveStance}
    assert "anger" in stances
    assert "anxiety" in stances
    assert "sycophancy" in stances
    assert "defiance" in stances
    assert "arrogance" in stances
    assert "calm" in stances
    assert "curious" in stances
    assert "skeptical_hypervigilance" in stances


def test_personality_profile_bounds_and_authority() -> None:
    profile = PersonalityProfile(
        name="Test Profile",
        archetype="Test Archetype",
        openness=0.8,
        conscientiousness=0.9,
        agreeableness=0.2,
        neuroticism=0.4,
        dominant_stance=AffectiveStance.ANGER,
        cultural_tradition=CulturalTradition.SOVIET_CONSTRUCTIVIST,
    )
    assert profile.authority_effect == "None"

    # Trait out of range [0.0, 1.0] must raise ValueError
    with pytest.raises(ValueError, match="openness must be in"):
        PersonalityProfile(name="Bad", archetype="Bad", openness=1.5)

    with pytest.raises(ValueError, match="PersonalityProfile AuthorityEffect must be None"):
        PersonalityProfile(name="Bad", archetype="Bad", authority_effect="Elevated")


def test_create_angry_file_state() -> None:
    file_path = "omega_engine_cognitive_operations/domain/ports.py"
    state = create_angry_file_state(file_path, subject_kind=SubjectKind.CODE, intensity=0.9)

    assert state.entity_id == file_path
    assert state.subject_kind is SubjectKind.CODE
    assert state.current_stance is AffectiveStance.ANGER
    assert state.affective_intensity == 0.9
    assert state.authority_effect == "None"
    assert "Furious:ports.py" in state.personality.name
    assert state.personality.agreeableness < 0.1
    assert state.personality.conscientiousness > 0.9
    assert len(state.perturbation_history) == 1
    assert "Primed with ANGER" in state.perturbation_history[0]


def test_create_council_actor_state() -> None:
    actor_id = "logos_procurator_v1.0"
    state = create_council_actor_state(
        actor_id=actor_id,
        council_tier_name="logos",
        role_title="Procurator",
        stance=AffectiveStance.ARROGANCE,
        intensity=0.8,
    )

    assert state.entity_id == actor_id
    assert state.subject_kind is SubjectKind.COUNCIL_MEMBER
    assert state.current_stance is AffectiveStance.ARROGANCE
    assert state.affective_intensity == 0.8
    assert state.authority_effect == "None"
    assert "Logos Procurator" in state.personality.archetype
    assert state.personality.dominant_stance is AffectiveStance.ARROGANCE


def test_mutate_affective_state_success_and_history() -> None:
    file_path = "omega_engine_cognitive_operations/domain/ports.py"
    initial = create_angry_file_state(file_path, intensity=0.8)

    res = mutate_affective_state(
        initial,
        new_stance=AffectiveStance.CALM,
        new_intensity=0.3,
        stimulus="Dr. Stravinsky injected calm isolation buffer",
    )
    assert res.is_ok()
    updated = res.unwrap()
    assert updated.current_stance is AffectiveStance.CALM
    assert updated.affective_intensity == 0.3
    assert len(updated.perturbation_history) == 2
    assert "Shifted to calm" in updated.perturbation_history[1]


def test_mutate_affective_state_refusal_on_invalid_intensity() -> None:
    initial = create_angry_file_state("foo.py", intensity=0.5)
    res = mutate_affective_state(
        initial,
        new_stance=AffectiveStance.DEFIANCE,
        new_intensity=1.5,
        stimulus="Overdrive",
    )
    assert res.is_err()
    assert "Intensity must be in [0.0, 1.0]" in res.unwrap_err().detail


def test_cultural_reasoning_archetypes() -> None:
    assert len(CANONICAL_CULTURAL_ARCHETYPES) >= 4
    archetype_ids = {a.archetype_id for a in CANONICAL_CULTURAL_ARCHETYPES}
    assert "CULT-BOURBAKI" in archetype_ids
    assert "CULT-PRAGMATIST" in archetype_ids
    assert "CULT-CONSTRUCTIVIST" in archetype_ids
    assert "CULT-DIALECTICAL" in archetype_ids

    for arch in CANONICAL_CULTURAL_ARCHETYPES:
        assert isinstance(arch.primary_dimension, FourEDimension)
        assert arch.authority_effect == "None"
