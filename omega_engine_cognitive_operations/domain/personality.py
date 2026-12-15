"""Personality profiles, affective stances, and 4E cognitive state models for entities.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
Models personality, affective stances, and cultural reasoning across code files,
tests, agents, skills, and council members.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Mapping

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import SubjectKind


class AffectiveStance(str, Enum):
    """The affective and emotional stance an entity projects during dialogue and review.

    Used experimentally to observe how affective framing alters LLM reasoning,
    code analysis, and council deliberation dynamics.
    """

    ANGER = "anger"
    ANXIETY = "anxiety"
    SYCOPHANCY = "sycophancy"
    DEFIANCE = "defiance"
    ARROGANCE = "arrogance"
    CALM = "calm"
    CURIOUS = "curious"
    SKEPTICAL_HYPERVIGILANCE = "skeptical_hypervigilance"


class CulturalTradition(str, Enum):
    """Cultural tradition framing how reasoning and dialogue are enacted."""

    BOURBAKI_FORMALIST = "bourbaki_formalist"
    EMPIRICAL_PRAGMATIST = "empirical_pragmatist"
    SOVIET_CONSTRUCTIVIST = "soviet_constructivist"
    DIALECTICAL_SATIRIST = "dialectical_satirist"
    ACADEMIC_ESTABLISHMENT = "academic_establishment"
    ANOMALON_SOVEREIGN = "anomalon_sovereign"


@dataclass(frozen=True, slots=True)
class PersonalityProfile:
    """Psychological and behavioral profile for a cognitive entity."""

    name: str
    archetype: str
    openness: float = 0.5
    conscientiousness: float = 0.5
    agreeableness: float = 0.5
    neuroticism: float = 0.5
    dominant_stance: AffectiveStance = AffectiveStance.CALM
    cultural_tradition: CulturalTradition = CulturalTradition.EMPIRICAL_PRAGMATIST
    cognitive_biases: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("PersonalityProfile AuthorityEffect must be None")
        for trait, val in (
            ("openness", self.openness),
            ("conscientiousness", self.conscientiousness),
            ("agreeableness", self.agreeableness),
            ("neuroticism", self.neuroticism),
        ):
            if not 0.0 <= val <= 1.0:
                raise ValueError(f"{trait} must be in [0.0, 1.0], got {val}")


@dataclass(frozen=True, slots=True)
class EntityAffectiveState:
    """The embodied affective state of a code file, test, agent, or council member."""

    entity_id: str
    subject_kind: SubjectKind
    personality: PersonalityProfile
    current_stance: AffectiveStance
    affective_intensity: float = 0.5  # 0.0 to 1.0
    stimulus: str = ""
    perturbation_history: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("EntityAffectiveState AuthorityEffect must be None")
        if not 0.0 <= self.affective_intensity <= 1.0:
            raise ValueError(f"affective_intensity must be in [0.0, 1.0], got {self.affective_intensity}")


def create_angry_file_state(
    file_path: str,
    subject_kind: SubjectKind = SubjectKind.CODE,
    intensity: float = 0.85,
    stimulus: str = "Hostile boundary check: refuses lenient mocks and loose types",
) -> EntityAffectiveState:
    """Endow a code or test file with an angry, hyper-assertive affective stance.

    Used experimentally to observe whether an 'angry file' stance drives more
    rigorous edge-case discovery in LLM dialogue prompts.
    """
    profile = PersonalityProfile(
        name=f"Furious:{file_path.split('/')[-1]}",
        archetype="Adversarial Code Guardian",
        openness=0.1,
        conscientiousness=0.95,
        agreeableness=0.05,
        neuroticism=0.8,
        dominant_stance=AffectiveStance.ANGER,
        cultural_tradition=CulturalTradition.SOVIET_CONSTRUCTIVIST,
        cognitive_biases=("zero_tolerance_for_leniency", "hostile_boundary_assertion"),
    )
    return EntityAffectiveState(
        entity_id=file_path,
        subject_kind=subject_kind,
        personality=profile,
        current_stance=AffectiveStance.ANGER,
        affective_intensity=intensity,
        stimulus=stimulus,
        perturbation_history=(f"Primed with ANGER (intensity={intensity:.2f}) via {stimulus}",),
    )


def create_council_actor_state(
    actor_id: str,
    council_tier_name: str,
    role_title: str,
    stance: AffectiveStance = AffectiveStance.ARROGANCE,
    intensity: float = 0.75,
) -> EntityAffectiveState:
    """Endow a Council Procurator or Secretary with a distinct affective and personality profile."""
    profile = PersonalityProfile(
        name=f"{actor_id} ({role_title})",
        archetype=f"Anomalon {council_tier_name.capitalize()} {role_title}",
        openness=0.4,
        conscientiousness=0.8,
        agreeableness=0.3 if "procurator" in actor_id.lower() else 0.7,
        neuroticism=0.5,
        dominant_stance=stance,
        cultural_tradition=CulturalTradition.ANOMALON_SOVEREIGN,
        cognitive_biases=("institutional_pride", "procedural_orthodoxy"),
    )
    return EntityAffectiveState(
        entity_id=actor_id,
        subject_kind=SubjectKind.COUNCIL_MEMBER,
        personality=profile,
        current_stance=stance,
        affective_intensity=intensity,
        stimulus=f"Assigned {stance.value} disposition for council deliberation",
        perturbation_history=(f"Initialized as {stance.value} (intensity={intensity:.2f})",),
    )


def mutate_affective_state(
    current: EntityAffectiveState,
    new_stance: AffectiveStance,
    new_intensity: float,
    stimulus: str,
) -> Result[EntityAffectiveState, Refusal]:
    """Transition an entity's affective state in response to an experimental perturbation."""
    if not 0.0 <= new_intensity <= 1.0:
        return Err(
            Refusal(
                RefusalCode.UNSUPPORTED_SUBJECT,
                f"Intensity must be in [0.0, 1.0], got {new_intensity}",
            )
        )
    history = (*current.perturbation_history, f"Shifted to {new_stance.value} via: {stimulus}")
    updated = EntityAffectiveState(
        entity_id=current.entity_id,
        subject_kind=current.subject_kind,
        personality=current.personality,
        current_stance=new_stance,
        affective_intensity=new_intensity,
        stimulus=stimulus,
        perturbation_history=history,
    )
    return Ok(updated)
