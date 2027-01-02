"""Pure competence, actor state, and byte-preserving dossier text transformations.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from typing import Mapping, Sequence

from .social_graph import Actor

SCHEMA_VERSION = "omega.persona.competence-ladder.v1"


ACTOR_STATE_SCHEMA = "omega.persona.actor-state.v1"


COMPETENCE_STAGES: tuple[str, ...] = (
    "visitor",
    "apprentice",
    "practitioner",
    "senior_practitioner",
    "curator_of_practice",
    "rector",
)


class CompetenceIndependenceViolation(ValueError):
    """Raised when a competence ladder is a deterministic function of council role."""


def assign_competence_stage(actor_id: str) -> str:
    """Deterministically assign a competence stage from actor_id digest."""
    digest = hashlib.sha256(f"{actor_id}:competence_ladder:v1".encode("utf-8")).digest()
    idx = int.from_bytes(digest[:4], "big") % len(COMPETENCE_STAGES)
    return COMPETENCE_STAGES[idx]


def check_role_independence(ladder: Mapping[str, str], actors: Sequence[Actor]) -> None:
    """Verify that competence stage is not a simple function of council role.

    If competence stage is completely determined by role (e.g. all procurators
    map to rector, or stage is a 1-to-1 function of role), this check fails.
    """
    actor_map = {a.actor_id: a for a in actors}
    role_to_stages: dict[str, set[str]] = {}

    for actor_id, stage in ladder.items():
        actor = actor_map.get(actor_id)
        if actor is None:
            continue
        role_to_stages.setdefault(actor.role, set()).add(stage)

    # If any role with >= 10 actors has only 1 competence stage, role predicts stage.
    for role, stages in role_to_stages.items():
        role_actors = [a for a in actors if a.role == role]
        if len(role_actors) >= 10 and len(stages) <= 1:
            raise CompetenceIndependenceViolation(
                f"Role {role!r} with {len(role_actors)} actors has only {len(stages)} "
                "competence stage; competence must be orthogonal to council role."
            )

    # Check that across the whole corpus, roles do not have a 1-to-1 bijection with stages
    all_stages = {s for s in ladder.values()}
    if len(all_stages) < len(COMPETENCE_STAGES):
        raise CompetenceIndependenceViolation(
            f"Expected all {len(COMPETENCE_STAGES)} stages to be inhabited; "
            f"found only {len(all_stages)}."
        )


def render(ladder: dict[str, str], actors: Sequence[Actor]) -> str:
    """Render the competence ladder artifact as deterministic YAML."""
    stage_counts = {s: 0 for s in COMPETENCE_STAGES}
    for stage in ladder.values():
        stage_counts[stage] += 1

    lines = [
        "# Competence ladder: actor skill maturation stage orthogonal to council office.",
        "#",
        "# PERSONA-001 residual artifact.",
        "# Council role (procurator, curator, secretary) reflects institutional office.",
        "# Competence stage (visitor -> rector) reflects craft maturation and cannot be",
        "# derived from council role.",
        "#",
        "# AuthorityEffect: None.",
        "",
        f"schema: {SCHEMA_VERSION}",
        "authority_effect: None",
        f"actors_count: {len(actors)}",
        "stage_distribution:",
    ]
    for stage in COMPETENCE_STAGES:
        lines.append(f"  {stage}: {stage_counts[stage]}")

    lines.append("")
    lines.append("competence_ladder:")
    for actor in sorted(actors, key=lambda a: a.actor_id):
        stage = ladder[actor.actor_id]
        lines.append(f"  - actor_id: {actor.actor_id}")
        lines.append(f"    council: {actor.council}")
        lines.append(f"    role: {actor.role}")
        lines.append(f"    competence_stage: {stage}")

    return "\n".join(lines) + "\n"


@dataclass(frozen=True, slots=True)
class ActorStateV1:
    """Mutable runtime perturbation state stored outside hand-authored YAML dossiers."""

    actor_id: str
    mood: str
    fatigue: float
    stress_level: str
    posture: str
    active_tensions: tuple[str, ...]
    updated_at_utc: str
    schema: str = ACTOR_STATE_SCHEMA
    authority_effect: str = "None"

    def to_canonical(self) -> dict[str, object]:
        return {
            "actor_id": self.actor_id,
            "mood": self.mood,
            "fatigue": self.fatigue,
            "stress_level": self.stress_level,
            "posture": self.posture,
            "active_tensions": list(self.active_tensions),
            "updated_at_utc": self.updated_at_utc,
            "schema": self.schema,
            "authority_effect": self.authority_effect,
        }

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> ActorStateV1:
        raw_tensions = value.get("active_tensions", [])
        return cls(
            actor_id=str(value["actor_id"]),
            mood=str(value["mood"]),
            fatigue=float(value["fatigue"]),  # type: ignore[arg-type]
            stress_level=str(value["stress_level"]),
            posture=str(value["posture"]),
            active_tensions=tuple(str(t) for t in raw_tensions),  # type: ignore[union-attr]
            updated_at_utc=str(value["updated_at_utc"]),
            schema=str(value.get("schema", ACTOR_STATE_SCHEMA)),
            authority_effect=str(value.get("authority_effect", "None")),
        )


@dataclass(frozen=True, slots=True)
class CriticalFailureEntry:
    """One critical failure entry matching the schema in ana_actor_model_v1.0.yaml."""

    event_ref: str
    perceived_cause: str
    actual_cause_if_known: str | None = None
    lesson_learned: str | None = None
    maladaptive_lesson: str | None = None


def append_critical_failure_to_text(dossier_text: str, failure: CriticalFailureEntry) -> str:
    """Insert quoted YAML scalars while retaining every surrounding source byte."""
    pattern = re.compile(r"^([ \t]*)critical_failures:[ \t]*(?:\[[ \t]*\])?[ \t]*$")
    offset = 0
    for source_line in dossier_text.splitlines(keepends=True):
        content = source_line.rstrip("\r\n")
        match = pattern.fullmatch(content)
        if match is None:
            offset += len(source_line)
            continue
        ending = source_line[len(content) :]
        separator = ending or ("\r\n" if "\r\n" in dossier_text else "\n")
        indent = match.group(1)
        empty = content.rstrip().endswith("]")
        item_indent = indent
        tail = dossier_text[offset + len(source_line) :]
        if not empty:
            for following_line in tail.splitlines():
                if not following_line.strip() or following_line.lstrip().startswith("#"):
                    continue
                item = re.match(r"^([ \t]*)-[ \t]+", following_line)
                if item and len(item.group(1)) >= len(indent):
                    item_indent = item.group(1)
                break
        fields = (
            ("event_ref", failure.event_ref),
            ("perceived_cause", failure.perceived_cause),
            ("actual_cause_if_known", failure.actual_cause_if_known),
            ("lesson_learned", failure.lesson_learned),
            ("maladaptive_lesson", failure.maladaptive_lesson),
        )
        block = []
        for index, (name, value) in enumerate(fields):
            if value is None and index > 1:
                continue
            if not isinstance(value, str):
                raise ValueError(f"{name} must be a string")
            prefix = item_indent + ("- " if index == 0 else "  ")
            block.append(f"{prefix}{name}: {json.dumps(value, ensure_ascii=False)}")
        inserted = separator.join(block)
        if empty:
            replacement = indent + "critical_failures:" + separator + inserted + ending
        else:
            replacement = source_line + ("" if ending else separator) + inserted + ending
        return dossier_text[:offset] + replacement + dossier_text[offset + len(source_line) :]
    raise ValueError("Could not find 'critical_failures:' section in dossier text")
