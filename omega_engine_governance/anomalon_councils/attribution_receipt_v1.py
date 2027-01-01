"""Who acted, bound to evidence that they exist and that their lineage is real.

`EPIC-OE-PERSONA-001` deliverable 3: "Emit an `AttributionReceiptV1` binding each
produced artifact to the acting actor, its mentors, its anti-mentors, and the
skill invoked." Its acceptance criterion:

> `AttributionReceiptV1` resolves to a real actor, a real skill, and a lineage
> consistent with `ana_001_social_graph_v1.0.yaml`.
> *Decisive mutation:* record a mentor the graph does not contain -- the
> cross-check against the graph fails.

And its boundary, stated in the epic's non-goals: "Attribution establishes who
acted, not that the act was correct." So this type carries no verdict, no
approval, and no quality field, and refuses a payload offering one.

Lineage is checked against the graph rather than accepted from the caller. A
receipt that lists its own mentors is a claim; a receipt whose mentors are the
graph's `mentor` edges into that actor is a derivation. `from_actor` builds the
second kind.

**A naming split, found while building this.** The graph and the dossier corpus
each hold 317 actors, and 313 of them agree. The four that do not are the
Curious Council's seats: the graph calls them `cc_seat01_procurator`,
`cc_seat02_first_curator`, `cc_seat03_second_curator`, `cc_seat04_secretary`,
while the dossiers call them `curious_procurator`, `curious_first_curator`,
`curious_second_curator`, `curious_secretary`. The same four actors under two
identities, in L1, the apex intake.

That is not repaired here -- choosing which spelling is canonical is a
governance decision about actor identity. It is measured, and
`test_attribution_receipt.py` ratchets it so a fifth cannot appear quietly.

`AuthorityEffect: None`.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any, Mapping

import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    FORMS_SUBPATH,
    GRAPH_SUBPATH,
)

ROOT_DIR = Path(__file__).resolve().parents[2]
SOCIAL_GRAPH_PATH = ROOT_DIR / GRAPH_SUBPATH
DOSSIER_DIR = ROOT_DIR / FORMS_SUBPATH
SKILLS_DIR = ROOT_DIR / "omega_engine_operads" / "skills"

ATTRIBUTION_SCHEMA_V1 = "omega.persona.attribution-receipt.v1"
ACTOR_PREFIX = "actor_"
DOSSIER_SUFFIX = "_v1.0"

# Attribution says who acted. It does not say the act was correct, so there is
# no field for a verdict and a payload offering one is refused rather than
# ignored -- a dropped key would let a caller believe it recorded a judgement.
FORBIDDEN_ATTRIBUTION_KEYS = frozenset(
    {
        "accepted",
        "approved",
        "authority",
        "certified",
        "correct",
        "grade",
        "outcome",
        "pass",
        "quality",
        "score",
        "valid",
        "verdict",
    }
)


class AttributionError(RuntimeError):
    """A typed refusal. Attribution fails closed and names what did not resolve."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _digest(value: Any, label: str) -> str:
    if type(value) is not str or not value.startswith("sha256:") or len(value) != 71:
        raise AttributionError(
            "BAD_DIGEST", f"{label} must be a sha256: digest, got {value!r}"
        )
    return value


def _semantic_id(payload: Mapping[str, Any]) -> str:
    body = json.dumps(
        {"schema": ATTRIBUTION_SCHEMA_V1, **dict(payload)},
        ensure_ascii=False,
        allow_nan=False,
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(body).hexdigest()


def dossier_actor_ids(dossier_dir: Path | None = None) -> frozenset[str]:
    """Actor ids as the dossier corpus spells them."""
    directory = Path(dossier_dir) if dossier_dir is not None else DOSSIER_DIR
    if not directory.is_dir():
        raise AttributionError(
            "DOSSIERS_MISSING", f"dossier directory is missing: {directory}"
        )
    ids = set()
    for path in sorted(directory.glob("*.yaml")):
        stem = path.stem
        if stem.endswith(DOSSIER_SUFFIX):
            stem = stem[: -len(DOSSIER_SUFFIX)]
        ids.add(ACTOR_PREFIX + stem)
    if not ids:
        raise AttributionError("DOSSIERS_EMPTY", f"no dossiers found in {directory}")
    return frozenset(ids)


@lru_cache(maxsize=4)
def _load_graph(path_str: str) -> tuple[dict[str, Any], ...]:
    path = Path(path_str)
    if not path.is_file():
        raise AttributionError("GRAPH_MISSING", f"social graph is missing: {path}")
    document = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(document, dict) or "edges" not in document:
        raise AttributionError("GRAPH_MALFORMED", f"{path.name} declares no edges")
    edges = document["edges"]
    if not isinstance(edges, list) or not edges:
        raise AttributionError("GRAPH_EMPTY", f"{path.name} carries no edges")
    return tuple(edges)


def graph_actor_ids(graph_path: Path | None = None) -> frozenset[str]:
    """Actor ids as the social graph spells them."""
    edges = _load_graph(str(graph_path or SOCIAL_GRAPH_PATH))
    ids: set[str] = set()
    for edge in edges:
        ids.add(edge["source"])
        ids.add(edge["target"])
    return frozenset(ids)


def lineage_of(
    actor_id: str, kind: str, graph_path: Path | None = None
) -> tuple[str, ...]:
    """Sources of `kind` edges pointing at `actor_id`.

    `mentor` is "directed, acyclic; source formed target" and `anti_mentor` is
    "target defined itself against source", so in both cases the actor is the
    *target* and its lineage is the set of sources.
    """
    if kind not in {"mentor", "anti_mentor"}:
        raise AttributionError("BAD_EDGE_KIND", f"{kind!r} is not a lineage edge kind")
    edges = _load_graph(str(graph_path or SOCIAL_GRAPH_PATH))
    return tuple(
        sorted(
            edge["source"]
            for edge in edges
            if edge.get("kind") == kind and edge.get("target") == actor_id
        )
    )


def skill_names(skills_dir: Path | None = None) -> frozenset[str]:
    directory = Path(skills_dir) if skills_dir is not None else SKILLS_DIR
    if not directory.is_dir():
        raise AttributionError(
            "SKILLS_MISSING", f"skill directory is missing: {directory}"
        )
    return frozenset(p.parent.name for p in directory.glob("*/SKILL.md"))


def actors_absent_from_dossiers(
    graph_path: Path | None = None, dossier_dir: Path | None = None
) -> tuple[str, ...]:
    """Graph actors the dossier corpus does not name.

    Four, at the time of writing, and all four are Curious Council seats the two
    sources spell differently. Reported rather than reconciled: choosing which
    spelling is canonical decides actor identity, which is a governance matter.
    """
    return tuple(
        sorted(graph_actor_ids(graph_path) - dossier_actor_ids(dossier_dir))
    )


def actors_absent_from_graph(
    graph_path: Path | None = None, dossier_dir: Path | None = None
) -> tuple[str, ...]:
    """Dossier actors that appear on no edge."""
    return tuple(
        sorted(dossier_actor_ids(dossier_dir) - graph_actor_ids(graph_path))
    )


@dataclass(frozen=True, slots=True)
class AttributionReceiptV1:
    """Binds an artifact to the actor who produced it, and to their lineage."""

    artifact_digest: str
    actor_id: str
    skill_name: str
    mentors: tuple[str, ...]
    anti_mentors: tuple[str, ...]
    authority_effect: str = "None"
    schema_version: str = ATTRIBUTION_SCHEMA_V1
    receipt_id: str = ""

    def __post_init__(self) -> None:
        _digest(self.artifact_digest, "artifact_digest")
        if not self.actor_id.startswith(ACTOR_PREFIX):
            raise AttributionError(
                "BAD_ACTOR_ID", f"actor_id must start with {ACTOR_PREFIX!r}"
            )
        if type(self.skill_name) is not str or not self.skill_name:
            raise AttributionError("BAD_SKILL", "skill_name must be a nonempty string")
        for label, value in (("mentors", self.mentors), ("anti_mentors", self.anti_mentors)):
            if type(value) is not tuple:
                raise AttributionError("BAD_LINEAGE", f"{label} must be an exact tuple")
            if len(set(value)) != len(value):
                raise AttributionError("BAD_LINEAGE", f"{label} contains duplicates")
        if self.authority_effect != "None":
            raise AttributionError(
                "AUTHORITY", "attribution authority_effect must be None"
            )
        if self.schema_version != ATTRIBUTION_SCHEMA_V1:
            raise AttributionError("SCHEMA", "unsupported attribution schema")
        expected = _semantic_id(self._payload())
        if self.receipt_id and self.receipt_id != expected:
            raise AttributionError(
                "RECEIPT_ID", "receipt_id does not match canonical content"
            )
        object.__setattr__(self, "receipt_id", expected)

    @classmethod
    def from_actor(
        cls,
        artifact_digest: str,
        actor_id: str,
        skill_name: str,
        *,
        graph_path: Path | None = None,
        dossier_dir: Path | None = None,
        skills_dir: Path | None = None,
    ) -> "AttributionReceiptV1":
        """Build a receipt, deriving lineage from the graph rather than trusting it.

        The actor must have a dossier, the skill must have a package, and the
        mentors and anti-mentors are read off the graph's edges. A caller cannot
        supply a lineage at all through this path, so it cannot supply a wrong
        one.
        """
        known_actors = dossier_actor_ids(dossier_dir)
        if actor_id not in known_actors:
            raise AttributionError(
                "UNKNOWN_ACTOR",
                f"{actor_id} has no dossier; attribution to an actor that does "
                "not exist is not attribution",
            )
        known_skills = skill_names(skills_dir)
        if skill_name not in known_skills:
            raise AttributionError(
                "UNKNOWN_SKILL", f"{skill_name!r} is not a skill package"
            )
        return cls(
            artifact_digest=artifact_digest,
            actor_id=actor_id,
            skill_name=skill_name,
            mentors=lineage_of(actor_id, "mentor", graph_path),
            anti_mentors=lineage_of(actor_id, "anti_mentor", graph_path),
        )

    @classmethod
    def from_mapping(cls, data: Mapping[str, Any]) -> "AttributionReceiptV1":
        """Parse a payload, refusing any field that asserts correctness."""
        if not isinstance(data, Mapping):
            raise AttributionError("BAD_PAYLOAD", "attribution payload must be a mapping")
        smuggled = sorted(FORBIDDEN_ATTRIBUTION_KEYS & set(data))
        if smuggled:
            raise AttributionError(
                "VERDICT_SMUGGLED",
                "attribution establishes who acted, not that the act was "
                "correct; may not carry: " + ", ".join(smuggled),
            )
        return cls(
            artifact_digest=data["artifact_digest"],
            actor_id=data["actor_id"],
            skill_name=data["skill_name"],
            mentors=tuple(data.get("mentors", ())),
            anti_mentors=tuple(data.get("anti_mentors", ())),
            authority_effect=data.get("authority_effect", "None"),
            schema_version=data.get("schema_version", ATTRIBUTION_SCHEMA_V1),
            receipt_id=data.get("receipt_id", ""),
        )

    def verify_lineage(
        self, graph_path: Path | None = None
    ) -> "AttributionReceiptV1":
        """Cross-check recorded lineage against the graph, or refuse.

        This is the acceptance criterion's decisive mutation made executable: a
        mentor the graph does not contain fails here.
        """
        for kind, recorded in (
            ("mentor", self.mentors),
            ("anti_mentor", self.anti_mentors),
        ):
            actual = set(lineage_of(self.actor_id, kind, graph_path))
            unsupported = sorted(set(recorded) - actual)
            if unsupported:
                raise AttributionError(
                    "LINEAGE_NOT_IN_GRAPH",
                    f"{self.actor_id} has no {kind} edge from: "
                    + ", ".join(unsupported),
                )
        return self

    def _payload(self) -> dict[str, Any]:
        return {
            "actor_id": self.actor_id,
            "anti_mentors": list(self.anti_mentors),
            "artifact_digest": self.artifact_digest,
            "authority_effect": self.authority_effect,
            "mentors": list(self.mentors),
            "schema_version": self.schema_version,
            "skill_name": self.skill_name,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "receipt_id": self.receipt_id}


__all__ = [
    "ATTRIBUTION_SCHEMA_V1",
    "AttributionError",
    "AttributionReceiptV1",
    "FORBIDDEN_ATTRIBUTION_KEYS",
    "actors_absent_from_dossiers",
    "actors_absent_from_graph",
    "dossier_actor_ids",
    "graph_actor_ids",
    "lineage_of",
    "skill_names",
]
