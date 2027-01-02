"""Build council actor artifacts through injected inventory ports.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_governance.domain.actor_corpus.actor_skill_binding import (
    Binding,
    Unbound,
    build_bindings,
    validate,
)
from omega_engine_governance.domain.actor_corpus.ports import ActorCorpusPort
from omega_engine_governance.domain.actor_corpus.social_graph import Actor


def build(
    repo_root: Path, *, corpus: ActorCorpusPort
) -> tuple[list[Binding], list[Unbound], list[Actor], list[str], list[str]]:
    actors = corpus.actors(repo_root)
    skills = corpus.skills(repo_root)
    bound, unbound = build_bindings(actors, skills)
    return bound, unbound, actors, skills, validate(bound, unbound, actors, skills)
