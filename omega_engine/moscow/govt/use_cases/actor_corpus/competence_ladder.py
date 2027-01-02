"""Build council actor artifacts through injected inventory ports.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_governance.domain.actor_corpus.competence_ladder import (
    assign_competence_stage,
    check_role_independence,
)
from omega_engine_governance.domain.actor_corpus.ports import ActorCorpusPort
from omega_engine_governance.domain.actor_corpus.social_graph import Actor


def build(repo_root: Path, *, corpus: ActorCorpusPort) -> tuple[dict[str, str], list[Actor]]:
    """Build the competence ladder for all actors in the forms corpus."""
    actors = corpus.actors(repo_root)
    ladder = {a.actor_id: assign_competence_stage(a.actor_id) for a in actors}
    check_role_independence(ladder, actors)
    return ladder, actors
