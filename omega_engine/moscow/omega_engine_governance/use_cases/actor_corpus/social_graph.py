"""Build council actor artifacts through injected inventory ports.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_governance.domain.actor_corpus.ports import ActorCorpusPort
from omega_engine_governance.domain.actor_corpus.social_graph import (
    Actor,
    Graph,
    build_graph,
    validate,
)


def build(repo_root: Path, *, corpus: ActorCorpusPort) -> tuple[Graph, list[Actor], list[str]]:
    actors, ancestors = corpus.corpus(repo_root)
    graph = build_graph(actors, ancestors)
    return graph, actors, validate(graph, actors)
