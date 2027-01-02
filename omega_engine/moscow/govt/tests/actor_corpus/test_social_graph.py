"""The council social graph must be well-formed, replayable, and committed.

Each invariant here is paired with a mutation that breaks it, because a graph
check that has never been observed failing is a check nobody can trust. The
lineage acyclicity test matters most: mentor edges assert formation, and an
actor who transitively forms itself is the self-caused mind this graph exists
to eliminate.
"""

from __future__ import annotations

import pathlib

import pytest
import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    FORMS_SUBPATH,
    GRAPH_SUBPATH,
)
from omega_engine_governance.domain.actor_corpus import social_graph as sg
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.infrastructure.actor_corpus.social_graph import (
    render,
)
from omega_engine_governance.use_cases.actor_corpus.social_graph import build

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
FORMS = REPO_ROOT / FORMS_SUBPATH
ARTIFACT = REPO_ROOT / GRAPH_SUBPATH


@pytest.fixture(scope="module")
def built():
    graph, actors, findings = build(REPO_ROOT, corpus=FileActorCorpus())
    return graph, actors, findings


def test_corpus_is_present():
    assert FORMS.is_dir(), f"actor dossiers missing at {FORMS}"
    assert len(list(FORMS.glob("*.yaml"))) > 300


def test_graph_builds_without_findings(built):
    _, _, findings = built
    assert findings == [], "\n".join(findings)


def test_every_actor_has_ties(built):
    graph, actors, _ = built
    connected = {e.source for e in graph.edges} | {e.target for e in graph.edges}
    isolated = sorted({a.actor_id for a in actors} - connected)
    assert isolated == [], f"actors with no society: {isolated[:5]}"


def test_all_edges_reference_real_actors(built):
    graph, actors, _ = built
    ids = {a.actor_id for a in actors}
    dangling = sorted(
        {e.source for e in graph.edges if e.source not in ids}
        | {e.target for e in graph.edges if e.target not in ids}
    )
    assert dangling == []


def test_no_actor_is_tied_to_itself(built):
    graph, _, _ = built
    assert [e for e in graph.edges if e.source == e.target] == []


def test_lineage_is_acyclic(built):
    graph, _, _ = built
    assert sg._find_cycle(graph) == []


def test_cycle_detector_fires_when_a_cycle_exists(built):
    """Acyclicity above is only meaningful if this detector can fail."""
    graph, _, _ = built
    mentor = graph.directed("mentor")[0]
    poisoned = sg.Graph(
        edges=list(graph.edges)
        + [sg.Edge(mentor.target, mentor.source, "mentor", "injected inverse")],
        external_ancestors=dict(graph.external_ancestors),
    )
    cycle = sg._find_cycle(poisoned)
    assert cycle, "a mutual mentorship must be reported as a cycle"
    assert mentor.source in cycle and mentor.target in cycle


def test_validator_rejects_a_dangling_reference(built):
    graph, actors, _ = built
    poisoned = sg.Graph(
        edges=list(graph.edges)
        + [sg.Edge("actor_does_not_exist", actors[0].actor_id, "mentor", "injected")],
        external_ancestors=dict(graph.external_ancestors),
    )
    findings = sg.validate(poisoned, actors)
    assert any("is not an actor" in f for f in findings)


def test_validator_rejects_a_self_tie(built):
    graph, actors, _ = built
    who = actors[0].actor_id
    poisoned = sg.Graph(
        edges=list(graph.edges) + [sg.Edge(who, who, "mentor", "injected")],
        external_ancestors=dict(graph.external_ancestors),
    )
    findings = sg.validate(poisoned, actors)
    assert any("tied to itself" in f for f in findings)


def test_symmetric_edges_are_stored_once(built):
    graph, _, _ = built
    for kind in ("council_colleague", "role_guild"):
        pairs = {(e.source, e.target) for e in graph.directed(kind)}
        mirrored = [(s, t) for (s, t) in pairs if (t, s) in pairs]
        assert mirrored == [], f"{kind} stored in both directions: {mirrored[:3]}"


def test_build_is_deterministic():
    """Same corpus, same graph -- byte for byte, twice."""
    first, actors_a, _ = build(REPO_ROOT, corpus=FileActorCorpus())
    second, actors_b, _ = build(REPO_ROOT, corpus=FileActorCorpus())
    assert [e.as_dict() for e in first.edges] == [e.as_dict() for e in second.edges]
    assert render(first, actors_a) == render(second, actors_b)


def test_external_ancestry_excludes_the_placeholder(built):
    """`Historic Founders of the Domain` names nobody.

    313 dossiers carry it as their only mentor. Recording it as ancestry would
    dress an absence up as a lineage, which is the condition this graph exists
    to repair.
    """
    graph, _, _ = built
    for names in graph.external_ancestors.values():
        for name in names:
            assert "historic founders" not in name.lower()


def test_external_ancestors_are_not_cast_members(built):
    """Carnap can form an actor; nothing can propagate back to Carnap."""
    graph, actors, _ = built
    ids = {a.actor_id for a in actors}
    for actor_id, names in graph.external_ancestors.items():
        assert actor_id in ids
        for name in names:
            assert name not in ids


def test_mentor_edges_run_from_senior_to_junior(built):
    """The property that makes acyclicity structural rather than incidental."""
    graph, actors, _ = built
    order = {a.actor_id: i for i, a in enumerate(sg._total_order(actors))}
    for edge in graph.edges:
        if edge.kind in ("mentor", "anti_mentor"):
            assert order[edge.source] < order[edge.target], (
                f"{edge.kind} {edge.source} -> {edge.target} runs backwards"
            )


def test_anti_mentors_come_from_another_school(built):
    graph, actors, _ = built
    school = {a.actor_id: a.school for a in actors}
    for edge in graph.directed("anti_mentor"):
        assert school[edge.source] != school[edge.target]


def test_committed_artifact_matches_the_builder(built):
    """The artifact on disk is the graph, not a stale copy of an older one."""
    graph, actors, _ = built
    assert ARTIFACT.is_file(), (
        f"{ARTIFACT} is missing; run "
        "python -m omega_engine_governance.frontend.cli.council_social_graph_cli --write"
    )
    assert ARTIFACT.read_text(encoding="utf-8") == render(graph, actors), (
        "the committed social graph is out of date; rebuild it with --write"
    )


def test_artifact_declares_no_authority():
    doc = yaml.safe_load(ARTIFACT.read_text(encoding="utf-8"))
    assert doc["provenance"]["fictional"] is True
    assert doc["provenance"]["authority_effect"] == "None"
    assert doc["use_policy"]["authority"]["model_may_mint_real_world_authority"] is False
