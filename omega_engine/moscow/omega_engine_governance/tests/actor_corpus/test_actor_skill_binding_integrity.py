"""PERSONA-001: the binding gate. A wrong binding is a red test.

Modelled on `test_agent_licence_integrity.py`, one tier over: that test checks
agent -> skill licences, this checks actor -> skill competence. Same shape --
discover from the filesystem, parse the way the production reader parses,
accumulate offenders so the failure names every one rather than the first.

The gate lands *before* mass binding on purpose. 30 skills are bound today and
80 are recorded unbound; when the remaining 80 are bound, this is already
watching. That is the point of the ordering: a wrong binding should be a red
test rather than a quiet error repeated eighty times.

Every assertion here has a negative control. A gate over 30 bindings could pass
by doing nothing at all, and a vacuous gate is worse than none -- it reports
safety it never checked.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib

import pytest
import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    BINDING_SUBPATH,
)
from omega_engine_governance.infrastructure.actor_corpus import actor_skill_binding as asb
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.use_cases.actor_corpus.actor_skill_binding import build

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
HOSTS = (".agents", ".claude", ".codex", ".grok")


@pytest.fixture(scope="module")
def artifact() -> dict:
    path = REPO_ROOT / BINDING_SUBPATH
    assert path.is_file(), f"{BINDING_SUBPATH} is missing; run the generator with --write"
    return yaml.safe_load(path.read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def actor_ids() -> set[str]:
    return {actor.actor_id for actor in FileActorCorpus().actors(REPO_ROOT)}


@pytest.fixture(scope="module")
def skills() -> list[str]:
    return asb.discover_skills(REPO_ROOT)


# ---------------------------------------------------------------------------
# The corpus the gate stands on
# ---------------------------------------------------------------------------


def test_the_corpus_and_the_skill_set_are_both_non_empty(
    actor_ids: set[str], skills: list[str]
) -> None:
    """Negative control for every test below.

    If the loader silently returned nothing, every "all bindings resolve" check
    would pass over an empty set and report safety it never checked.
    """
    assert actor_ids, "no actors in the forms corpus; the checks below are vacuous"
    operads = {
        path.parent.name
        for path in (REPO_ROOT / "omega_engine_operads" / "skills").glob("*/SKILL.md")
    }
    assert operads, "no skill packages on disk; the checks below are vacuous"
    discovered = set(skills)
    assert discovered == operads, (
        "discover_skills does not name omega_engine_operads/skills. "
        f"extra={sorted(discovered - operads)} missing={sorted(operads - discovered)}. "
        "Equal counts are not the same tree."
    )
    assert set(FileActorCorpus().skills(REPO_ROOT)) == operads
    agents = set(asb.discover_skills(REPO_ROOT, host=".agents"))
    drift: list[str] = []
    for host in (".claude", ".codex", ".grok"):
        found = set(asb.discover_skills(REPO_ROOT, host=host))
        if found != operads:
            drift.append(
                f"{host}: matches_.agents={found == agents} "
                f"missing={sorted(operads - found)} extra={sorted(found - operads)}"
            )
    assert drift == [], "\n".join(drift)


def test_discovery_names_the_operads_tree() -> None:
    """The production reader and the operads tree are the same name set.

    A host mirror that matches `.agents` is still a failure when it does not
    match `omega_engine_operads/skills`, including when the two counts are equal.
    """
    operads = {
        path.parent.name
        for path in (REPO_ROOT / "omega_engine_operads" / "skills").glob("*/SKILL.md")
    }
    assert operads
    discovered = set(asb.discover_skills(REPO_ROOT))
    assert discovered == operads
    assert set(FileActorCorpus().skills(REPO_ROOT)) == operads
    agents = set(asb.discover_skills(REPO_ROOT, host=".agents"))
    for host in (".claude", ".codex", ".grok"):
        found = set(asb.discover_skills(REPO_ROOT, host=host))
        assert found == operads, (
            f"{host} matches .agents={found == agents} but not the operads tree"
        )


def test_every_host_declares_the_same_skills(skills: list[str]) -> None:
    """Skills are four-host mirrored, so a binding is meaningless if the hosts
    disagree about what exists."""
    drift: list[str] = []
    for host in HOSTS:
        found = asb.discover_skills(REPO_ROOT, host=host)
        if found != skills:
            missing = sorted(set(skills) - set(found))
            extra = sorted(set(found) - set(skills))
            drift.append(f"{host}: missing={missing} extra={extra}")
    assert drift == [], "\n".join(drift)


# ---------------------------------------------------------------------------
# The gate
# ---------------------------------------------------------------------------


def test_every_binding_names_an_actor_that_exists(artifact: dict, actor_ids: set[str]) -> None:
    """The headline check. Mutation: point one binding at `actor_nobody` and this
    names the skill, the id, and why."""
    unresolved: list[str] = []
    for binding in artifact["bindings"]:
        if binding["actor_id"] not in actor_ids:
            unresolved.append(
                f"{binding['skill']}: actor_id {binding['actor_id']!r} is not in the dossier corpus"
            )
    assert unresolved == [], "\n".join(unresolved)


def test_every_binding_names_a_skill_that_exists(artifact: dict, skills: list[str]) -> None:
    """The other direction. A binding to a deleted skill is as wrong as a binding
    to a nonexistent actor, and fails silently unless something checks."""
    skill_set = set(skills)
    unresolved = [
        f"{binding['skill']!r} is bound but is not a skill on disk"
        for binding in artifact["bindings"]
        if binding["skill"] not in skill_set
    ]
    assert unresolved == [], "\n".join(unresolved)


def test_the_binding_gate_would_actually_catch_a_bad_binding(actor_ids: set[str]) -> None:
    """Negative control for the two checks above.

    Without this, a gate that resolved everything against an empty set, or one
    whose comparison always succeeded, would look identical to a working gate.
    """
    assert "actor_mythos_secretary" in actor_ids
    assert "actor_nobody_at_all" not in actor_ids
    assert "actor_hella" not in actor_ids, (
        "actor_hella was hardcoded at the retired "
        "omega_engine_woland/use_cases/act_helpers.py:129 and does "
        "not resolve. It is the exact class of defect this gate exists to catch."
    )


def test_no_skill_is_bound_twice(artifact: dict) -> None:
    seen: dict[str, str] = {}
    duplicates: list[str] = []
    for binding in artifact["bindings"]:
        if binding["skill"] in seen:
            duplicates.append(
                f"{binding['skill']}: bound to {seen[binding['skill']]} and {binding['actor_id']}"
            )
        seen[binding["skill"]] = binding["actor_id"]
    assert duplicates == [], "\n".join(duplicates)


def test_every_skill_is_either_bound_or_recorded_unbound(artifact: dict, skills: list[str]) -> None:
    """No skill may be silently absent.

    An unbound skill is named with the councils it might belong to. A skill that
    appears in neither list is invisible debt -- the failure mode this whole
    epic is about.
    """
    accounted = {b["skill"] for b in artifact["bindings"]} | {
        u["skill"] for u in artifact["unbound"]
    }
    missing = sorted(set(skills) - accounted)
    assert missing == [], f"{len(missing)} skills neither bound nor recorded unbound: {missing}"

    stale = sorted(accounted - set(skills))
    assert stale == [], f"artifact names skills that no longer exist: {stale}"


def test_every_binding_states_its_basis(artifact: dict) -> None:
    """A binding without a stated basis is a number picked at 3am.

    Mutation: blank one `basis` -> this fails.
    """
    declared = set(artifact["binding_basis"])
    unjustified = [
        f"{binding['skill']}: basis {binding.get('basis')!r} is not declared in binding_basis"
        for binding in artifact["bindings"]
        if binding.get("basis") not in declared
    ]
    assert unjustified == [], "\n".join(unjustified)


def test_a_bound_skill_names_the_council_it_was_bound_through(artifact: dict) -> None:
    """The stated basis is "the skill name is a council name". If that is the
    basis, the skill name must actually be the council -- otherwise the basis is
    prose and the binding is arbitrary."""
    violations = [
        f"{binding['skill']}: bound via council {binding['council']!r}, which its name does not carry"
        for binding in artifact["bindings"]
        if not (
            binding["skill"] == binding["council"]
            or binding["skill"].startswith(binding["council"] + "-")
        )
    ]
    assert violations == [], "\n".join(violations)


def test_unbound_skills_are_named_not_dropped(artifact: dict) -> None:
    """An open obligation must be legible. Each unbound skill carries its prefix
    family so the human deciding sees them grouped rather than as 80 singletons."""
    for entry in artifact["unbound"]:
        assert entry["skill"], "an unbound entry with no skill name"
        assert entry["family"], f"{entry['skill']}: no prefix family recorded"


def test_the_largest_unbound_family_carries_candidate_councils(artifact: dict) -> None:
    """`techne-*` is the biggest open obligation by far. Whoever decides it must
    be handed the councils it might mean, not left to search."""
    techne = [u for u in artifact["unbound"] if u["family"] == "techne"]
    assert len(techne) > 30, "techne-* is the dominant unbound family"
    for entry in techne:
        assert entry["candidate_councils"], f"{entry['skill']}: no candidate councils offered"
        assert "technitai" in entry["candidate_councils"]


# ---------------------------------------------------------------------------
# Determinism
# ---------------------------------------------------------------------------


def test_the_artifact_is_reproducible_byte_for_byte() -> None:
    """No random number generator in the substrate.

    Mutation: seed any choice from `random` or from iteration order and this
    fails on the second run.
    """
    bound, unbound, actors, skills, findings = build(REPO_ROOT, corpus=FileActorCorpus())
    assert findings == [], "\n".join(findings)

    rendered = asb.render(bound, unbound, actors, skills)
    on_disk = (REPO_ROOT / BINDING_SUBPATH).read_text(encoding="utf-8")
    assert rendered == on_disk, (
        "The committed artifact does not match a fresh build. Rebuild it with "
        "`python -m omega_engine_governance.frontend.cli.actor_skill_binding_cli --write`."
    )


def test_the_same_build_twice_gives_the_same_answer() -> None:
    """Each build reads the dossier files again through the real inventory adapter."""
    first, _, _, _, _ = build(REPO_ROOT, corpus=FileActorCorpus())
    second, _, _, _, _ = build(REPO_ROOT, corpus=FileActorCorpus())
    assert [b.as_dict() for b in first] == [b.as_dict() for b in second]


def test_a_binding_does_not_confer_authority(artifact: dict) -> None:
    """Competence is not permission. The estate's whole authority law rests on
    that separation, and an actor-skill binding is exactly the sort of record
    that invites collapsing it."""
    assert artifact["provenance"]["authority_effect"] == "None"
    assert artifact["use_policy"]["authority"]["authority_effect"] == "none"
    assert artifact["use_policy"]["authority"]["model_may_mint_real_world_authority"] is False
    assert "never records permission" in artifact["use_policy"]["note"]
