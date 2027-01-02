"""WOLAND-001: every scene location resolves, or says where it went.

`scenes.yaml` is the Master and Margarita stage: Moscow is played by the
repository, and each scene names the directory it is set in. Seven of ten scene
locations and five of seven location mappings pointed at paths that do not
exist. Five test files already touch scenes.yaml and not one of them checked a
path -- the only location assertion in the estate was `assert "location" in s`.

The rule these tests enforce:

    A location is either a path that resolves on disk, or it carries an explicit
    disposition prefix -- `CODA:` for content that moved out to the frozen CODA repository, or
    `UNRESOLVED:` for content with no known successor -- together with a
    `location_note` saying so.

A scene whose stage is gone is retired **in place**: it keeps its id, title and
beats. Deleting it would leave the next reader nothing to find. An unnamed gap
is invisible debt.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
_PRIMARY_SCENES_PATH = (
    REPO_ROOT
    / "omega_engine_woland"
    / "the_master_and_margarita"
    / "scenes.yaml"
)
_LEGACY_SCENES_PATH = (
    REPO_ROOT
    / "omega_engine_governance"
    / "the_master_and_margarita"
    / "scenes.yaml"
)
SCENES_PATH = _PRIMARY_SCENES_PATH if _PRIMARY_SCENES_PATH.exists() else _LEGACY_SCENES_PATH

#: A location may decline to be a local path only by saying which way it went.
DISPOSITION_PREFIXES = ("CODA:", "UNRESOLVED:")

#: `location_mapping` values are "<path> <em dash> <prose>", not bare paths.
EM_DASH = "—"


@pytest.fixture(scope="module")
def scenes() -> dict[str, Any]:
    return yaml.safe_load(SCENES_PATH.read_text(encoding="utf-8"))


def _disposition(value: str) -> str | None:
    for prefix in DISPOSITION_PREFIXES:
        if value.startswith(prefix):
            return prefix
    return None


def _mapping_path(value: str) -> str:
    return value.split(EM_DASH, 1)[0].strip()


def _repository_location(value: str) -> Path | None:
    """Resolve a declared repository path without permitting an escape.

    The estate is describing locations *in this repository*, not arbitrary
    paths that happen to exist on the review host.  An absolute path, a drive
    qualified path, or a parent traversal is therefore not a valid resolution.
    """
    path = Path(value)
    if path.is_absolute() or path.drive or path.root or ".." in path.parts:
        return None

    root = REPO_ROOT.resolve()
    candidate = (root / path).resolve()
    try:
        candidate.relative_to(root)
    except ValueError:
        return None
    return candidate


def _scene_ids(scenes: dict[str, Any]) -> list[str]:
    return [scene["id"] for scene in scenes["scenes"]]


# ---------------------------------------------------------------------------
# The shape the rest of the file relies on
# ---------------------------------------------------------------------------


def test_the_stage_still_has_ten_scenes_and_seven_mappings(scenes: dict[str, Any]) -> None:
    """Retirement must not silently shrink the cast."""
    assert len(scenes["scenes"]) == 10
    assert len(scenes["location_mapping"]) == 7


def test_mapping_values_carry_prose_after_an_em_dash(scenes: dict[str, Any]) -> None:
    """Negative control for the parser below.

    If the values were bare paths, `_mapping_path` would be an identity function
    and the resolution test would still pass -- while testing nothing about the
    real format.
    """
    for key, value in scenes["location_mapping"].items():
        assert EM_DASH in value, f"{key} lost its prose; _mapping_path would be untested"
        assert _mapping_path(value), f"{key} has no path before the em dash"


# ---------------------------------------------------------------------------
# The law
# ---------------------------------------------------------------------------


def test_every_scene_location_resolves_or_declares_where_it_went(
    scenes: dict[str, Any],
) -> None:
    """The headline. Mutation: repoint any scene at its pre-0.5.0 path and this
    names the scene, the path, and the line to look at."""
    broken: list[str] = []
    for scene in scenes["scenes"]:
        location = scene["location"]
        if _disposition(location):
            continue
        path = _repository_location(location)
        if path is None:
            broken.append(f"scene {scene['id']!r}: {location!r} escapes the repository")
        elif not path.exists():
            broken.append(f"scene {scene['id']!r}: {location!r} does not exist")

    assert broken == [], "\n".join(broken)


def test_every_location_mapping_resolves_or_declares_where_it_went(
    scenes: dict[str, Any],
) -> None:
    broken: list[str] = []
    for key, value in scenes["location_mapping"].items():
        path = _mapping_path(value)
        if _disposition(path):
            continue
        repository_path = _repository_location(path)
        if repository_path is None:
            broken.append(f"location_mapping {key!r}: {path!r} escapes the repository")
        elif not repository_path.exists():
            broken.append(f"location_mapping {key!r}: {path!r} does not exist")

    assert broken == [], "\n".join(broken)


def test_a_retired_location_records_why(scenes: dict[str, Any]) -> None:
    """A disposition prefix without a note is a gap that has been hidden rather
    than named. Mutation: delete a `location_note` -> this fails."""
    undocumented: list[str] = []
    for scene in scenes["scenes"]:
        if _disposition(scene["location"]) and not scene.get("location_note", "").strip():
            undocumented.append(
                f"scene {scene['id']!r} declares {scene['location']!r} with no location_note"
            )

    assert undocumented == [], "\n".join(undocumented)


def test_a_repointed_scene_also_records_why(scenes: dict[str, Any]) -> None:
    """Every scene repointed at 0.5.0 says what moved and where.

    Without this, a future reader cannot tell a deliberate repoint from a path
    that happened to still resolve.
    """
    repointed = {
        "yershalaim_balcony_trial",
        "griboedov_massolit",
        "manuscripts_dont_burn",
        "satans_great_ball_annihilation",
        "kitchen_of_sadovaya_50",
        "variety_seance",
    }
    by_id = {scene["id"]: scene for scene in scenes["scenes"]}
    for scene_id in repointed:
        assert scene_id in by_id, f"{scene_id} vanished from the cast"
        assert by_id[scene_id].get("location_note", "").strip(), (
            f"{scene_id} was repointed without recording why"
        )


def test_no_scene_points_at_a_known_dead_path(scenes: dict[str, Any]) -> None:
    """The specific paths this repair removed, pinned by name.

    A generic existence check would go green again if someone repointed a scene
    at a *different* dead path that happened to be created later. These seven
    are the ones the epic measured.
    """
    dead = {
        "omega_engine/research/published/102_logic_maths_physics",
        "omega_engine/research/published/",
        "omega_engine/research/product_planning_office/",
        "omega_engine/lean4/",
        "omega_engine/lean4/research_programs/",
        "omega_engine/memory/",
        "omega_engine/crates/",
        "omega_engine/crates/anomalon_councils/",
        "omega_engine/crates/anomalon_councils/the_master_and_margarita",
    }
    offenders: list[str] = []
    for scene in scenes["scenes"]:
        if scene["location"] in dead:
            offenders.append(f"scene {scene['id']!r} -> {scene['location']!r}")
    for key, value in scenes["location_mapping"].items():
        if _mapping_path(value) in dead:
            offenders.append(f"location_mapping {key!r} -> {_mapping_path(value)!r}")

    assert offenders == [], "\n".join(offenders)


def test_the_retired_scenes_are_named_not_deleted(scenes: dict[str, Any]) -> None:
    """Both retirements keep their id, title and beats."""
    by_id = {scene["id"]: scene for scene in scenes["scenes"]}
    for scene_id, prefix in (
        ("patriarchs_ponds", "CODA:"),
        ("nikanor_bosoy_ventilation_shaft", "UNRESOLVED:"),
    ):
        assert scene_id in by_id, f"{scene_id} was deleted; a retired scene is named"
        scene = by_id[scene_id]
        assert scene["location"].startswith(prefix)
        assert scene["title"].strip()
        assert scene["beats"], "a retired scene keeps its beats"


def test_the_unresolved_scene_does_not_guess_a_successor(scenes: dict[str, Any]) -> None:
    """`omega_engine/memory/` has no known successor and the note must not invent
    one. Naming a guess would be the error the scene is about."""
    by_id = {scene["id"]: scene for scene in scenes["scenes"]}
    note = by_id["nikanor_bosoy_ventilation_shaft"]["location_note"]
    assert "UNKNOWN" in note
    assert "nothing in the repository confirms" in note


def test_scene_ids_are_unique(scenes: dict[str, Any]) -> None:
    ids = _scene_ids(scenes)
    assert len(ids) == len(set(ids))


def test_the_resolver_would_actually_catch_a_dead_path() -> None:
    """Negative control for the existence check itself.

    Without this, a resolver that silently treated every path as present would
    pass every test above and look like proof.
    """
    assert not (REPO_ROOT / "omega_engine/research/published/").exists()
    assert (REPO_ROOT / "omega_engine_ppo").exists()
    assert _disposition("CODA:x") == "CODA:"
    assert _disposition("UNRESOLVED:x") == "UNRESOLVED:"
    assert _disposition("omega_engine/") is None


@pytest.mark.parametrize(
    "location",
    [
        "../CLAUDE.md",
        str(REPO_ROOT / "CLAUDE.md"),
        "omega_engine/../CLAUDE.md",
    ],
)
def test_the_resolver_refuses_locations_outside_the_declared_estate(location: str) -> None:
    """A host file must not make a fabricated repository location look valid."""
    assert _repository_location(location) is None
