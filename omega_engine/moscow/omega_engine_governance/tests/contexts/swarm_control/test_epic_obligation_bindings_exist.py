"""Every declared AUTOMATED obligation must name a test file that exists.

The registry declared all ten epic obligations `AUTOMATED` and bound each to a
test file. Three of those names — `test_path_lease.py`,
`test_authority_parser.py`, `test_git_object_address.py` — were not in the
repository at all; the real files carry different names. The registry therefore
certified coverage with no witness.

The accompanying test asserted only `obligation.bound_test_file.startswith
("test_")`, which is true of any string beginning "test_" and can never detect a
stale or invented binding. Under the LLM Boundary Law that is evidence upgraded
to fact, which is exactly what the law forbids.

This asserts the binding resolves to a file on disk.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_governance.domain.swarm_control.epic_integration_id_map import (
    EpicIntegrationMapRegistry,
)

REPO_ROOT = Path(__file__).resolve().parents[4]


def _find(name: str) -> list[Path]:
    """Locate a test file anywhere in the repo, ignoring build output."""
    return [
        p
        for p in REPO_ROOT.rglob(name)
        if "target" not in p.parts and ".git" not in p.parts
    ]


def test_every_automated_obligation_binds_to_a_test_file_that_exists() -> None:
    mapping = EpicIntegrationMapRegistry.create_canonical_mapping_67_76()

    missing: list[str] = []
    for obligation in mapping.obligations:
        if obligation.status != "AUTOMATED":
            continue
        if not _find(obligation.bound_test_file):
            missing.append(
                f"obligation {obligation.epic_id} "
                f"({obligation.name!r}) binds {obligation.bound_test_file!r}, "
                f"which is not in the repository"
            )

    assert not missing, (
        "AUTOMATED obligations must be witnessed by a test that exists:\n  "
        + "\n  ".join(missing)
    )


def test_the_registry_still_covers_the_declared_range() -> None:
    """Guards the opposite repair: deleting obligations to make the above pass."""
    mapping = EpicIntegrationMapRegistry.create_canonical_mapping_67_76()
    ids = sorted(o.epic_id for o in mapping.obligations)
    assert ids == list(range(67, 77)), ids


def test_a_fabricated_binding_would_be_caught() -> None:
    """The check has teeth: a name that is not on disk must not resolve."""
    assert _find("test_this_file_does_not_exist_anywhere_xyz.py") == []
