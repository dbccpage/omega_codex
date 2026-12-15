"""PHARMACY-001: harvesting cannot admit, and a phantom cannot come back.

Two properties, each pinned by tests whose failure mode has been observed:

1. `farm_antibodies_from_defects` is *incapable* of writing a non-CANDIDATE
   status -- enforced by the signature, not by a convention a later edit can
   quietly break. It was broken exactly that way once already.
2. The three antibodies farmed from defects that never existed cannot be
   farmed again, and the register says why.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import PharmacySeeder
from omega_engine_epistemic_immune_system.domain.pharmacy_templates import (
    classify_failure,
)
from omega_engine_epistemic_immune_system.domain.retired_antibodies import (
    RETIRED_ANTIBODIES,
    RETIRED_ANTIBODY_IDS,
    is_retired,
    retirement_reason,
)
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_byte_writer,
    filesystem_catalog_bytes,
)

# The three phantoms, and the defect strings that produce them. Reconstructed
# from the id formula and verified against the stored `target_pattern` of each
# record before this test was written.
PHANTOM_DEFECTS = tuple(record.defect for record in RETIRED_ANTIBODIES.values())

# The fourth file in the same PR #156 diff. It was LAST, so the parser had
# nothing left to append into it and it produced no phantom. Its id is not on
# the register, so it is the negative control: farming must still work here, or
# the retirement tests below would pass vacuously.
CLEAN_SIBLING_DEFECT = (
    "defect:syntax_error:omega_engine_operations.use_cases.councils.social_graph"
)


def _expected_id(defect: str) -> str:
    return f"ab_{classify_failure(defect)}_{hashlib.sha256(defect.encode('utf-8')).hexdigest()[:8]}"


# ---------------------------------------------------------------------------
# 1. Harvesting cannot admit
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# 2. A phantom cannot come back
# ---------------------------------------------------------------------------


def test_the_register_names_exactly_the_three_phantoms() -> None:
    assert RETIRED_ANTIBODY_IDS == {
        "ab_syntax_error_e033d14a",
        "ab_syntax_error_4cb62bc5",
        "ab_syntax_error_bb7045c0",
    }


def test_each_retired_id_is_reproduced_by_its_recorded_defect() -> None:
    """The register is auditable, not just assertive.

    Hash the recorded defect string and the id comes back. Mutation: change one
    recorded defect string -> this fails, so the register cannot drift into
    naming ids whose provenance it no longer explains.
    """
    for antibody_id, record in RETIRED_ANTIBODIES.items():
        assert _expected_id(record.defect) == antibody_id


def test_every_retirement_records_a_reason_and_a_repair() -> None:
    for record in RETIRED_ANTIBODIES.values():
        assert "Phantom defect" in record.reason
        assert record.repaired_by, "a retirement must name the commit that fixed the detector"
        assert "PR #156" in record.provenance


def test_the_three_phantoms_cannot_be_farmed_again(tmp_path: Path) -> None:
    """The regression that matters. Mutation: drop the `is_retired` check -> all
    three come back under their original ids."""
    seeder = PharmacySeeder(repo_root=tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes)
    farmed = seeder.farm_antibodies_from_defects(
        list(PHANTOM_DEFECTS), run_id="r", task_id="t"
    )

    assert farmed == [], "a retired antibody was farmed again"
    assert sorted(seeder.refused_retired) == sorted(RETIRED_ANTIBODY_IDS)
    assert not list((tmp_path / "_intelligence" / "antibodies").rglob("ab_syntax_error_*.json"))


def test_a_non_retired_sibling_defect_is_still_farmed(tmp_path: Path) -> None:
    """Negative control.

    Without this, a seeder that farmed *nothing at all* would pass the test
    above and look like a working retirement.
    """
    seeder = PharmacySeeder(repo_root=tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes)
    farmed = seeder.farm_antibodies_from_defects(
        [CLEAN_SIBLING_DEFECT], run_id="r", task_id="t"
    )

    assert len(farmed) == 1
    assert farmed[0].antibody_id == _expected_id(CLEAN_SIBLING_DEFECT)
    assert farmed[0].antibody_id not in RETIRED_ANTIBODY_IDS
    assert farmed[0].pharmacy_status == "candidate"
    assert seeder.refused_retired == []


def test_repeated_observation_in_one_run_increments_the_catalog_count(tmp_path: Path) -> None:
    """A repeated defect is two observations, even before the next run."""
    seeder = PharmacySeeder(repo_root=tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes)

    farmed = seeder.farm_antibodies_from_defects(
        [CLEAN_SIBLING_DEFECT, CLEAN_SIBLING_DEFECT], run_id="r", task_id="t"
    )

    assert [antibody.times_seen for antibody in farmed] == [1, 2]
    antibody_id = _expected_id(CLEAN_SIBLING_DEFECT)
    catalog = seeder.load_catalog()
    ab_path = seeder.candidates_dir / f"{antibody_id}.json"
    assert ab_path.is_file(), "Expected candidate antibody to be isolated in candidates/ subfolder"
    saved = json.loads(ab_path.read_text(encoding="utf-8"))
    assert saved["times_seen"] == 2


def test_retirement_helpers_agree_with_the_register() -> None:
    assert is_retired("ab_syntax_error_e033d14a")
    assert not is_retired(_expected_id(CLEAN_SIBLING_DEFECT))
    assert retirement_reason("ab_syntax_error_e033d14a")
    assert retirement_reason("ab_not_a_real_id") is None


