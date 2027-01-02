"""Ratchet the divergence between the two contract corpora.

`EPIC-OE-GOV-001` invariant 1 says contract YAML lives exclusively in
`omega_engine_governance/contracts/` and duplicate copies in crates are
eliminated. `omega_contracts/build.rs` runs the build-time contract gate over
its own `src/contract_canonical_definitions` instead. Of 143 shared basenames,
4 are byte-identical and 94 have drifted -- `basic_matrix.contract.yaml` is
6,749 bytes in the crate against 2,920 canonical.

Nothing measured this, so the build gate could pass on bytes the governance
estate does not own and no test would notice. These tests do not resolve the
divergence -- choosing which corpus is authoritative is a governance decision --
they stop it getting worse while that decision is pending.

The ratchet is shrink-only and identity-keyed. A count-only ratchet lets one
drifted file be swapped for another, which is the fail-open
`test_cwgate_fail_open_register.py` was built from; the same mistake is not
repeated here.
"""

from __future__ import annotations

import json
import pathlib
import re

import pytest

from omega_engine_governance.contracts import corpus_divergence_report as report
from omega_engine_governance.contracts.corpus_divergence_report import (
    CorpusReportError,
    load_baseline,
    measure,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
BROAD_CANON_CORPUS = REPO_ROOT / "omega_engine_governance/contracts"

# Exact canonical additions in merged PR #258, f7f032a33e -> 137a483d6222.
# residual_projection.contract.yaml changed bytes but was not added.
PR258_CANON_ADDITIONS = frozenset(
    f"contracts_omega_engine_crates/{path}.contract.yaml"
    for path in (
        "functional/checked_functional_factory",
        "functional/dependency_boundary_tests",
        "functional/exact_born_probabilities",
        "functional/exact_dual_lower_bound",
        "functional/exact_gamma2_admission",
        "functional/finite_cyclic_transport_amplitude",
        "functional/finite_graph_aggregation",
        "functional/finite_hermitian_spectrum",
        "functional/finite_lp_diagnostics",
        "functional/functional_boundary_tests",
        "functional/functional_module_composition",
        "functional/functional_registry",
        "functional/gamma2_trichotomy_conformance_tests",
        "functional/observer_comparison_runtime",
        "functional/quotient_l1_seminorm",
        "functional/scalar_identity_carriers",
        "functional/state_trace_distance",
        "functional/verified_obstruction_mass",
        "functional/verified_phi1_certificate",
        "mathematics/cohomology/closed_sector",
        "mathematics/discrete_deformation_algebra/mutation_operator",
        "mathematics/discrete_deformation_algebra/quotient_transport",
        "mathematics/discrete_deformation_algebra/tie_r",
        "mathematics/discrete_deformation_algebra/transport_loss_ledger",
        "mathematics/functional_analysis/l1_seminorm",
        "mathematics/meta_theory/aggregation_functional",
        "mathematics/meta_theory/distinguishability_functional",
        "mathematics/meta_theory/dual_verification",
        "mathematics/meta_theory/functional_factory",
        "omega_contract_core/projection_tests",
        "omega_contract_core/projections",
        "omega_contract_core/registry_module",
        "omega_contracts/build_projection_consumer",
        "omega_contracts/math_dependency_population_tests",
        "omega_contracts/trichotomy_firewall_tests",
    )
)
SOURCE_BINDING_ADDITIONS = {
    f"contracts_omega_engine_crates/omega_contracts/{name}.contract.yaml"
    for name in ("binding_command", "binding_command_tests", "source_bindings",
                 "source_bindings_tests", "validation_module")
}
CONTRACT_ID = re.compile(r"""^contract_id:\s*['"]?(urn:[^\s'"]+)""", re.MULTILINE)


@pytest.fixture(scope="module")
def divergence():
    """Measure and hash both corpora once for this module."""
    return measure()


@pytest.fixture(scope="module")
def baseline():
    return load_baseline()


# --------------------------------------------------------------------------
# The divergence exists and is the size we think
# --------------------------------------------------------------------------


def test_historical_census_contracts_follow_current_owners():
    """Keep the named PR census on exact path and contract identity."""
    governance = REPO_ROOT / "omega_engine_governance"
    corpus = BROAD_CANON_CORPUS
    history = json.loads(
        (governance / "tests/fixtures/contract_census_named_paths.json").read_text(
            encoding="utf-8"
        )
    )
    rows = history["paths"]
    assert len(PR258_CANON_ADDITIONS) == 35
    assert PR258_CANON_ADDITIONS.isdisjoint(SOURCE_BINDING_ADDITIONS)
    assert set(rows) == PR258_CANON_ADDITIONS | SOURCE_BINDING_ADDITIONS
    assert len({row["contract_id"] for row in rows.values()}) == len(rows)
    historical_only = set()
    for old_path, row in rows.items():
        assert not (corpus / old_path).exists(), old_path
        if row["current_path"] is None:
            historical_only.add(row["contract_id"])
            continue
        path = corpus / row["current_path"]
        assert path.is_file(), path
        match = CONTRACT_ID.search(path.read_text(encoding="utf-8"))
        assert match is not None and match.group(1) == row["contract_id"], path
    assert len(historical_only) == 14

    for path in governance.rglob("*.contract.yaml"):
        match = CONTRACT_ID.search(path.read_text(encoding="utf-8"))
        assert match is None or match.group(1) not in historical_only, path


def test_both_corpora_exist_and_are_not_empty():
    """Counts, with the cause of every change to them recorded.

    `canon_files` moved 588 -> 728 on 2026-09-04. The +140 is attributable and
    was checked before this literal was touched: there are exactly 140 files in
    `contracts/contracts_packets/symbol_game/`, added by the Symbol Game
    contracting campaign that took the Rust wire surface from 17 contracted
    types to 124. `crate_files` did not move, which is the corroborating half --
    a corpus growing on one side only is what adding contracts looks like, and
    is not what an unexplained edit looks like.

    A census literal must never be updated to whatever a measurement returns.
    The number is not the evidence; the attribution is.
    """
    divergence = measure(canon_corpus=BROAD_CANON_CORPUS)
    actual_paths = {
        path.relative_to(BROAD_CANON_CORPUS).as_posix()
        for path in BROAD_CANON_CORPUS.rglob("*.contract.yaml")
        if path.is_file()
    }

    # The same merge adds sixteen crate-local math projection files. These
    # are counted as mirrors, not as new canonical declarations or admissions.
    projected_math = {
        f"math/{name}.contract.yaml"
        for name in (
            "candidate_obstruction_window",
            "closed_sector",
            "closure_ratio_invariant",
            "cochain_layer",
            "context_embedding_operator",
            "exact_repair_operator",
            "exact_repair_space",
            "mutation_operator",
            "quotient_isometry_operator",
            "quotient_space",
            "quotient_transport",
            "raw_closure_defect",
            "residual_projection",
            "tie_r",
            "transport_loss_ledger",
            "validated_cochain_complex",
        )
    }
    assert len(projected_math) == 16
    assert all((report.CRATE_CORPUS / path).is_file() for path in projected_math)

    # Contracts for the seven omega_functional modules that governance_validator
    # Rule 1 found unbound after the mssn-demos commits 07e9f187, abbdf211,
    # 117d6d6f and 23718756, plus phi1_solver. Pin equality of the exact pair.
    # The broad corpus now includes the mirror directory itself, so its report
    # treats these repeated basenames as ambiguous.
    functional_modules = {
        "binary_degree_functional": "obstruction_theory",
        "graph_phi1_quotient_distance": "obstruction_theory",
        "phi1_exact_certificate_solver": "obstruction_theory",
        "phi2_quotient_obstruction": "obstruction_theory",
        "phi3_quotient_obstruction": "obstruction_theory",
        "phi4_quotient_obstruction": "obstruction_theory",
        "trace_diagnostics": "meta_theory",
    }
    # phi1_arithmetic was removed in bdf7b62607 when evaluation was centralized.
    assert len(functional_modules) == 7
    for name, subdir in functional_modules.items():
        projection = report.CRATE_CORPUS / "math" / f"{name}.contract.yaml"
        canonical = (
            BROAD_CANON_CORPUS
            / "contracts_oe/mathematics"
            / subdir
            / f"{name}.contract.yaml"
        )
        assert projection.read_bytes() == canonical.read_bytes(), name
        assert f"{name}.contract.yaml" in divergence.ambiguous
    inventory = json.loads(
        (REPO_ROOT / "omega_engine_governance/tests/fixtures/contract_census_pr296.json")
        .read_text(encoding="utf-8")
    )
    additions = inventory.get("attributed_additions", {})
    for key in ("canonical_contracts", "crate_contracts"):
        assert not (set(inventory[key]) & set(additions.get(key, {})))
        assert all(type(reason) is str and reason.strip() for reason in additions.get(key, {}).values())
    expected_canon = set(inventory["canonical_contracts"]) | set(additions.get("canonical_contracts", {}))
    expected_crate = set(inventory["crate_contracts"]) | set(additions.get("crate_contracts", {}))
    # Owner-authorized pruning is identity-keyed, with original byte pins and
    # dependency decisions in the 2026-10-14 usage receipt. Preserve the old
    # census and add explicit removals instead of replacing it with a count.
    removals = inventory.get("attributed_removals", {})
    for key, expected in (("canonical_contracts", expected_canon), ("crate_contracts", expected_crate)):
        removed = removals.get(key, {})
        assert set(removed) <= expected
        assert all(type(reason) is str and reason.strip() for reason in removed.values())
        expected.difference_update(removed)
    crate_paths = {
        path.relative_to(report.CRATE_CORPUS).as_posix()
        for path in report.CRATE_CORPUS.rglob("*.yaml")
        if path.is_file()
    }
    assert actual_paths == expected_canon, (
        f"canonical additions: {sorted(actual_paths - expected_canon)}; "
        f"canonical removals: {sorted(expected_canon - actual_paths)}"
    )
    assert crate_paths == expected_crate, (
        f"crate additions: {sorted(crate_paths - expected_crate)}; "
        f"crate removals: {sorted(expected_crate - crate_paths)}"
    )
    assert divergence.crate_files == len(expected_crate)
    assert divergence.canon_files == len(expected_canon)


def test_the_invariant_is_currently_violated(divergence):
    """Asserted, not assumed.

    GOV-001 invariant 1 forbids duplicate contract copies in crates. There are
    315 at the recorded checkpoint; PR #258 adds sixteen math projections.
    Recording the violation as a test means the day it is fixed,
    this test fails and someone has to delete it deliberately -- which is how a
    resolved invariant should be retired.
    """
    assert divergence.crate_files > 0, (
        "the crate-local corpus is gone -- GOV-001 invariant 1 may now hold; "
        "retire this test deliberately rather than letting it pass vacuously"
    )
    assert len(divergence.drifted) > 0


def test_the_shared_basenames_partition_cleanly(divergence):
    """Every shared name is identical, drifted, or ambiguous -- exactly one."""
    buckets = (
        set(divergence.identical),
        set(divergence.drifted),
        set(divergence.ambiguous),
    )
    union: set[str] = set()
    for bucket in buckets:
        assert not (union & bucket), "a basename landed in two buckets"
        union |= bucket
    assert union == set(divergence.shared)
    total = (
        len(divergence.identical) + len(divergence.drifted) + len(divergence.ambiguous)
    )
    assert total == len(divergence.shared)


def test_ambiguous_names_are_recorded_not_guessed(divergence, baseline):
    """A basename appearing twice on either side cannot be compared pairwise.

    Guessing a pairing would report drift that may not exist, or hide drift that
    does. 45 names are ambiguous and are reported as such.
    """
    assert set(divergence.ambiguous) <= set(baseline["ambiguous"])


# --------------------------------------------------------------------------
# The ratchet: drift may shrink, never grow
# --------------------------------------------------------------------------


def test_the_baseline_loads_and_declares_its_schema(baseline):
    assert baseline["schema"] == report.BASELINE_SCHEMA


def test_drift_has_not_grown(divergence, baseline):
    recorded = set(baseline["drifted"])
    current = set(divergence.drifted)
    new = sorted(current - recorded)
    assert not new, (
        f"{len(new)} contract(s) newly drifted from the canonical corpus: {new[:10]}. "
        "Drift may shrink; it may not grow while GOV-001 invariant 1 is unresolved."
    )


def test_no_previously_identical_contract_has_started_drifting(divergence, baseline):
    """The identity half of the ratchet.

    A count-only ratchet passes when one file stops drifting and another starts.
    These four are the only contracts the two corpora currently agree on; losing
    one is a regression even if the total is unchanged.
    """
    recorded = set(baseline["identical"])
    current = set(divergence.identical)
    lost = sorted(recorded - current)
    assert not lost, (
        f"contract(s) that were byte-identical have drifted: {lost}. "
        "The two corpora agree on only four files; this makes it fewer."
    )


def test_the_ambiguous_set_has_not_grown(divergence, baseline):
    """A new duplicate basename hides a comparison rather than making one."""
    new = sorted(set(divergence.ambiguous) - set(baseline["ambiguous"]))
    assert not new, f"new ambiguous basenames: {new}"


def test_the_baseline_is_identity_keyed_not_only_counts(baseline):
    """Pins the ratchet's own shape.

    If the baseline is ever reduced to counts, every identity assertion above
    silently becomes vacuous. That is the exact fail-open shape the CWGATE
    register was built from.
    """
    assert isinstance(baseline["drifted"], list)
    assert isinstance(baseline["identical"], list)
    # 94 -> 95 on 2026-09-04: `obligation.contract.yaml`. This one is a FALSE
    # DRIFT and is recorded as such. The report keys on basename, and the two
    # files are unrelated contracts that happen to share one:
    # `urn:omega:rust:omega_kernel:obligation:v1.0.0` in the crate corpus, and a
    # Symbol Game `omega.contract.v2` system contract in canon. Nothing drifted;
    # a new contract collided with an old name.
    #
    # Left as a recorded false positive rather than silenced, because the fix is
    # in the report -- key on `contract_id`, not the filename -- and changing
    # how a governance detector identifies its subjects is not a repair to make
    # while clearing a backlog. A detector that cries wolf is on its way to
    # being switched off, so this is filed, not forgotten.
    assert baseline["drifted"] == ["certifiers_lib.contract.yaml"]
    assert len(baseline["identical"]) == 8
    assert all(isinstance(name, str) for name in baseline["drifted"])


# --------------------------------------------------------------------------
# Refusals
# --------------------------------------------------------------------------


def test_a_missing_corpus_refuses(tmp_path):
    with pytest.raises(CorpusReportError, match="CORPUS_MISSING"):
        measure(crate_corpus=tmp_path / "absent")


def test_a_missing_baseline_refuses(tmp_path):
    with pytest.raises(CorpusReportError, match="BASELINE_MISSING"):
        load_baseline(tmp_path / "absent.json")


def test_a_malformed_baseline_refuses(tmp_path):
    bad = tmp_path / "baseline.json"
    bad.write_text("{ not json", encoding="utf-8", newline="\n")
    with pytest.raises(CorpusReportError, match="BASELINE_MALFORMED"):
        load_baseline(bad)


def test_a_baseline_with_the_wrong_schema_refuses(tmp_path):
    """A file that parses is not thereby the right file."""
    wrong = tmp_path / "baseline.json"
    wrong.write_text(
        json.dumps({"schema": "omega.something.else.v1", "drifted": []}),
        encoding="utf-8",
        newline="\n",
    )
    with pytest.raises(CorpusReportError, match="BASELINE_SCHEMA"):
        load_baseline(wrong)


def test_two_empty_corpora_report_no_drift(tmp_path):
    """The measurement is not hardcoded to find a problem."""
    crate = tmp_path / "crate"
    canon = tmp_path / "canon"
    crate.mkdir()
    canon.mkdir()
    result = measure(crate_corpus=crate, canon_corpus=canon)
    assert result.crate_files == 0
    assert result.drifted == ()


def test_a_matching_pair_reports_identical_not_drifted(tmp_path):
    """The comparison can return agreement, so a drift report means something."""
    crate = tmp_path / "crate"
    canon = tmp_path / "canon"
    crate.mkdir()
    canon.mkdir()
    body = "id: urn:omega:state:x:v1.0.0\n"
    (crate / "x.contract.yaml").write_text(body, encoding="utf-8", newline="\n")
    (canon / "x.contract.yaml").write_text(body, encoding="utf-8", newline="\n")
    result = measure(crate_corpus=crate, canon_corpus=canon)
    assert result.identical == ("x.contract.yaml",)
    assert result.drifted == ()


def test_one_differing_byte_reports_drift(tmp_path):
    crate = tmp_path / "crate"
    canon = tmp_path / "canon"
    crate.mkdir()
    canon.mkdir()
    (crate / "x.contract.yaml").write_text(
        "id: urn:omega:state:x:v1.0.0\n", encoding="utf-8", newline="\n"
    )
    (canon / "x.contract.yaml").write_text(
        "id: urn:omega:state:x:v1.0.1\n", encoding="utf-8", newline="\n"
    )
    result = measure(crate_corpus=crate, canon_corpus=canon)
    assert result.drifted == ("x.contract.yaml",)
    assert result.identical == ()


def test_the_baseline_file_is_lf_without_bom():
    raw = report.BASELINE_PATH.read_bytes()
    assert b"\r\n" not in raw
    assert not raw.startswith(b"\xef\xbb\xbf")
