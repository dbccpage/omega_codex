"""Contract tests for the classifier/detector host across the process seam.

These are the two operations that prune a search *without a model call*, so
what matters is that their verdicts arrive intact and that the routing advice
attached to each verdict is the one the mathematics licenses.

Tests needing the compiled binary skip when it is absent.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operating_system.adapters.rust_host import (
    MAX_REQUEST_BYTES,
    SymgamHost,
    locate_host_binary,
)
from omega_engine_operating_system.adapters.rust_host.ffi import (
    CRATE_NAME,
    HOST_BINARY_ENV,
    SYMGAM_BINARY,
    SYMGAM_BINARY_ENV,
)

# A triangle: 3 vertices, 3 edges, D1*D0 = 0 with one face.
D0 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
FACED = [[1, 1, 1]]
NO_FACES = [[0, 0, 0]]


def _host_or_skip() -> SymgamHost:
    located = locate_host_binary(None, "symgam")
    if isinstance(located, Err):
        pytest.skip(f"symgam not built: {located.error.code}")
    return SymgamHost(binary=located.value.binary)


def test_describe_identifies_the_classifier_host() -> None:
    described = _host_or_skip().describe()
    assert isinstance(described, Ok)
    assert described.value["logical_id"] == "omega-symgam-host"
    assert described.value["authority_effect"] == "None"
    assert described.value["evidence_ceiling"] == "LocalReplay"
    assert set(described.value["modes"]) == {"--describe", "classify-board", "detect"}


def test_a_missing_binary_refuses_rather_than_raising(tmp_path: Path) -> None:
    result = SymgamHost(binary=tmp_path / "absent").describe()
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_NOT_FOUND"


@pytest.mark.parametrize(
    ("variable", "owner", "other"),
    [
        (HOST_BINARY_ENV, CRATE_NAME, SYMGAM_BINARY),
        (SYMGAM_BINARY_ENV, SYMGAM_BINARY, CRATE_NAME),
    ],
)
def test_a_host_override_selects_only_the_binary_it_names(
    variable: str, owner: str, other: str, tmp_path: Path, monkeypatch
) -> None:
    """The regression: OMEGA_SYMBOL_GAME_HOST used to answer every lookup.

    Pointed at the main host, it handed that binary to symgam callers, whose
    describe() then failed on the main host's description schema.
    """
    stand_in = tmp_path / "stand-in-host"
    stand_in.write_bytes(b"")
    monkeypatch.delenv(HOST_BINARY_ENV, raising=False)
    monkeypatch.delenv(SYMGAM_BINARY_ENV, raising=False)
    monkeypatch.setenv(variable, str(stand_in))

    owned = locate_host_binary(None, owner)
    assert isinstance(owned, Ok)
    assert owned.value.binary == stand_in
    assert owned.value.discovered_by == "environment"

    # The other binary falls through to the workspace target/ search, which
    # finds its own build or refuses; either way it never gets the stand-in.
    foreign = locate_host_binary(None, other)
    assert isinstance(foreign, Err) or foreign.value.binary != stand_in


# -- the trichotomy, and the routing each verdict licenses -------------------


def test_local_curvature_forbids_gauge_repair() -> None:
    """The load-bearing case.

    D1*D0 = 0 means every gauge move preserves the syndrome, so rewording is
    provably wasted effort. The verdict must say so, because that is what lets a
    scheduler kill the branch without another generation.
    """
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 0]).value

    assert verdict["verdict"] == "LOCAL_CURVATURE"
    assert verdict["gauge_moves_can_help"] is False
    assert "CARRIER_CHANGE" in verdict["admissible_repairs"]
    assert "ACCEPT_WITNESS" not in verdict["admissible_repairs"]
    assert verdict["witness"]["kind"] == "syndrome"
    assert any(verdict["witness"]["syndrome"]), "a curvature verdict must carry a nonzero syndrome"


def test_gauge_exact_returns_a_replayable_lambda() -> None:
    # a = D0 * (1,0,0) = e0 + e2, so the sign is removable.
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 1]).value

    assert verdict["verdict"] == "GAUGE_EXACT"
    assert verdict["gauge_moves_can_help"] is True
    assert verdict["admissible_repairs"] == ["ACCEPT_WITNESS"]
    assert verdict["witness"]["kind"] == "lambda"


def test_global_obstruction_routes_to_splitting_not_rewording() -> None:
    """Locally consistent everywhere, globally not: no single framing works."""
    verdict = _host_or_skip().classify_board(D0, NO_FACES, [1, 1, 1]).value

    assert verdict["verdict"] == "GLOBAL_H1_OBSTRUCTION"
    assert verdict["gauge_moves_can_help"] is False
    assert "SPLIT_CARRIER" in verdict["admissible_repairs"]
    assert verdict["witness"]["kind"] == "separator"


def test_an_invalid_board_is_refused_before_interpretation() -> None:
    """A nonzero D1*D0 is a graded diagram, not a cochain complex.

    Even the all-zero cochain, which would otherwise read as gauge-exact, must
    not be interpreted on it.
    """
    verdict = _host_or_skip().classify_board(D0, [[1, 0, 0]], [0, 0, 0]).value

    assert verdict["verdict"] == "BOARD_INVALID"
    assert verdict["admissible_repairs"] == ["REDECLARE_BOARD"]


def test_every_verdict_carries_the_local_replay_ceiling() -> None:
    host = _host_or_skip()
    for d1, a in [(FACED, [1, 0, 0]), (FACED, [1, 0, 1]), (NO_FACES, [1, 1, 1])]:
        verdict = host.classify_board(D0, d1, a).value
        assert verdict["authority_effect"] == "None"
        assert verdict["evidence_ceiling"] == "LocalReplay"


def test_a_malformed_board_refuses_without_crashing() -> None:
    # Ragged rows are not a matrix.
    verdict = _host_or_skip().classify_board([[1, 1], [1]], FACED, [1, 0]).value
    assert verdict.get("refused") is True
    assert verdict["code"] in {"D0_MALFORMED", "BOARD_SHAPE_MISMATCH"}


def test_a_dimension_mismatch_refuses_without_crashing() -> None:
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 1, 1]).value
    assert verdict.get("refused") is True


# -- the pharmacy across the seam -------------------------------------------


def test_a_clean_candidate_reports_clean() -> None:
    report = _host_or_skip().detect(
        {"public_rationale": "the residual drops on the declared fixture"},
        semantic_replay_passed=True,
    ).value

    assert report["is_clean"] is True
    assert report["findings"] == []
    assert report["strongest_disposition"] is None
    assert report["authority_effect"] == "None"


def test_a_self_certifying_candidate_is_refused() -> None:
    report = _host_or_skip().detect({"verified": True}, semantic_replay_passed=True).value

    assert report["is_clean"] is False
    assert report["strongest_disposition"] == "REFUSE"
    assert any(f["class"] == "SELF_CERTIFICATION" for f in report["findings"])


def test_exhaustion_is_flagged_only_when_branches_remain() -> None:
    host = _host_or_skip()
    candidate = {"public_rationale": "the search was exhaustive"}

    clean = host.detect(candidate, semantic_replay_passed=True).value
    assert not any(f["class"] == "BRANCH_DROP_EXHAUSTION" for f in clean["findings"])

    flagged = host.detect(candidate, unexplored_branches=3, semantic_replay_passed=True).value
    assert any(f["class"] == "BRANCH_DROP_EXHAUSTION" for f in flagged["findings"])


def test_findings_carry_a_locus_and_no_repair() -> None:
    """Detection stays separate from repair across the wire, not just in Rust."""
    report = _host_or_skip().detect({"outer": {"verified": True}}, semantic_replay_passed=True).value

    finding = next(f for f in report["findings"] if f["class"] == "SELF_CERTIFICATION")
    assert finding["locus"] == "/outer/verified"
    for forbidden in ("repair", "patch", "fix", "replacement"):
        assert forbidden not in finding


def test_detection_is_deterministic_across_calls() -> None:
    host = _host_or_skip()
    candidate = {"public_rationale": "the optimal repair"}
    first = host.detect(candidate, semantic_replay_passed=True).value
    second = host.detect(candidate, semantic_replay_passed=True).value
    assert first == second


def test_an_oversized_request_never_reaches_the_process() -> None:
    refused = _host_or_skip().detect({"blob": "x" * (MAX_REQUEST_BYTES + 1024)})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"
