"""Lev Landau-style rigorous invariant tests for Governance Controllers and Council Bridge.

Theoretical Minimum:
1. INVARIANT: Advisory assessment requires its declared participation and aye thresholds.
2. BREAK: 100% aye votes with insufficient participating members ratifies the resolution.
3. WITNESS: assert resolution.status == CouncilResolutionStatus.QUORUM_NOT_MET
4. MUTATION: Delete the total_votes < threshold.min_participating_members check in council_bridge.py
"""

from __future__ import annotations

import pytest

from omega_engine_governance.controllers.swarm_controller import SwarmController
from omega_engine_governance.domain.swarm_control.council_bridge import (
    assess_advisory_council_votes,
)
from omega_engine_governance.domain.swarm_control.council_resolution_status import (
    CouncilResolutionStatus,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import (
    CouncilVoteChoice,
)
from omega_engine_governance.domain.swarm_control.council_vote_record import (
    CouncilVoteRecord,
)
from omega_engine_governance.domain.swarm_control.quorum_threshold import (
    QuorumThreshold,
)
from omega_engine_governance.frontend.cli.cli_swarm_control import (
    main as cli_swarm_main,
)

TARGET_SHA = "a" * 64

def _verify_test_signature(
    vote: CouncilVoteRecord,
    council_id: str,
    resolution_id: str,
    motion_sha256: str,
) -> bool:
    del council_id, resolution_id, motion_sha256
    return vote.signature == f"valid:{vote.member_id}"

def _vote(member_id: str, choice: CouncilVoteChoice) -> CouncilVoteRecord:
    return CouncilVoteRecord(member_id, choice, TARGET_SHA, f"valid:{member_id}")

# Class 1: Council Quorum Conservation & Ratification Boundary
def test_landau_class1_council_quorum_threshold_boundary() -> None:
    # 5 eligible members, 4 minimum participating, 0.75 required aye
    threshold = QuorumThreshold(
        total_eligible_members=5,
        min_participating_members=4,
        required_aye_fraction=0.75,
    )

    # Subcase A: 3 votes cast (all AYE) -> QUORUM_NOT_MET
    votes_insufficient = (
        _vote("m1", CouncilVoteChoice.AYE),
        _vote("m2", CouncilVoteChoice.AYE),
        _vote("m3", CouncilVoteChoice.AYE),
    )
    eligible = frozenset({"m1", "m2", "m3", "m4", "m5"})
    res_sub = assess_advisory_council_votes(
        "council_test",
        "res_01",
        "Adopt Protocol",
        threshold,
        votes_insufficient,
        eligible,
        _verify_test_signature,
    )
    assert res_sub.status == CouncilResolutionStatus.QUORUM_NOT_MET
    assert res_sub.aye_count == 3
    assert res_sub.nay_count == 0

    # Subcase B: 4 votes cast (3 AYE, 1 NAY) -> 3/4 = 0.75 -> RATIFIED
    votes_ratified = votes_insufficient + (_vote("m4", CouncilVoteChoice.NAY),)
    res_rat = assess_advisory_council_votes(
        "council_test",
        "res_02",
        "Adopt Protocol",
        threshold,
        votes_ratified,
        eligible,
        _verify_test_signature,
    )
    assert res_rat.status == CouncilResolutionStatus.RATIFIED
    assert res_rat.advisory_only is True
    assert res_rat.authority_effect == "None"
    assert res_rat.aye_count == 3
    assert res_rat.nay_count == 1

    # Subcase C: 4 votes cast (2 AYE, 2 NAY) -> 2/4 = 0.50 < 0.75 -> REJECTED
    votes_rejected = (
        _vote("m1", CouncilVoteChoice.AYE),
        _vote("m2", CouncilVoteChoice.AYE),
        _vote("m3", CouncilVoteChoice.NAY),
        _vote("m4", CouncilVoteChoice.NAY),
    )
    res_rej = assess_advisory_council_votes(
        "council_test",
        "res_03",
        "Adopt Protocol",
        threshold,
        votes_rejected,
        eligible,
        _verify_test_signature,
    )
    assert res_rej.status == CouncilResolutionStatus.REJECTED
    assert res_rej.aye_count == 2
    assert res_rej.nay_count == 2

def test_landau_class2_duplicate_and_unverified_votes_are_refused() -> None:
    threshold = QuorumThreshold(3, 2, 2 / 3)
    eligible = frozenset({"m1", "m2", "m3"})
    duplicate_votes = (
        _vote("m1", CouncilVoteChoice.AYE),
        _vote("m1", CouncilVoteChoice.AYE),
    )
    with pytest.raises(ValueError, match="duplicate council member"):
        assess_advisory_council_votes(
            "council_test",
            "res_duplicate",
            "Adopt Protocol",
            threshold,
            duplicate_votes,
            eligible,
            _verify_test_signature,
        )

    invalid_signature_votes = (
        CouncilVoteRecord("m1", CouncilVoteChoice.AYE, TARGET_SHA, "forged"),
        _vote("m2", CouncilVoteChoice.AYE),
    )
    with pytest.raises(ValueError, match="unverified council vote signature"):
        assess_advisory_council_votes(
            "council_test",
            "res_signature",
            "Adopt Protocol",
            threshold,
            invalid_signature_votes,
            eligible,
            _verify_test_signature,
        )

def test_landau_class2_tie_is_not_a_majority_threshold() -> None:
    with pytest.raises(ValueError, match="required_aye_fraction"):
        QuorumThreshold(4, 4, 0.5)

# Class 2: Negative Control - Path Lease Collision Rejection & Non-Corruption
def test_landau_class2_path_lease_collision_rejection() -> None:
    controller = SwarmController()
    res1 = controller.request_path_lease(
        "agent_1", ["crates/engine/**"], exclusive=True
    )
    assert res1["status"] == "GRANTED"

    res2 = controller.request_path_lease(
        "agent_2", ["crates/engine/**"], exclusive=True
    )
    assert res2["status"] == "CONFLICT"
    assert res2["conflicting_worker"] == "agent_1"

# Class 3: CLI Non-Zero Exit Code on Lease Conflict
def test_landau_class3_cli_exit_code_on_conflict(
    capsys: pytest.CaptureFixture[str],
) -> None:
    controller = SwarmController()
    exit_code_ok = cli_swarm_main(
        ["lease", "--worker-id", "w1", "--path", "pkg/a.py"],
        controller=controller,
    )
    assert exit_code_ok == 0
    exit_code_conflict = cli_swarm_main(
        ["lease", "--worker-id", "w2", "--path", "pkg/a.py"],
        controller=controller,
    )
    assert exit_code_conflict == 1
    assert '"status": "CONFLICT"' in capsys.readouterr().out
