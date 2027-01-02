"""Unit and integration tests for governance controllers and CLI entrypoints."""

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

def test_swarm_controller_lease_grant_and_conflict() -> None:
    controller = SwarmController()
    res1 = controller.request_path_lease("worker1", ["src/main.py"], exclusive=True)
    assert res1["status"] == "GRANTED"

    res2 = controller.request_path_lease("worker2", ["src/main.py"], exclusive=True)
    assert res2["status"] == "CONFLICT"
    assert res2["conflicting_worker"] == "worker1"

def test_swarm_controller_refuses_unsupported_shared_lease() -> None:
    controller = SwarmController()
    result = controller.request_path_lease("worker1", ["src/main.py"], exclusive=False)
    assert result == {"status": "ERROR", "error": "SHARED_LEASE_UNSUPPORTED"}

def test_swarm_controller_packet_validation() -> None:
    controller = SwarmController()
    valid_packet = {
        "packet_id": "pkt_001",
        "base_epoch_sha": "a" * 40,
        "branch": "feature/test",
        "worktree_id": "wt_01",
        "read_paths": ["omega_engine_governance/contexts/**"],
        "write_paths": ["omega_engine_governance/contexts/test.py"],
        "exclusive_resources": [],
        "forbidden_paths": ["target/**"],
        "residual_slots": [],
    }
    res = controller.validate_packet(valid_packet)
    assert res["valid"] is True

    invalid_packet = {"packet_id": ""}
    res_bad = controller.validate_packet(invalid_packet)
    assert res_bad["valid"] is False


def test_council_bridge_advisory_assessment() -> None:
    threshold = QuorumThreshold(
        total_eligible_members=5,
        min_participating_members=3,
        required_aye_fraction=0.66,
    )
    votes = (
        CouncilVoteRecord(
            "member_1", CouncilVoteChoice.AYE, TARGET_SHA, "valid:member_1"
        ),
        CouncilVoteRecord(
            "member_2", CouncilVoteChoice.AYE, TARGET_SHA, "valid:member_2"
        ),
        CouncilVoteRecord(
            "member_3", CouncilVoteChoice.NAY, TARGET_SHA, "valid:member_3"
        ),
    )
    res = assess_advisory_council_votes(
        "council_logos",
        "res_001",
        "Adopt Clean Architecture",
        threshold,
        votes,
        frozenset({"member_1", "member_2", "member_3", "member_4", "member_5"}),
        _verify_test_signature,
    )
    assert res.status == CouncilResolutionStatus.RATIFIED
    assert res.advisory_only is True
    assert res.authority_effect == "None"
    assert res.aye_count == 2
    assert res.nay_count == 1

def test_cli_swarm_control_invocation(capsys: pytest.CaptureFixture[str]) -> None:
    exit_code = cli_swarm_main(["lease", "--worker-id", "w1", "--path", "src/**"])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert '"status": "GRANTED"' in captured.out

def test_cli_swarm_control_conflict_is_nonzero(
    capsys: pytest.CaptureFixture[str],
) -> None:
    controller = SwarmController()
    assert (
        cli_swarm_main(
            ["lease", "--worker-id", "w1", "--path", "src/**"],
            controller=controller,
        )
        == 0
    )
    assert (
        cli_swarm_main(
            ["lease", "--worker-id", "w2", "--path", "src/**"],
            controller=controller,
        )
        == 1
    )
    assert '"status": "CONFLICT"' in capsys.readouterr().out
