from __future__ import annotations

from omega_engine_governance.domain.swarm_control.conflict_graph_admission import (
    ConflictAdmissionStatus,
    evaluate_conflict_graph_admission,
)


def test_conflict_graph_admission_disjoint_success() -> None:
    active = {
        "packet_1": ["domain/foo.py", "domain/bar.py"],
        "packet_2": ["domain/baz.py"],
    }
    decision = evaluate_conflict_graph_admission(
        active_write_sets=active,
        candidate_id="candidate_3",
        candidate_write_set=["domain/qux.py"],
        n_ceiling=10,
    )
    assert decision.status == ConflictAdmissionStatus.ADMITTED
    assert decision.active_count == 2
    assert len(decision.conflict_edges) == 0


def test_conflict_graph_admission_write_overlap_refuses() -> None:
    active = {
        "packet_1": ["domain/foo.py", "domain/shared.py"],
    }
    decision = evaluate_conflict_graph_admission(
        active_write_sets=active,
        candidate_id="candidate_2",
        candidate_write_set=["domain/shared.py", "domain/bar.py"],
        n_ceiling=10,
    )
    assert decision.status == ConflictAdmissionStatus.REFUSED_WRITE_CONFLICT
    assert len(decision.conflict_edges) == 1
    assert decision.conflict_edges[0].packet_b == "packet_1"
    assert decision.conflict_edges[0].conflicting_paths == ("domain/shared.py",)


def test_conflict_graph_admission_capacity_ceiling_refuses() -> None:
    # 3 active packets with ceiling N=3
    active = {
        f"packet_{i}": [f"domain/file_{i}.py"] for i in range(3)
    }
    decision = evaluate_conflict_graph_admission(
        active_write_sets=active,
        candidate_id="candidate_new",
        candidate_write_set=["domain/unique.py"],
        n_ceiling=3,
    )
    assert decision.status == ConflictAdmissionStatus.REFUSED_CAPACITY_CEILING
    assert decision.active_count == 3
    assert decision.n_ceiling == 3
