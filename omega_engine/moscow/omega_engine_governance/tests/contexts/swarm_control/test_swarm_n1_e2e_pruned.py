from __future__ import annotations

from omega_engine_governance.domain.swarm_control.qualification_n1_engine import (
    run_n1_qualification_pipeline,
)


def test_n1_qualification_pipeline_to_pruned() -> None:
    res = run_n1_qualification_pipeline(
        packet_id="packet_n1_001",
        candidate_id="cand_n1_001",
        write_paths=["domain/module_a.py"],
        base_head="head_initial",
        landed_head="head_after_land",
        path_blobs={"domain/module_a.py": "blob_hash_a"},
    )
    assert res.is_successful is True
    assert res.states_traversed == (
        "ADMITTED",
        "LEASED",
        "BOUND",
        "READY_FOR_LAND",
        "LANDED",
        "WITNESSED",
        "DISPOSED",
        "PRUNED",
    )
    assert len(res.receipt_digest) == 64
