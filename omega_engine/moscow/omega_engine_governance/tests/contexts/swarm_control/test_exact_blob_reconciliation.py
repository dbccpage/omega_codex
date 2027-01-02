from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.exact_blob_reconciliation import (
    ReconciliationError,
    reconcile_exact_blobs,
)


def test_reconcile_exact_blobs_success() -> None:
    base = {"owned.py": "oid_base_1", "shared.py": "oid_base_2"}
    main = {"owned.py": "oid_base_1", "shared.py": "oid_main_2", "added_by_main.py": "oid_main_3"}
    branch = {"owned.py": "oid_branch_1", "shared.py": "oid_base_2"}
    ownership = {"owned.py": "agent_alpha"}

    tree = reconcile_exact_blobs(
        base_tree=base,
        main_tree=main,
        branch_tree=branch,
        active_actor="agent_alpha",
        ownership_map=ownership,
    )

    assert tree.evidence_status == "NOT_RERUN_AFTER_RECONCILIATION"
    assert tree.path_blobs["owned.py"] == "oid_branch_1"  # preserved branch blob
    assert tree.path_blobs["shared.py"] == "oid_main_2"    # adopted main blob
    assert tree.path_blobs["added_by_main.py"] == "oid_main_3"
    assert len(tree.reconciled_digest) == 64


def test_reconcile_exact_blobs_refuses_unresolved_conflict() -> None:
    base = {"conflict.py": "oid_base"}
    main = {"conflict.py": "oid_main"}
    branch = {"conflict.py": "oid_branch"}
    ownership: dict[str, str] = {}  # unowned

    with pytest.raises(ReconciliationError, match="Reconciliation blocked by unresolved conflict"):
        reconcile_exact_blobs(
            base_tree=base,
            main_tree=main,
            branch_tree=branch,
            active_actor="agent_alpha",
            ownership_map=ownership,
        )
