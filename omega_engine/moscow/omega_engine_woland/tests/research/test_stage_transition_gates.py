"""sprint-oe-paper-007-0: transition + rebuild gates on stage tape."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.use_cases.research.stage_driver import (
    StageDriver,
    StageDriverError,
    StageReceipt,
)


def test_append_refuses_proposer_claims_pass(tmp_path: Path):
    d = StageDriver(tmp_path / "job")
    rec = StageReceipt.issue(
        job_id="j1",
        stage_id="stage_1_improver",
        status="COMPLETED",
        result_token="DONE",
        tree_sha256="abc",
        actor_role="proposer",
        event_type="candidate_patch",
        claims_pass=True,
    )
    with pytest.raises(StageDriverError, match="transition refused"):
        d.append_receipt(rec)


def test_rebuild_required_after_build(tmp_path: Path):
    d = StageDriver(tmp_path / "job")
    # complete build
    d.append_receipt(
        StageReceipt.issue(
            job_id="j1",
            stage_id="stage_5_build_public_object",
            status="COMPLETED",
            result_token="BUILT",
            tree_sha256="h1",
        )
    )
    # mutation after build on non-build stage
    with pytest.raises(StageDriverError, match="rebuild required"):
        d.append_receipt(
            StageReceipt.issue(
                job_id="j1",
                stage_id="stage_1_improver",
                status="COMPLETED",
                result_token="PATCH",
                tree_sha256="h2",
                source_mutated_after_build=True,
            )
        )


def test_rebuild_via_new_build_stage_allowed(tmp_path: Path):
    d = StageDriver(tmp_path / "job")
    d.append_receipt(
        StageReceipt.issue(
            job_id="j1",
            stage_id="stage_5_build_public_object",
            status="COMPLETED",
            result_token="BUILT",
            tree_sha256="h1",
        )
    )
    # new build after mutation is the legal path
    d.append_receipt(
        StageReceipt.issue(
            job_id="j1",
            stage_id="stage_5_build_public_object",
            status="COMPLETED",
            result_token="REBUILT",
            tree_sha256="h2",
            source_mutated_after_build=True,
        )
    )
    assert d.BUILD_STAGE_ID in d.completed_stage_ids()


def test_normal_receipt_still_appends(tmp_path: Path):
    d = StageDriver(tmp_path / "job")
    rec = StageReceipt.issue(
        job_id="j1",
        stage_id="stage_0_redteam",
        status="COMPLETED",
        result_token="OK",
        tree_sha256="h",
    )
    d.append_receipt(rec)
    assert len(d.list_receipts()) == 1
    assert d.list_receipts()[0]["actor_role"]
