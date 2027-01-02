from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.postmerge_closure_census import (
    PrNotClosedError,
    verify_postmerge_pr_closure,
)


def test_verify_postmerge_pr_closure_success() -> None:
    census = verify_postmerge_pr_closure(
        merged_pr_id=125,
        observed_open_pr_ids=[126, 127, 128],
    )
    assert census.merged_pr_id == 125
    assert census.is_closed is True
    assert 125 not in census.observed_open_pr_ids
    assert len(census.census_digest) == 64


def test_verify_postmerge_pr_closure_still_open_refuses() -> None:
    with pytest.raises(PrNotClosedError, match="declared merged but remains in open PR census"):
        verify_postmerge_pr_closure(
            merged_pr_id=125,
            observed_open_pr_ids=[124, 125, 126],
        )
