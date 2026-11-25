"""Act VII status vocabulary. AuthorityEffect: None."""

from __future__ import annotations

import pytest
from adversary.domain.models import BOUT_STATUSES

pytestmark = pytest.mark.xfail(strict=True, reason="BLOCKED_ON_DECISION D-wo_005-1")


def test_the_bout_statuses_use_check_passed() -> None:
    assert "CHECK_PASSED" in BOUT_STATUSES
    assert "ABLATED_WOULD_PASS_CHECK" in BOUT_STATUSES
    assert "AUTHORIZED" not in BOUT_STATUSES
    assert "ABLATED_WOULD_AUTHORIZE" not in BOUT_STATUSES


def test_a_legacy_status_is_refused_by_name() -> None:
    from adversary.domain.legacy_bout_wire import PRE_RENAME_STATUSES

    assert PRE_RENAME_STATUSES == {
        "AUTHORIZED": "CHECK_PASSED",
        "ABLATED_WOULD_AUTHORIZE": "ABLATED_WOULD_PASS_CHECK",
    }
