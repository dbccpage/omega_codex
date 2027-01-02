"""The action allowance a teamwork run needs, sized from its own plan (review F4).

The old fixed default of 48 did not fit one repair: a 22-seat v4 run with one
repair reached step 55 (fastapi_13920). The allowance is now an upper bound read
off the plan, so it is a cap against runaway loops, not a target:

    seats                          every planned seat once (hella, intake, build,
                                   reviewers, learner)
  + native intake                  1 on v4
  + repairs x (1 + reviewers)      each repair turn and a full re-review lap
  + candidates x host steps        each candidate is checked: v4 runs native
                                   gates before and after the check (3), v3 the
                                   check alone (1); candidates = 1 + repairs
  + finish                         DDC store, digest, DDC complete, native finish
                                   on v4, one host-checked learning pass and a
                                   learning correction turn and its store (2), and
                                   the feedback-policy digest (1)

An explicit --max-actions still wins. Historical v3 runs keep their recorded 48,
because action ids hash the allowance. AuthorityEffect: None.
"""

from __future__ import annotations

from .brief import RETINUE_ROLE_ORDER

V4 = "omega.woland.teamwork.v4"


def _reviewer_count() -> int:
    # Positions 6..20 of the fixed roster are the review lap (brief._retinue_stage).
    return len(RETINUE_ROLE_ORDER[6:21])


def planned_action_allowance(*, max_repairs: int, workflow_version: str) -> int:
    """Upper bound on the actions this plan can take; see the module docstring."""
    if max_repairs < 0:
        raise ValueError("REPAIR_ALLOWANCE_INVALID")
    v4 = workflow_version == V4
    seats = len(RETINUE_ROLE_ORDER)
    host_per_candidate = 3 if v4 else 1
    candidates = 1 + max_repairs
    finish = 3 + (1 if v4 else 0) + host_per_candidate + 2 + 1
    return (seats + (1 if v4 else 0) + max_repairs * (1 + _reviewer_count())
            + candidates * host_per_candidate + finish)
