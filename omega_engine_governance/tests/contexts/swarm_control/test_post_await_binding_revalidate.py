from __future__ import annotations

from omega_engine_governance.domain.swarm_control.candidate_binding import (
    build_candidate_binding,
)
from omega_engine_governance.domain.swarm_control.post_await_revalidate import (
    record_await,
    resume_and_revalidate,
)


def _b(head="h" * 40, tree="t" * 40):
    return build_candidate_binding(
        repository="r",
        pr_number=9,
        base_sha="b" * 40,
        head_sha=head,
        merge_base_sha="m" * 40,
        tree_sha=tree,
    )


def test_head_change_refuse():
    bound = record_await(_b(head="1" * 40))
    r = resume_and_revalidate(
        bound,
        live_head_sha="2" * 40,
        live_base_sha="b" * 40,
        live_merge_base_sha="m" * 40,
        live_tree_sha="t" * 40,
    )
    assert r.ok is False
    assert r.residual == "STALE_AFTER_HEAD_CHANGE"


def test_unchanged_allows():
    b = _b()
    bound = record_await(b)
    r = resume_and_revalidate(
        bound,
        live_head_sha=b.head_sha,
        live_base_sha=b.base_sha,
        live_merge_base_sha=b.merge_base_sha,
        live_tree_sha=b.tree_sha,
    )
    assert r.ok is True
    assert r.residual is None
