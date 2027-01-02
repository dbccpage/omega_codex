"""STORY-030-002: merge-method capability discovery."""

from __future__ import annotations

from omega_engine_governance.domain.swarm_control.merge_capability import (
    discover_merge_methods,
)


def test_allowed_set_exact_match():
    cap = discover_merge_methods(
        "dbccpage/anomalon",
        settings_fetch=lambda _r: {
            "allow_merge_commit": True,
            "allow_squash_merge": True,
            "allow_rebase_merge": False,
        },
    )
    assert cap.allowed_methods == ("merge", "squash")
    assert cap.supports("merge") is True
    assert cap.supports("rebase") is False


def test_disallowed_method_typed_residual():
    cap = discover_merge_methods(
        "dbccpage/anomalon",
        settings_fetch=lambda _r: {
            "allow_merge_commit": True,
            "allow_squash_merge": False,
            "allow_rebase_merge": False,
        },
    )
    assert cap.request("squash") == "MERGE_METHOD_UNAVAILABLE:squash"
    assert cap.request("merge") is None


def test_no_silent_method_substitution():
    cap = discover_merge_methods(
        "dbccpage/anomalon",
        settings_fetch=lambda _r: {
            "allow_merge_commit": False,
            "allow_squash_merge": False,
            "allow_rebase_merge": True,
        },
    )
    # squash refused; does not fall back to rebase
    assert cap.request("squash") == "MERGE_METHOD_UNAVAILABLE:squash"
    assert cap.supports("rebase") is True


def test_adapter_failure_residual():
    def boom(_r):
        raise OSError("down")

    cap = discover_merge_methods("dbccpage/anomalon", settings_fetch=boom)
    assert cap.residual == "MERGE_CAPABILITY_UNAVAILABLE:OSError"
    assert cap.allowed_methods == ()
