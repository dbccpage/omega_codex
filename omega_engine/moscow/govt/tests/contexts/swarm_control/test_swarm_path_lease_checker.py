"""STORY-030-005: path and exclusive-resource lease checker."""

from __future__ import annotations

from omega_engine_governance.domain.swarm_control.lease_denied import (
    LeaseDenied,
)
from omega_engine_governance.domain.swarm_control.lease_grant import (
    LeaseGrant,
)
from omega_engine_governance.domain.swarm_control.path_lease_registry import (
    PathLeaseRegistry,
)

def test_two_packets_same_write_path_deny():
    reg = PathLeaseRegistry()
    g1 = reg.grant("p1", ["a/x.py"])
    assert isinstance(g1, LeaseGrant)
    g2 = reg.grant("p2", ["a/x.py"])
    assert isinstance(g2, LeaseDenied)
    assert g2.residual == "SHARED_RESOURCE_REQUIRED"
    assert g2.holder == "p1"
    assert g2.conflict_paths == ("a/x.py",)

def test_disjoint_paths_grant():
    reg = PathLeaseRegistry()
    assert isinstance(reg.grant("p1", ["a/"]), LeaseGrant)
    assert isinstance(reg.grant("p2", ["b/"]), LeaseGrant)
    assert set(reg.list_active()) == {"p1", "p2"}

def test_stacked_dependency_with_owner_grant():
    reg = PathLeaseRegistry()
    assert isinstance(reg.grant("owner", ["shared/f.py"]), LeaseGrant)
    stacked = reg.grant("child", ["shared/f.py"], stacked_under="owner")
    assert isinstance(stacked, LeaseGrant)

def test_exact_conflict_path_in_residual():
    reg = PathLeaseRegistry()
    reg.grant("p1", ["x/y.rs", "x/z.rs"], exclusive_resources=["mutex:main"])
    denied = reg.grant("p2", ["x/y.rs"], exclusive_resources=["mutex:main"])
    assert isinstance(denied, LeaseDenied)
    assert denied.conflict_paths == ("x/y.rs",)
    assert denied.conflict_resources == ("mutex:main",)

def test_revoke_releases_paths():
    reg = PathLeaseRegistry()
    reg.grant("p1", ["a/"])
    assert reg.revoke("p1") is True
    assert isinstance(reg.grant("p2", ["a/"]), LeaseGrant)
