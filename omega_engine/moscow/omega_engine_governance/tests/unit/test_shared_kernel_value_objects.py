"""Unit tests for omega_engine_governance Shared Kernel Value Objects.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_governance.domain.shared_kernel.value_objects import (
    Digest,
    DigestKind,
    DomainInvariantError,
    Epoch,
    FenceToken,
    Identifier,
    IdKind,
    RepoPath,
    RepositoryPath,
    SequenceNumber,
    TimestampUtc,
    UtcTimestamp,
)


def test_identifier_transitive_equality_and_hash_contract() -> None:
    id1 = Identifier("candidate-123", IdKind.CANDIDATE)
    id2 = Identifier("candidate-123", IdKind.CANDIDATE)
    id3 = Identifier("candidate-123", IdKind.DECISION)
    id4 = Identifier("other-456", IdKind.CANDIDATE)

    # Transitive exact-type equality
    assert id1 == id2
    assert id2 == id1
    assert id1 != id3
    assert id1 != id4
    assert hash(id1) == hash(id2)
    assert str(id1) == "candidate-123"

    with pytest.raises(DomainInvariantError, match="ID_KIND_MISMATCH"):
        Identifier.decision(Identifier("candidate-123", IdKind.GENERIC))

    with pytest.raises(DomainInvariantError):
        Identifier("", IdKind.CANDIDATE)
    with pytest.raises(DomainInvariantError):
        Identifier("   ", IdKind.CANDIDATE)


def test_digest_transitive_equality_and_hash_contract() -> None:
    sha_str = "a" * 64
    d1 = Digest(sha_str, DigestKind.SHA256)
    d2 = Digest(sha_str, DigestKind.SHA256)
    d3 = Digest(sha_str, DigestKind.POLICY)
    d4 = Digest("b" * 64, DigestKind.SHA256)

    # Transitive exact-type equality
    assert d1 == d2
    assert d2 == d1
    assert d1 != d3
    assert d1 != d4
    assert hash(d1) == hash(d2)
    assert d1.as_bytes() == bytes.fromhex(sha_str)

    with pytest.raises(DomainInvariantError, match="DIGEST_KIND_MISMATCH"):
        Digest.policy(Digest(sha_str, DigestKind.SHA256))

    with pytest.raises(DomainInvariantError):
        Digest("invalid-hex", DigestKind.SHA256)


def test_monotonic_integer_value_objects() -> None:
    epoch = Epoch(1)
    assert int(epoch) == 1
    assert epoch.bump() == Epoch(2)
    assert epoch.next() == Epoch(2)

    with pytest.raises(DomainInvariantError):
        Epoch(-1)

    fence = FenceToken(5)
    assert int(fence) == 5
    assert fence.next_token() == FenceToken(6)
    assert fence.is_stale_compared_to(FenceToken(10))

    with pytest.raises(DomainInvariantError):
        FenceToken(-1)

    seq = SequenceNumber(0)
    assert int(seq) == 0
    assert seq.next() == SequenceNumber(1)

    with pytest.raises(DomainInvariantError):
        SequenceNumber(-1)


def test_temporal_value_objects() -> None:
    ts1 = UtcTimestamp.from_iso("2026-08-01T00:00:00Z")
    ts2 = TimestampUtc.from_iso("2026-08-01T01:00:00Z")

    assert ts1.is_before(ts2)
    assert ts2.is_after(ts1)
    assert ts1.is_expired_at(ts2)
    assert not ts2.is_expired_at(ts1)
    assert ts1 == UtcTimestamp.from_iso("2026-08-01T00:00:00+00:00")


def test_repository_path_value_object() -> None:
    p1 = RepoPath("src/governance/policy.py")
    p2 = RepositoryPath("src/governance/policy.py")
    assert p1 == p2
    assert p1.is_under("src/governance")
    assert p1.conflicts_with("src/governance/policy.py")

    with pytest.raises(DomainInvariantError):
        RepoPath("/absolute/path")
    with pytest.raises(DomainInvariantError):
        RepoPath("../escape/path")
