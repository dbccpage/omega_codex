"""Rewriting and Span Partition Compatibility Adapter.

AuthorityEffect: None.
Governing standard: Proposal Fidelity Protocol (PFP v0.2).

Note:
`SpanPartition` is a domain Value Object (immutable, value-invariant governed),
not an Aggregate Root with lifecycle operations. It is defined in
`omega_engine_pfp.domain.value_objects.span_partition`.
`SpanPartitionAggregate` is retained here as a compatibility alias.
"""

from __future__ import annotations

from omega_engine_pfp.domain.value_objects.span_partition import SpanPartition

# Compatibility alias for existing callers
SpanPartitionAggregate = SpanPartition

__all__ = ["SpanPartition", "SpanPartitionAggregate"]
