"""Canonical DAG v2 opaque-box contract definitions, constants, and primitives."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re
from typing import Any

DAG_V2_SCHEMA_VERSION = "2.0.0"
GATE_RECEIPT_SCHEMA_VERSION = "omega_codex.dag_v2_gate_receipt/1"

BUCKETS = frozenset({"DERIVED", "OWED", "IMAGINED"})
NODE_GATE_STATUSES = frozenset(
    {
        "APPROVED",
        "LEGACY_UNATTESTED",
        "OWED",
        "BLOCKED",
        "QUARANTINED_UNVERIFIED",
        "NEEDS_RE_REVIEW",
    }
)
EDGE_KINDS = frozenset(
    {
        "derives",
        "supplies_terms",
        "extends_to",
        "discharges",
        "motivates_bridge",
    }
)
DEDUCTIVE_EDGE_KINDS = frozenset(
    {
        "derives",
        "supplies_terms",
        "extends_to",
        "discharges",
    }
)
EDGE_GATE_STATUSES = frozenset(
    {
        "APPROVED",
        "LEGACY_UNATTESTED",
        "BLOCKED",
        "QUARANTINED_UNVERIFIED",
    }
)
EDGE_DOC_APPROVAL_STATUSES = frozenset(
    {
        "APPROVED",
        "PENDING",
        "REJECTED",
        "LEGACY_UNATTESTED",
    }
)
LOCATOR_KINDS = frozenset(
    {
        "local_disk",
        "git_blob",
        "lean_decl",
        "rust_check",
        "vector_store",
        "postgres_pgvector",
        "graph_db",
        "object_storage",
        "external_uri",
    }
)
EXTERNAL_URI_SCHEMES = frozenset({"zenodo", "arxiv", "doi", "url"})
GATE_TARGET_KINDS = frozenset({"node", "edge", "subgraph", "proposal"})
GATE_RECEIPT_STATUSES = frozenset({"PASS", "BLOCKED", "QUARANTINED"})
REQUIRED_GATE_CHECKS: tuple[str, ...] = (
    "SCHEMA_VALID",
    "BIDIRECTIONAL_LINK_INTACT",
    "ACYCLIC_DEDUCTIVE",
    "TERMS_SUPPLIED",
    "EDGE_DOCS_COMPLETE",
    "LOCATOR_HASH_VALID",
    "LEAN_AXIOM_AND_RECEIPT_VALID",
    "RUST_RECEIPT_VALID",
    "TAXONOMY_REVIEW_CURRENT",
)
CORE_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_CORE_LEAN_AXIOMS = frozenset(
    {"Classical.choice", "choice", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

BLOB_TRUNCATION_THRESHOLD_BYTES = 256 * 1024
BLOB_HEAD_EXCERPT_BYTES = 8 * 1024

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_UTC_ISO_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|\+00:00)$"
)


@dataclass(frozen=True, slots=True)
class ContractViolation:
    """Single deterministic contract violation record."""

    code: str
    path: str
    message: str


@dataclass(frozen=True, slots=True)
class ValidationResult:
    """Aggregate fail-closed validation result."""

    ok: bool
    violations: tuple[ContractViolation, ...]

    @classmethod
    def from_violations(cls, violations: list[ContractViolation]) -> ValidationResult:
        return cls(ok=len(violations) == 0, violations=tuple(violations))

    def codes(self) -> set[str]:
        return {v.code for v in self.violations}

    def raise_if_failed(self, context: str = "contract validation") -> None:
        if not self.ok:
            summary = "; ".join(f"[{v.code}] {v.path}: {v.message}" for v in self.violations)
            raise AssertionError(f"{context} failed ({len(self.violations)} violation(s)): {summary}")


def is_strict_int(value: Any) -> bool:
    """Reject Python bools masquerading as ints (isinstance(True, int) is True)."""
    return isinstance(value, int) and not isinstance(value, bool)


def is_sha256_hex(value: Any) -> bool:
    """Return True iff value is a lowercase 64-char hex SHA-256 string."""
    return isinstance(value, str) and bool(_SHA256_RE.match(value))


def is_utc_iso_timestamp(value: Any) -> bool:
    """Return True iff value is a UTC ISO-8601 timestamp string."""
    return isinstance(value, str) and bool(_UTC_ISO_RE.match(value))


def normalize_statement(statement: str) -> str:
    """Normalize line endings for cross-platform statement_sha256 stability."""
    return statement.replace("\r\n", "\n")


def compute_sha256_text(text: str) -> str:
    """Compute SHA-256 digest of line-ending-normalized UTF-8 text."""
    return hashlib.sha256(normalize_statement(text).encode("utf-8")).hexdigest()


def compute_sha256_bytes(data: bytes) -> str:
    """Compute SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def make_edge_id(from_id: str, kind: str, to_id: str) -> str:
    """Return deterministic edge identifier matching PROJECT.md § 2."""
    return f"EDGE::{from_id}::{kind}::{to_id}"
