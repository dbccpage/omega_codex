"""Pure domain models for Codex Studio 6NF relvars and read projections."""

from __future__ import annotations

import re
from dataclasses import dataclass
from enum import StrEnum

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)

_DAG_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{1,127}$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def _require_strict_nonneg_int(value: object, field_name: str) -> int:
    """Reject booleans (bool subclasses int in Python) and negatives."""
    if type(value) is not int or value < 0:
        raise ValueError(f"{field_name} must be a non-negative int (got {value!r})")
    return value


class StageKey(StrEnum):
    """Canonical pipeline stages including single-stage finite physics."""

    S01_FLOOR = "s01_floor"
    S02_DISTINCTION = "s02_distinction"
    S03_OPERATIONS = "s03_operations"
    S04_STABILIZATION = "s04_stabilization"
    S05_INFORMATION = "s05_information"
    S06_GEOMETRY_METRIC = "s06_geometry_metric"
    S07_DYNAMICS_ACTION = "s07_dynamics_action"
    S08_GAUGE_SYMMETRY = "s08_gauge_symmetry"
    S09_FINITE_PHYSICS_QUANTUM = "s09_finite_physics_quantum"
    S10_RELATIVITY_CAUSAL = "s10_relativity_causal"
    S11_COSMOS_HORIZON = "s11_cosmos_horizon"
    X01_BRANCHES = "x01_branches"
    X02_OPEN_OBLIGATIONS = "x02_open_obligations"
    X03_COUNTERS = "x03_counters"
    X04_INTAKE = "x04_intake"


class ReadinessColor(StrEnum):
    """Closed readiness state vocabulary."""

    GREEN = "green"
    YELLOW = "yellow"
    RED = "red"
    GRAY = "gray"


class BucketCode(StrEnum):
    """Closed epistemic bucket classification."""

    A1 = "A1"
    A2 = "A2"
    A3 = "A3"
    B1 = "B1"
    B2 = "B2"
    C1 = "C1"
    C2 = "C2"
    D1 = "D1"
    D2 = "D2"
    U1 = "U1"


class EdgeKind(StrEnum):
    """Closed dependency edge vocabulary using Terms terminology."""

    PROVES = "proves"
    SUPPLIES_TERMS = "supplies_terms"
    REFINES = "refines"
    OBSTRUCTS = "obstructs"
    NEXT_IN_SPINE = "next_in_spine"
    CITES = "cites"
    DERIVES = "derives"
    EXTENDS_TO = "extends_to"
    MOTIVATES_BRIDGE = "motivates_bridge"


class SourceBucket(StrEnum):
    """Closed source bucket classification from derivation_dag.json."""

    DERIVED = "DERIVED"
    OWED = "OWED"
    IMAGINED = "IMAGINED"


class StatusDetail(StrEnum):
    """Closed status_detail vocabulary observed across the live DAG."""

    OPEN_PROOF_OBLIGATION = "OPEN_PROOF_OBLIGATION"
    DISCHARGED_PROOF_OBLIGATION = "DISCHARGED_PROOF_OBLIGATION"
    LEAN4_VERIFIED = "LEAN4_VERIFIED"
    LEAN4_AND_RUST_VERIFIED = "LEAN4_AND_RUST_VERIFIED"
    RUST_VERIFIED = "RUST_VERIFIED"
    DERIVED_CONDITIONALLY = "DERIVED_CONDITIONALLY"
    PRICED_PROOF_OBLIGATION = "PRICED_PROOF_OBLIGATION"
    ARCHIVED_UNREPLAYED_PAPER = "ARCHIVED_UNREPLAYED_PAPER"
    SUPPLIED_HOST_TERMS = "SUPPLIED_HOST_TERMS"
    PLANNED_STAGE = "PLANNED_STAGE"
    UNRECONSTRUCTED_EMPIRICAL_WORKFLOW = "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"
    LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS = "LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS"
    UNFREEZING_CHOICE = "UNFREEZING_CHOICE"


@dataclass(frozen=True, slots=True)
class DagId:
    """Validated DAG node identifier."""

    value: str

    def __post_init__(self) -> None:
        if not isinstance(self.value, str) or not _DAG_ID_RE.fullmatch(self.value) or ".." in self.value:
            raise ValueError(f"Invalid DagId: {self.value!r}")

    @classmethod
    def parse(cls, raw: object) -> Result[DagId, Refusal]:
        if not isinstance(raw, str) or not _DAG_ID_RE.fullmatch(raw) or ".." in raw:
            return Err(Refusal(StudioErrorCode.INVALID_DAG_ID, f"Invalid DagId: {raw!r}", subject=str(raw)))
        return Ok(cls(raw))


@dataclass(frozen=True, slots=True)
class Sha256Digest:
    """Validated 64-hex-character lowercase SHA-256 digest."""

    value: str

    def __post_init__(self) -> None:
        if not isinstance(self.value, str) or not _SHA256_RE.fullmatch(self.value):
            raise ValueError(f"Invalid Sha256Digest: {self.value!r}")

    @classmethod
    def parse(cls, raw: object) -> Result[Sha256Digest, Refusal]:
        if not isinstance(raw, str) or not _SHA256_RE.fullmatch(raw):
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_SHA256,
                    f"SHA-256 digest must be 64 lowercase hex characters: {raw!r}",
                    subject=str(raw),
                )
            )
        return Ok(cls(raw))


@dataclass(frozen=True, slots=True)
class ClosureInput:
    """Pure input descriptor for transitive closure hashing."""

    artifact_id: str
    content_sha256: Sha256Digest
    parent_artifact_ids: tuple[str, ...] = ()
    term_ids: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.artifact_id, str) or not self.artifact_id or ".." in self.artifact_id:
            raise ValueError(f"Invalid artifact_id: {self.artifact_id!r}")
        if not isinstance(self.content_sha256, Sha256Digest):
            raise TypeError("content_sha256 must be Sha256Digest")


@dataclass(frozen=True, slots=True)
class ClosureDigest:
    """Computed deterministic transitive closure digest for an artifact."""

    artifact_id: str
    content_sha256: Sha256Digest
    closure_sha256: Sha256Digest
    toolchain_sha256: Sha256Digest
    dependency_count: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.dependency_count, "dependency_count")


@dataclass(frozen=True, slots=True)
class KwikNodeView:
    """Know-What-Is-Known projection row for one DAG node."""

    dag_id: str
    stage_key: str
    bucket_code: str
    readiness_color: ReadinessColor
    statement: str
    proof_anchor_count: int
    fresh_receipt_count: int
    stale_receipt_count: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.proof_anchor_count, "proof_anchor_count")
        _require_strict_nonneg_int(self.fresh_receipt_count, "fresh_receipt_count")
        _require_strict_nonneg_int(self.stale_receipt_count, "stale_receipt_count")


@dataclass(frozen=True, slots=True)
class KwioNodeDeficit:
    """Know-What-Is-Owed deficit row for one DAG node."""

    dag_id: str
    stage_key: str
    deficit_kind: str
    blocking_reason: str
    priority_rank: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.priority_rank, "priority_rank")


@dataclass(frozen=True, slots=True)
class StageRollupRow:
    """Live Long Rectangle stage summary row."""

    stage_key: str
    node_count: int
    green_count: int
    yellow_count: int
    red_count: int
    gray_count: int
    open_obligation_count: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.node_count, "node_count")
        _require_strict_nonneg_int(self.green_count, "green_count")
        _require_strict_nonneg_int(self.yellow_count, "yellow_count")
        _require_strict_nonneg_int(self.red_count, "red_count")
        _require_strict_nonneg_int(self.gray_count, "gray_count")
        _require_strict_nonneg_int(self.open_obligation_count, "open_obligation_count")


@dataclass(frozen=True, slots=True)
class SchemaInvariantReport:
    """Structural audit result verifying Codd 6NF + zero-NULL database invariants."""

    schema_name: str
    nullable_base_column_count: int
    array_column_count: int
    trigger_count: int
    base_table_count: int
    view_count: int
    partition_count: int
    passed: bool
    violations: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.nullable_base_column_count, "nullable_base_column_count")
        _require_strict_nonneg_int(self.array_column_count, "array_column_count")
        _require_strict_nonneg_int(self.trigger_count, "trigger_count")
        _require_strict_nonneg_int(self.base_table_count, "base_table_count")
        _require_strict_nonneg_int(self.view_count, "view_count")
        _require_strict_nonneg_int(self.partition_count, "partition_count")
        if type(self.passed) is not bool:
            raise TypeError(f"passed must be bool, got {type(self.passed).__name__}")
