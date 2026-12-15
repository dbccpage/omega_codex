"""Pure domain entities for the Omega Codex Reader snapshot aggregate."""

from __future__ import annotations

from dataclasses import dataclass

from .value_objects import GitRevision, LocatorHealthStatus, PlaceGroup, StatusCategory


@dataclass(frozen=True)
class TermRecord:
    term_name: str
    supplier_claim_id: str


@dataclass(frozen=True)
class ClaimRecord:
    id: str
    code: str
    title: str
    statement: str
    bucket: str
    status_detail: str
    status_category: StatusCategory
    is_open_obligation: bool
    layer: str
    place: str
    holds_on: tuple[str, ...]
    defines_terms: tuple[str, ...]
    statement_sha256: str
    metadata: dict[str, object]
    gate_status: str = "LEGACY_UNATTESTED"
    revision: int = 1
    gate_receipt_sha256: str | None = None
    primary_subject_key: str | None = None
    primary_subject_code: str | None = None
    taxonomy_review: dict[str, object] | None = None
    outgoing_edge_ids: tuple[str, ...] = ()
    incoming_edge_ids: tuple[str, ...] = ()


@dataclass(frozen=True)
class EdgeRecord:
    ordinal: int
    from_id: str
    to_id: str
    kind: str
    is_deductive: bool
    note: str


@dataclass(frozen=True)
class EvidenceRecord:
    ordinal: int
    claim_id: str
    role: str
    raw_ref: str
    resolved_path: str | None
    fragment: str | None
    symbol: str | None
    annotation: str | None
    path_exists: bool


@dataclass(frozen=True)
class BlobRecord:
    git_blob: str
    byte_size: int
    content_type: str
    storage_key: str | None
    body_omitted: bool
    head_excerpt: str | None
    head_excerpt_lines: int
    sample_path: str
    is_truncated: bool = False
    storage_object_sha256: str | None = None
    cas_provider: str = "supabase"


@dataclass(frozen=True)
class TrackedFileRecord:
    path: str
    git_mode: str
    git_blob: str
    bytes: int
    topic: str
    kind: str
    preferred_path: str
    same_blob_paths: int
    owner_ids: tuple[str, ...]
    previous_paths: tuple[str, ...]


@dataclass(frozen=True)
class RungRecord:
    rung_key: str
    rung_order: int
    name: str
    about: str
    exit_test: str
    status: str
    forced_summary: str
    admitted_summary: str
    missing_summary: str


@dataclass(frozen=True)
class ReadingStepRecord:
    rung: str
    step_in_rung: int
    dag_id: str
    caption: str
    price_or_result_on_terms: str
    rung_section: str
    open_obligations_in_closure: tuple[str, ...]
    input_closure_dag_ids: tuple[str, ...]
    priced_intermediate_steps: tuple[dict[str, str], ...]
    direct_terms_and_suppliers: tuple[tuple[str, str], ...]
    inherited_terms_and_suppliers: tuple[tuple[str, str], ...]
    ledger_gap: str
    remaining_obligation: str


@dataclass(frozen=True)
class RungMicroStepRecord:
    rung: str
    row_ordinal: int
    section: str
    dag_id: str
    step_in_record: int
    step_label: str
    price: str
    direct_terms: str
    dag_status: str


@dataclass(frozen=True)
class OpenObligationRecord:
    dag_id: str
    place: str
    place_group: PlaceGroup
    dag_status: str
    status_category: StatusCategory
    title: str
    statement: str
    source_documents: tuple[str, ...]
    local_followup: str


@dataclass(frozen=True)
class ClaimMapLinkRecord:
    ordinal: int
    dag_id: str
    ledger_claim_id: str
    link_strength: str
    ledger_status: str
    ledger_lines: str
    has_atlas_prose: bool
    atlas_prose_lines: tuple[int, ...]


@dataclass(frozen=True)
class AtlasPassageRecord:
    source_line: int
    heading: str
    body: str


@dataclass(frozen=True)
class AtlasSectionRecord:
    ordinal: int
    level: int
    anchor: str
    heading: str
    line_start: int
    line_end: int
    body: str
    referenced_ids: tuple[str, ...]


@dataclass(frozen=True)
class ChangelogEntryRecord:
    ordinal: int
    heading: str
    line_start: int
    body: str
    referenced_ids: tuple[str, ...]


@dataclass(frozen=True)
class ProvenanceEntryRecord:
    ordinal: int
    current_path: str
    source_path: str
    sha256: str
    size_bytes: int
    edited_after_copy: bool
    category: str


@dataclass(frozen=True)
class TfqmRecord:
    ordinal: int
    source_revision: str
    record_type: str
    record_id: str
    stage: str
    status: str
    joint_inputs: tuple[str, ...]
    output_id: str
    summary: str


@dataclass(frozen=True)
class WallAssetRecord:
    asset_key: str
    title: str
    rung: str | None
    media_type: str
    byte_size: int
    storage_key: str
    source_path: str


@dataclass(frozen=True)
class SubjectSystemRecord:
    system: str
    domain: str
    label: str
    url: str | None
    code_pattern: str | None
    cross_domain_default_edge: str
    verifier_adapter: str | None = None


@dataclass(frozen=True)
class SubjectRefRecord:
    claim_id: str
    subject_role: str
    subject_system: str
    subject_code: str
    subject_key: str
    subject_label: str
    review_slug: str | None = None
    statement_sha256: str | None = None


@dataclass(frozen=True)
class ArtifactLocatorRecord:
    owner_kind: str
    owner_id: str
    locator_ordinal: int
    kind: str
    role: str
    target_ref: str
    content_sha256: str | None
    health_status: LocatorHealthStatus
    byte_size: int | None
    is_truncated: bool
    body_omitted: bool
    head_excerpt: str | None
    storage_object_sha256: str | None
    locator_json: dict[str, object]


@dataclass(frozen=True)
class EdgeTermsDocRecord:
    edge_id: str
    doc_ordinal: int
    doc_id: str
    title: str
    rule_ids: tuple[str, ...]
    terms_applied: tuple[str, ...]
    rationale: str
    countermodels_and_excluded_scope: tuple[str, ...]
    witness_locators: tuple[dict[str, object], ...]
    approval_status: str
    doc_sha256: str
    reviewer_ref: str | None = None


@dataclass(frozen=True)
class EdgeTransitionV2Record:
    edge_id: str
    from_id: str
    to_id: str
    kind: str
    is_deductive: bool
    premise_group_ids: tuple[str, ...]
    terms_applied: tuple[str, ...]
    gate_status: str
    gate_receipt_sha256: str | None
    note: str
    note_sha256: str | None = None


@dataclass(frozen=True)
class GateReceiptRecord:
    receipt_sha256: str
    target_id: str
    target_kind: str
    mode: str | None
    status: str
    checks: tuple[dict[str, object], ...]
    summary: dict[str, object]
    evaluated_at_utc: str


@dataclass(frozen=True)
class SnapshotBundle:
    revision: GitRevision
    claim_map_revision: str | None
    preferred_path_rule: str
    terms: tuple[TermRecord, ...]
    claims: tuple[ClaimRecord, ...]
    edges: tuple[EdgeRecord, ...]
    evidence: tuple[EvidenceRecord, ...]
    blobs: tuple[BlobRecord, ...]
    files: tuple[TrackedFileRecord, ...]
    rungs: tuple[RungRecord, ...]
    reading_steps: tuple[ReadingStepRecord, ...]
    rung_micro_steps: tuple[RungMicroStepRecord, ...]
    open_obligations: tuple[OpenObligationRecord, ...]
    claim_map_links: tuple[ClaimMapLinkRecord, ...]
    atlas_passages: tuple[AtlasPassageRecord, ...]
    atlas_sections: tuple[AtlasSectionRecord, ...]
    changelog_entries: tuple[ChangelogEntryRecord, ...]
    provenance_entries: tuple[ProvenanceEntryRecord, ...]
    tfqm_records: tuple[TfqmRecord, ...]
    wall_assets: tuple[WallAssetRecord, ...]
    tfqm_migration_markdown: str
    atlas_readme_markdown: str
    dag_schema_version: str = "1.0.0"
    snapshot_seq: int = 1
    subject_systems: tuple[SubjectSystemRecord, ...] = ()
    claim_subjects: tuple[SubjectRefRecord, ...] = ()
    edges_v2: tuple[EdgeTransitionV2Record, ...] = ()
    edge_terms_docs: tuple[EdgeTermsDocRecord, ...] = ()
    artifact_locators: tuple[ArtifactLocatorRecord, ...] = ()
    gate_receipts: tuple[GateReceiptRecord, ...] = ()
