//! Pure domain models for DAG v2 verification and fail-closed gate receipts.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::PathBuf;
use thiserror::Error;

pub const DAG_V2_SCHEMA_VERSION: &str = "2.0.0";
pub const GATE_RECEIPT_SCHEMA_VERSION: &str = "omega_codex.dag_v2_gate_receipt/1";

pub const ALLOWED_STATUS_DETAILS: [&str; 14] = [
    "LEAN4_VERIFIED",
    "LEAN4_AND_RUST_VERIFIED",
    "RUST_VERIFIED",
    "DERIVED_CONDITIONALLY",
    "LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS",
    "OPEN_PROOF_OBLIGATION",
    "PRICED_PROOF_OBLIGATION",
    "DISCHARGED_PROOF_OBLIGATION",
    "PLANNED_STAGE",
    "SUPPLIED_HOST_TERMS",
    "UNFREEZING_CHOICE",
    "ARCHIVED_UNREPLAYED_PAPER",
    "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW",
    "QUARANTINED_CANDIDATE",
];

#[derive(Debug, Error)]
pub enum GateError {
    #[error("I/O failure at {path_hint}: {detail}")]
    Io { path_hint: String, detail: String },
    #[error("JSON parse error in {origin}: {detail}")]
    JsonParse { origin: String, detail: String },
    #[error("JSON serialization error: {0}")]
    JsonSerialize(String),
    #[error("Path traversal or invalid relative path: {0}")]
    UnsafePath(String),
    #[error("Regex or pattern compilation failure in {origin}: {detail}")]
    PatternError { origin: String, detail: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum VerifyMode {
    Strict,
    #[serde(rename = "migrated-baseline")]
    MigratedBaseline,
}

impl VerifyMode {
    pub fn as_str(self) -> &'static str {
        match self {
            VerifyMode::Strict => "strict",
            VerifyMode::MigratedBaseline => "migrated-baseline",
        }
    }
}

#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub mode: VerifyMode,
    pub repo_root: PathBuf,
    pub dag_v2_root: PathBuf,
    pub taxonomy_dir: Option<PathBuf>,
    pub target_node: Option<String>,
    pub target_edge: Option<String>,
    pub run_checks: bool,
    pub fail_on_skips: bool,
    pub offline_only: bool,
    pub require_explicit_correspondence: bool,
}

impl VerifyOptions {
    pub fn new(repo_root: PathBuf, dag_v2_root: PathBuf) -> Self {
        Self {
            mode: VerifyMode::Strict,
            repo_root,
            dag_v2_root,
            taxonomy_dir: None,
            target_node: None,
            target_edge: None,
            run_checks: false,
            fail_on_skips: false,
            offline_only: true,
            require_explicit_correspondence: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Bucket {
    Derived,
    Owed,
    Imagined,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum NodeGateStatus {
    Approved,
    LegacyUnattested,
    Owed,
    Blocked,
    QuarantinedUnverified,
    NeedsReReview,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind {
    Derives,
    SuppliesTerms,
    ExtendsTo,
    Discharges,
    MotivatesBridge,
}

impl EdgeKind {
    pub fn expected_is_deductive(self) -> bool {
        !matches!(self, EdgeKind::MotivatesBridge)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            EdgeKind::Derives => "derives",
            EdgeKind::SuppliesTerms => "supplies_terms",
            EdgeKind::ExtendsTo => "extends_to",
            EdgeKind::Discharges => "discharges",
            EdgeKind::MotivatesBridge => "motivates_bridge",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum EdgeGateStatus {
    Approved,
    LegacyUnattested,
    Blocked,
    QuarantinedUnverified,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum DocApprovalStatus {
    Approved,
    Pending,
    Rejected,
    LegacyUnattested,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SubjectRole {
    Primary,
    Secondary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubjectRef {
    pub system: String,
    pub code: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub key: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub role: Option<SubjectRole>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub review_slug: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaxonomyReview {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewed_statement_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub topic_review: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slug: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub status: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rationale: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub matching_source: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comparison: Option<BTreeMap<String, serde_json::Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewed_at_utc: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ExternalScheme {
    Zenodo,
    Arxiv,
    Doi,
    Url,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ArtifactLocator {
    LocalDisk {
        role: String,
        path: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        line_start: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        line_end: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        content_sha256: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        symbol: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        note: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    GitBlob {
        role: String,
        repo: String,
        commit_sha: String,
        path: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        git_blob_sha: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        line_start: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        line_end: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        symbol: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    LeanDecl {
        role: String,
        module: String,
        file: String,
        theorems: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        receipt_path: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        allowed_axioms: Option<Vec<String>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_sha256: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    RustCheck {
        role: String,
        #[serde(rename = "crate")]
        crate_name: String,
        target: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        test_name: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        file: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        receipt_path: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        bound_sha256: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    VectorStore {
        role: String,
        provider: String,
        store_id: String,
        file_id: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        chunk_id: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        embedding_text_sha256: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    PostgresPgvector {
        role: String,
        dsn_alias: String,
        schema: String,
        table: String,
        primary_key: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        snapshot_revision: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    GraphDb {
        role: String,
        engine: String,
        node_uri: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        query: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    ObjectStorage {
        role: String,
        provider: String,
        bucket: String,
        storage_key: String,
        content_sha256: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        byte_size: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
    ExternalUri {
        role: String,
        scheme: ExternalScheme,
        uri: String,
        identifier: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cached_cas_sha256: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        triage_disposition: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        correspondence_status: Option<String>,
    },
}

impl ArtifactLocator {
    pub fn correspondence_status(&self) -> Option<&str> {
        match self {
            ArtifactLocator::LocalDisk { correspondence_status, .. }
            | ArtifactLocator::GitBlob { correspondence_status, .. }
            | ArtifactLocator::LeanDecl { correspondence_status, .. }
            | ArtifactLocator::RustCheck { correspondence_status, .. }
            | ArtifactLocator::VectorStore { correspondence_status, .. }
            | ArtifactLocator::PostgresPgvector { correspondence_status, .. }
            | ArtifactLocator::GraphDb { correspondence_status, .. }
            | ArtifactLocator::ObjectStorage { correspondence_status, .. }
            | ArtifactLocator::ExternalUri { correspondence_status, .. } => {
                correspondence_status.as_deref()
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PriceEvidence {
    pub derivation: String,
    pub lean_theorems: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimAlignment {
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewed: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewed_statement_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiscrepancyRecord {
    pub recorded: String,
    pub previous_statement: String,
    pub finding: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DagNodeV2 {
    pub schema_version: String,
    pub id: String,
    pub code: String,
    pub title: String,
    pub statement: String,
    pub statement_sha256: String,
    pub bucket: Bucket,
    pub status_detail: String,
    pub layer: String,
    pub holds_on: Vec<String>,
    #[serde(default)]
    pub defines_terms: Vec<String>,
    #[serde(default)]
    pub subjects: Vec<SubjectRef>,
    #[serde(default)]
    pub outgoing_edge_ids: Vec<String>,
    #[serde(default)]
    pub incoming_edge_ids: Vec<String>,
    #[serde(default)]
    pub artifacts: Vec<ArtifactLocator>,
    pub revision: u64,
    pub gate_status: NodeGateStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub research_map_refs: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub claim_role: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub price_evidence: Option<PriceEvidence>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub claim_alignment: Option<ClaimAlignment>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_class: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub discrepancy_record: Option<DiscrepancyRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub related_results: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub legacy_source_record: Option<BTreeMap<String, serde_json::Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub taxonomy_review: Option<TaxonomyReview>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_receipt_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EdgeTermsDoc {
    pub doc_id: String,
    pub title: String,
    pub rule_ids: Vec<String>,
    pub terms_applied: Vec<String>,
    pub rationale: String,
    pub countermodels_and_excluded_scope: Vec<String>,
    pub witness_locators: Vec<ArtifactLocator>,
    pub approval_status: DocApprovalStatus,
    pub doc_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewer_ref: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum EdgeTermsDocEntry {
    Inline(EdgeTermsDoc),
    Ref(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EdgeTransitionV2 {
    pub schema_version: String,
    pub edge_id: String,
    pub from_id: String,
    pub to_id: String,
    pub kind: EdgeKind,
    pub is_deductive: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub premise_group_ids: Vec<String>,
    #[serde(default)]
    pub terms_applied: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub discharged_terms: Vec<String>,
    #[serde(default)]
    pub edge_terms_docs: Vec<EdgeTermsDocEntry>,
    pub gate_status: EdgeGateStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_receipt_sha256: Option<String>,
    pub note: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardingSpec {
    pub algorithm: String,
    pub prefix_hex_chars: u8,
    pub max_stem_chars: usize,
    pub colon_replacement: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimHygieneScope {
    pub supports: String,
    pub does_not_support: String,
    pub narrowest_defensible_claim: String,
    pub next_test_needed: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestCounts {
    pub nodes: usize,
    pub edges: usize,
    pub terms_docs: usize,
    pub terms_catalog: usize,
    pub lean_modules: usize,
    pub lean_theorems: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestV2 {
    pub schema_version: String,
    pub title: String,
    pub description: String,
    pub migrated_from_v1_sha256: String,
    pub snapshot_seq: u64,
    pub sharding_spec: ShardingSpec,
    pub buckets: BTreeMap<String, serde_json::Value>,
    pub claim_hygiene_scope: ClaimHygieneScope,
    #[serde(default)]
    pub review_checkpoints: Vec<serde_json::Value>,
    pub subject_systems_ref: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vocabulary_extensions_dir: Option<String>,
    pub source_graphs_ref: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub terms_catalog_ref: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_inventory_ref: Option<String>,
    pub counts: ManifestCounts,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProposalV2 {
    pub schema_version: String,
    pub proposal_id: String,
    pub snapshot_revision: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actor_ref: Option<String>,
    pub target_kind: TargetKind,
    pub gate_status: String,
    #[serde(default)]
    pub nodes: Vec<DagNodeV2>,
    #[serde(default)]
    pub edges: Vec<EdgeTransitionV2>,
    #[serde(default)]
    pub terms_docs: Vec<EdgeTermsDoc>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub created_at_utc: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubjectSystemDef {
    pub system: String,
    pub domain: String,
    pub label: String,
    pub url: String,
    pub code_pattern: String,
    pub cross_domain_default_edge: EdgeKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verifier_adapter: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VocabularyEntry {
    pub key: String,
    pub system: String,
    pub code: String,
    pub label: String,
    pub url: String,
    pub title_pattern: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum GateCheckId {
    SchemaValid,
    BidirectionalLinkIntact,
    AcyclicDeductive,
    TermsSupplied,
    EdgeDocsComplete,
    LocatorHashValid,
    LeanAxiomAndReceiptValid,
    RustReceiptValid,
    TaxonomyReviewCurrent,
}

impl GateCheckId {
    pub const ALL: [GateCheckId; 9] = [
        GateCheckId::SchemaValid,
        GateCheckId::BidirectionalLinkIntact,
        GateCheckId::AcyclicDeductive,
        GateCheckId::TermsSupplied,
        GateCheckId::EdgeDocsComplete,
        GateCheckId::LocatorHashValid,
        GateCheckId::LeanAxiomAndReceiptValid,
        GateCheckId::RustReceiptValid,
        GateCheckId::TaxonomyReviewCurrent,
    ];
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateCheck {
    pub id: GateCheckId,
    pub passed: bool,
    pub status: String,
    pub failures: Vec<String>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum GateStatus {
    Pass,
    Blocked,
    Quarantined,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TargetKind {
    Node,
    Edge,
    Subgraph,
    Proposal,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateReceipt {
    pub schema_version: String,
    pub target_id: String,
    pub target_kind: TargetKind,
    pub mode: VerifyMode,
    pub status: GateStatus,
    pub checks: Vec<GateCheck>,
    pub summary: BTreeMap<String, usize>,
    pub receipt_sha256: String,
    pub evaluated_at_utc: String,
}
