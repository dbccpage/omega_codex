//! Sovereign fail-closed DAG v2 verification engine (`checks_g03::dag_v2`).

pub mod gate;
mod terms_supply;
pub mod hash;
pub mod locators;
pub mod model;
pub mod store;

pub use gate::{quarantined_load_failure, verify_proposal, verify_store};
pub use hash::{compute_doc_sha256, compute_receipt_sha256, fs_stem, sha256_hex, shard_prefix};
pub use model::{
    ArtifactLocator, Bucket, ClaimAlignment, ClaimHygieneScope, DagNodeV2, DiscrepancyRecord,
    DocApprovalStatus, EdgeGateStatus, EdgeKind, EdgeTermsDoc, EdgeTermsDocEntry, EdgeTransitionV2,
    ExternalScheme, GateCheck, GateCheckId, GateError, GateReceipt, GateStatus, ManifestCounts,
    ManifestV2, NodeGateStatus, PriceEvidence, ProposalV2, ShardingSpec, SubjectRef, SubjectRole,
    SubjectSystemDef, TargetKind, TaxonomyReview, VerifyMode, VerifyOptions, VocabularyEntry,
    DAG_V2_SCHEMA_VERSION, GATE_RECEIPT_SCHEMA_VERSION,
};
pub use store::{expected_doc_rel, expected_edge_rel, expected_node_rel, FsStoreReader, MemoryStoreReader, StoreReader};
