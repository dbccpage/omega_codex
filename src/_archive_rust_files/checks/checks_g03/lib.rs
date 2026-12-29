//! Repository checks, group 03: the derivation DAG validator and builder, the exact check
//! of contextual fraction against minimal negative mass, the discretization defect
//! carriers, and the OWE-12 cost replay model. Each binary in `src/bin` replaces the
//! Python script of the same name.

pub mod claim_alignment;
pub mod evidence_class;
pub mod pyjson;
pub mod source;
pub mod textscan;
pub mod validate;
pub mod build_dag;
pub mod cf_negative_mass;
pub mod bqnf_slice;
pub mod bqnf_exactness;
pub mod snf_retirement;
pub mod ftc_defect;
pub mod owe12;
pub mod migrate_rust_checks;
pub mod next_owed;
pub mod terms_ledger;
pub mod claim_terms;
pub mod dag_v2;

/// Lower-case hex SHA-256 of raw bytes. Integration tests use this so they do not
/// take a direct dependency on the hash crate.
pub fn sha256_hex(bytes: &[u8]) -> String {
    codex_check_common::sha256_hex(bytes)
}
