//! Repository checks, group 06: exact finite censuses and structural checks
//! that back derivation-DAG nodes, plus the local CI entry point.
//!
//! Each `src/bin/<name>.rs` replaces `scripts/<name>.py`; the logic lives in
//! the module of the same (shortened) name here so the tests can call it.

pub mod pyjson;

#[cfg(feature = "m_profile_preorder")]
pub mod profile_preorder;
#[cfg(feature = "m_acquisition_minimax")]
pub mod acquisition_minimax;
#[cfg(feature = "m_shadow_descent")]
pub mod shadow_descent;
#[cfg(feature = "m_omega_codex_seam")]
pub mod omega_codex_seam;
#[cfg(feature = "m_dossier_homology")]
pub mod dossier_homology;
#[cfg(feature = "m_regge_rational_turn")]
pub mod regge_rational_turn;
#[cfg(feature = "m_pair_excess_counts")]
pub mod pair_excess_counts;
#[cfg(feature = "m_exchange_sign_index")]
pub mod exchange_sign_index;
#[cfg(feature = "m_gate_mutation_controls")]
pub mod gate_mutation_controls;
#[cfg(feature = "m_beginning")]
pub mod beginning;
#[cfg(feature = "m_history_depth_selection")]
pub mod history_depth_selection;
#[cfg(feature = "m_tree_dominant_chord")]
pub mod tree_dominant_chord;
#[cfg(feature = "m_two_relation_counts")]
pub mod two_relation_counts;
#[cfg(feature = "m_signature_census")]
pub mod signature_census;
#[cfg(feature = "m_ci_entry")]
pub mod ci_entry;
