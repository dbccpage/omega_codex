//! Genesis bridges: exact finite checks ported from
//! `code/python/src/wdp/genesis_bridges` (omega_codex 7871113).
//!
//! Each submodule mirrors one Python module and states in its own docs what it
//! computes, where it differs from the Python, and what was dropped. Most of
//! these are small finite checks (equality, membership, sums, monotonicity);
//! the module names come from the Lean declarations they were filed against,
//! and passing a check here is not evidence for those declarations.
//!
//! Not ported:
//! - `history_coherence.helper_swap_preserves_run`: accepted every list or tuple
//!   and checked nothing about swaps or runs.
//! - `causal_poset_swaps.check_star_shaped_simple_connectivity`: returned two
//!   caller-supplied booleans; see [`causal_poset_swaps`].
//!
//! The Python alias modules `genesis_construction`, `marked_gauge` and
//! `root_gauge` only re-exported a function; they are the re-export modules
//! below.

pub mod core {
    pub use crate::wdp::core_types::{Outcome, RefusalCode, Refused as Refusal};
    pub(crate) use crate::wdp::core_types::refuse;
}

pub mod adapter_completeness;
pub mod admission_count;
pub mod causal_poset_swaps;
pub mod character_quotient;
pub mod context_floor;
pub mod difference_boundaries;
pub mod foundational_bridges;
pub mod gauge_and_transport;
pub mod guarded_chain;
pub mod legacy_adapters;
pub mod local_observation;
pub mod observer_future_compression;
pub mod original_observer;
pub mod policy_adapter;
pub mod presentation_completion;
pub mod presentation_duality;
pub mod primitive_floor;
pub mod proposal_admission;
pub mod refinement_factorization;
pub mod scale_factor_operators;
pub mod schedule_topology;
pub mod self_reference;
pub mod source25_transport;
pub mod vacuum_inscription;

/// Alias of `genesis_construction.py`.
pub mod genesis_construction {
    pub use super::vacuum_inscription::deterministic_replay;
}

/// Alias of `marked_gauge.py`.
pub mod marked_gauge {
    pub use super::gauge_and_transport::verify_marked_transport;
}

/// Alias of `root_gauge.py`.
pub mod root_gauge {
    pub use super::gauge_and_transport::root_gauge_normalize;
}

pub use self::causal_poset_swaps::{verify_swap_diamond, CausalSwapSystem, SwapDiamondReceipt};
pub use self::core::{Outcome, Refusal, RefusalCode};
pub use self::difference_boundaries::{
    classify_all_1024_packets, evaluate_retention_conditions, PacketCensusReport, RetentionPacket,
};
pub use self::gauge_and_transport::{root_gauge_normalize, verify_marked_transport};
pub use self::observer_future_compression::{
    compute_sharp_completion_dimensions, evaluate_future_horizon_compression,
    verify_horizon_collision_at_2h_plus_1, CollisionWitness, CompressionReport,
};
pub use self::scale_factor_operators::{
    scale_factor_difference, verify_arity_cost_uniqueness, ArityUniquenessReport,
};
pub use self::vacuum_inscription::{
    deterministic_replay, Proposal, ProposalAdmissionGuard, ReplayEvent, ReplayState,
    VacuumState,
};
