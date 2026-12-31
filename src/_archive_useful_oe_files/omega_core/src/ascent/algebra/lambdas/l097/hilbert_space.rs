//! Hilbert space — re-exports from canonical Tower address.
//!
//! **Canonical address:** `l013::hilbert`
//!
//! This file is a thin redirect. All implementations have been
//! migrated to the canonical Tower level:
//!
//! ```text
//! l097/hilbert_space.rs  →  l013/hilbert.rs
//!
//! Migrated (novel):
//!   HilbertSpace<N>         — compile-time-dimensioned state space
//!   gram_schmidt            — orthonormalization
//!   verify_completeness     — Σ|n⟩⟨n| = I check
//!   schmidt_decomposition   — SVD-based bipartite decomposition
//!   schmidt_rank            — entanglement rank
//!   is_projector            — P² = P check
//!   BlochSphere             — state_to_bloch + verify_round_trip
//!
//! Dropped (superseded by sbe/density_matrix.rs):
//!   DensityMatrixDyn        — use DensityMatrix instead
//! ```

pub use crate::ascent::lambdas::l013::hilbert::{
    is_projector, schmidt_decomposition, schmidt_rank, BlochSphere, HilbertSpace,
};
