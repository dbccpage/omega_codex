pub mod pipeline;
pub mod reasoning;
pub mod runtime;

/// Engine: Motif Mining (PyO3 bridge) — physically in `oe_infrastructure`.
/// The core MotifMiner struct now lives in `reasoning::motif_miner` (Phase 2 repair).
/// This re-export preserves the PyO3-facing interface at its infrastructure boundary.
pub use crate::omega_engine::oe_infrastructure::motif_mining;

pub mod chemistry;

pub mod biology;
pub mod categorical_query_engine;
pub mod pontius_pilate;

/// Neuroscience Triage Engine (L311-L400): Routes psychiatric/neurological
/// lambda requests to their equivalence classes. Gated behind `neuroscience` feature.
#[cfg(feature = "neuroscience")]
pub mod neuroscience_triage;
