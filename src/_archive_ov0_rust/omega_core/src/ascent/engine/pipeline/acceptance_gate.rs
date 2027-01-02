//! Curator acceptance gate — stub types pending re-implementation.
//!
//! These types are referenced by py_bridge, forge, quip, omniversal_bridge,
//! and pontius_pilate but were lost during the tower refactor.

use crate::omega_engine::{FitnessVector, MorphismOutcome};
use serde::{Deserialize, Serialize};

/// Verdict from the acceptance gate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CuratorVerdict {
    Accept {
        promote_to_registry: bool,
    },
    Reject {
        kill_morphism: bool,
    },
    Crystallized,
    Composted,
    Deferred {
        would_be: Box<CuratorVerdict>,
    },
    Superposition {
        accept_evidence: f64,
        reject_evidence: f64,
        sign_severity: f64,
        obstruction: Option<CoendObstruction>,
        rationale: String,
    },
    TopologicallyIrreducible {
        obstruction_result: CoendObstruction,
        suggested_approaches: Vec<String>,
        rationale: String,
    },
}

/// The Curator — acceptance gate for pipeline outputs.
#[derive(Debug, Clone)]
pub struct Curator {
    pub verdict: CuratorVerdict,
    pub sbe_threshold: f64,
    pub death_threshold: f64,
}

impl Default for Curator {
    fn default() -> Self {
        Self {
            verdict: CuratorVerdict::Deferred {
                would_be: Box::new(CuratorVerdict::Composted),
            },
            sbe_threshold: 1.8,
            death_threshold: 0.1,
        }
    }
}

impl Curator {
    pub fn new() -> Self {
        Self::default()
    }

    /// Judge an output based on outcome, fitness, and rejection history.
    pub fn judge(
        &self,
        _outcome: &MorphismOutcome,
        _fitness: &FitnessVector,
        _consecutive_rejections: u32,
    ) -> CuratorVerdict {
        CuratorVerdict::Deferred {
            would_be: Box::new(CuratorVerdict::Composted),
        }
    }
}

/// Coend obstruction analysis result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoendObstruction {
    pub h1_dimension: usize,
    pub is_stoquastic: bool,
    pub n_sign_cycles: usize,
    pub stabilizer_entropy: f64,
}

/// Sign problem classification.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum SignProblemClass {
    Stoquastic,
    GaugeRemovable {
        h1_dimension: usize,
        stabilizer_entropy: f64,
    },
    TopologicallyIrreducible {
        h1_dimension: usize,
        n_sign_cycles: usize,
        stabilizer_entropy: f64,
    },
    TmfResolved {
        witten_genus: f64,
    },
}

/// Analyze coend obstruction from adjacency graph.
pub fn analyze_coend_obstruction(
    n_sites: usize,
    _adjacency: Vec<(usize, usize)>,
    edge_signs: Vec<u8>,
    _config: Option<()>,
) -> CoendObstruction {
    let n_negative = edge_signs.iter().filter(|&&s| s != 0).count();
    CoendObstruction {
        h1_dimension: if n_negative > 0 { 1 } else { 0 },
        is_stoquastic: n_negative == 0,
        n_sign_cycles: n_negative,
        stabilizer_entropy: if n_sites > 0 {
            n_negative as f64 / n_sites as f64
        } else {
            0.0
        },
    }
}
