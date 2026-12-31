//! Fermionic chain complex — stub pending re-implementation.

use serde::{Deserialize, Serialize};

/// Fermionic chain complex for sign topology analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicChainComplex {
    pub dimension: usize,
    pub is_orientable: bool,
}

impl FermionicChainComplex {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            is_orientable: true,
        }
    }

    /// Graded Betti numbers at given dimension.
    /// Returns (positive_cycles, frustrated_cycles).
    pub fn graded_betti(&self, _dim: usize) -> (usize, usize) {
        (0, 0)
    }

    /// Euler characteristic — stub returns 0.
    pub fn euler_characteristic(&self) -> i64 {
        0
    }
}
