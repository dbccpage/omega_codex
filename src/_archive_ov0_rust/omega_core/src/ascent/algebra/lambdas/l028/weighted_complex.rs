pub struct WeightedFermionicComplex;

impl WeightedFermionicComplex {
    pub fn compute() -> Self {
        Self
    }
    pub fn z_free(&self) -> f64 {
        0.0
    }
    pub fn eta_invariant(&self) -> i32 {
        0
    }
    pub fn n_zero_modes(&self) -> usize {
        0
    }
}

impl WeightedFermionicComplex {
    // some usages might expect a from_hamiltonian or something, but `compute` was called
    // wait, `descent_bridge.rs` called `compute`
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_returns_instance() {
        let _wfc = WeightedFermionicComplex::compute();
    }

    #[test]
    fn test_z_free_default_is_zero() {
        // Stub: zero partition function for trivial complex
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.z_free(), 0.0);
    }

    #[test]
    fn test_eta_invariant_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.eta_invariant(), 0);
    }

    #[test]
    fn test_n_zero_modes_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.n_zero_modes(), 0);
    }
}
