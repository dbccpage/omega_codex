//! # L043 — Module Theory
//! status: Coal
//! R-modules: abelian groups with a ring action. Generalize vector spaces (R=field).
//! Tower: down → l042 (rings), up → l029 (homological: Ext/Tor), l044 (tensor products)

/// A finitely-generated free module over ℤ: ℤ^n with scalar multiplication.
#[derive(Debug, Clone, PartialEq)]
pub struct FreeModule {
    pub coords: Vec<i64>,
}

impl FreeModule {
    pub fn zero(n: usize) -> Self {
        Self { coords: vec![0; n] }
    }
    pub fn add(&self, other: &Self) -> Self {
        Self {
            coords: self
                .coords
                .iter()
                .zip(&other.coords)
                .map(|(a, b)| a + b)
                .collect(),
        }
    }
    pub fn scalar_mul(&self, r: i64) -> Self {
        Self {
            coords: self.coords.iter().map(|x| r * x).collect(),
        }
    }
    pub fn rank(&self) -> usize {
        self.coords.len()
    }
    /// Torsion element: m such that r·m = 0 for some nonzero r.
    pub fn is_torsion_free(&self) -> bool {
        true
    } // ℤⁿ is free, always torsion-free
}

/// Module homomorphism: an ℤ-linear map ℤⁿ → ℤᵐ given by matrix.
pub struct ModuleHom {
    pub matrix: Vec<Vec<i64>>,
    pub m: usize,
    pub n: usize,
}

impl ModuleHom {
    pub fn apply(&self, x: &FreeModule) -> FreeModule {
        FreeModule {
            coords: (0..self.m)
                .map(|i| {
                    self.matrix[i]
                        .iter()
                        .zip(&x.coords)
                        .map(|(a, b)| a * b)
                        .sum()
                })
                .collect(),
        }
    }
    pub fn kernel_rank(&self) -> usize {
        self.n.saturating_sub(self.m)
    } // approx for free modules
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_free_module_add() {
        let a = FreeModule {
            coords: vec![1, 2, 3],
        };
        let b = FreeModule {
            coords: vec![4, 5, 6],
        };
        assert_eq!(a.add(&b).coords, vec![5, 7, 9]);
    }
}
