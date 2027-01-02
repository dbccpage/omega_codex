//! # L061 — Operads & Multicategories
//! status: Coal
//! An operad is a collection of operations P(n) with n inputs labeled and 1 output.
//! Composition: stick output of one operation into input of another.
//! Models: A∞-algebras, L∞-algebras, BRST complex composition.
//! Tower: down → l060 (category, composition), up → l097/bv_algebra (BV = operad)

/// An operad element: an n-ary operation.
#[derive(Debug, Clone)]
pub struct OperadElem {
    pub arity: usize,
    pub label: String,
}

/// Operadic composition: γ(f; g₁,...,gₙ) = plug gᵢ into the i-th input of f.
/// Arity result: arity(f) inputs each replaced by arity(gᵢ) inputs.
pub fn operad_compose_arity(f_arity: usize, g_arities: &[usize]) -> Option<usize> {
    if g_arities.len() != f_arity {
        return None;
    }
    Some(g_arities.iter().sum())
}

/// Associative operad Ass: P(n) = n! (all permutations = all ways to compose n inputs).
pub fn assoc_operad_dim(n: usize) -> u64 {
    (1..=n as u64).product()
}

/// Commutative operad Com: P(n) = 1 (only one way, order doesn't matter).
pub fn comm_operad_dim(_n: usize) -> u64 {
    1
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_compose_arity() {
        assert_eq!(operad_compose_arity(2, &[3, 2]), Some(5));
    }
}
