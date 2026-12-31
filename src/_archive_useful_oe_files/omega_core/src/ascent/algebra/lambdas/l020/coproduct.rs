//! # Colimit — The Categorical Coproduct Primitive
//!
//! A colimit is the "pushout" or "gluing" construction — the dual of a limit.
//! Where limits identify (quotient), colimits combine (coproduct, pushout).
//!
//! Categorical meaning:
//! - Coproduct A ⊔ B = "either A or B" (generalized addition)
//! - In Set: disjoint union. In VecSp: direct sum A ⊕ B.
//!
//! This lambda implements ONLY the coproduct primitive.
//! Pushouts live in construct/pushout.rs.
//! Vector space direct_sum lives in l013 (Linear Algebra).
//! Free abelian groups live in l028 (Homological Algebra).

/// Coproduct (sum type / disjoint union) of two types.
/// In Set: A ⊔ B = Either<A, B>.
/// In VecSp: the coproduct is the direct sum A ⊕ B (NOT tensor product A ⊗ B).
#[derive(Debug, Clone, PartialEq)]
pub enum Coproduct<A, B> {
    Left(A),
    Right(B),
}

impl<A, B> Coproduct<A, B> {
    pub fn is_left(&self) -> bool {
        matches!(self, Coproduct::Left(_))
    }
    pub fn is_right(&self) -> bool {
        matches!(self, Coproduct::Right(_))
    }

    /// Universal property: given f: A → C and g: B → C,
    /// there exists a unique [f,g]: A ⊔ B → C.
    pub fn fold<C>(self, f: impl FnOnce(A) -> C, g: impl FnOnce(B) -> C) -> C {
        match self {
            Coproduct::Left(a) => f(a),
            Coproduct::Right(b) => g(b),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coproduct() {
        let x: Coproduct<i32, &str> = Coproduct::Left(42);
        assert!(x.is_left());
    }

    #[test]
    fn test_coproduct_fold() {
        let x: Coproduct<i32, f64> = Coproduct::Left(42);
        let result = x.fold(|n| n as f64 * 2.0, |f| f);
        assert!((result - 84.0).abs() < 1e-10);
    }
}
