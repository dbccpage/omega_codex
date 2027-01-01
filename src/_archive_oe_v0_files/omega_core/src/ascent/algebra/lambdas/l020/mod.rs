pub mod catamorphism;
pub mod composition;
pub mod coproduct;
pub mod dual_category;
pub mod equivalence;
pub mod functor;
pub mod morphism;
pub mod reserved;

// Pushout (inlined from former l020_2 facade).
mod pushout_impl {
    /// Pushout of f: A → B and g: A → C along the common A.
    /// In vector spaces: identifies f(a) with g(a) for all a in A.
    /// Represented as: (B ⊕ C) / {f(a) ~ g(a) : a ∈ A}.
    /// Returns the identification pairs (left_image, right_image) — caller quotients.
    pub fn pushout_vecs(
        a_to_b: impl Fn(&[f64]) -> Vec<f64>,
        a_to_c: impl Fn(&[f64]) -> Vec<f64>,
        a_elements: &[Vec<f64>],
    ) -> Vec<(Vec<f64>, Vec<f64>)> {
        a_elements.iter().map(|a| (a_to_b(a), a_to_c(a))).collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn test_pushout_identity() {
            let elements = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
            let result = pushout_vecs(|a| a.to_vec(), |a| a.to_vec(), &elements);
            assert_eq!(result.len(), 2);
            assert_eq!(result[0].0, result[0].1);
        }
    }
}
pub use pushout_impl::pushout_vecs;
