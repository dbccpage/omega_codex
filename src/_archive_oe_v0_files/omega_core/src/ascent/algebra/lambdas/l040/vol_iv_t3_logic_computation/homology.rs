//! Homology and cohomology: Surface homology, de Rham, Long Exact Sequences
//!
//! P-IV-065: Homology of Surfaces
//! P-IV-066: De Rham Cohomology
//! P-IV-067: Long Exact Sequence in Homology

/// Homology computation result.
#[derive(Debug, Clone)]
pub struct HomologyResult {
    pub space: &'static str,
    pub h0: &'static str,
    pub h1: &'static str,
    pub h2: &'static str,
    pub euler_characteristic: i64,
    pub torsion: Option<&'static str>,
}

// ============================================================================
// P-IV-065: Homology of Surfaces
// ============================================================================

pub fn surface_homology() -> Vec<HomologyResult> {
    vec![
        HomologyResult {
            space: "S^2 (2-sphere)",
            h0: "Z",
            h1: "0",
            h2: "Z",
            euler_characteristic: 2,
            torsion: None,
        },
        HomologyResult {
            space: "T^2 (torus)",
            h0: "Z",
            h1: "Z^2",
            h2: "Z",
            euler_characteristic: 0,
            torsion: None,
        },
        HomologyResult {
            space: "K (Klein bottle)",
            h0: "Z",
            h1: "Z + Z/2Z",
            h2: "0",
            euler_characteristic: 0,
            torsion: Some("Z/2Z in H_1 -- non-orientability creates 2-torsion"),
        },
    ]
}

// ============================================================================
// P-IV-066: De Rham Cohomology
// ============================================================================

pub fn de_rham_circle() -> (&'static str, &'static str) {
    (
        "H^0_dR(S^1) = R  (constant functions -- S^1 is connected)",
        "H^1_dR(S^1) = R  (f(theta)d theta is closed; exact iff integral_0^{2pi} f(theta)d theta = 0; \
         generator is d theta with integral d theta = 2pi != 0)"
    )
}

// ============================================================================
// P-IV-067: Long Exact Sequence in Homology
// ============================================================================

pub fn long_exact_sequence_statement() -> &'static str {
    "Given 0 -> A_* -> B_* -> C_* -> 0 (short exact sequence of chain complexes), \
     there is a long exact sequence: \
     ... -> H_n(A) -> H_n(B) -> H_n(C) ->[d*] H_{n-1}(A) -> H_{n-1}(B) -> ...\n\
     The connecting homomorphism d*: H_n(C) -> H_{n-1}(A) is defined by diagram chase:\n\
     Given [c] in H_n(C), lift to b in B_n, take d b in B_{n-1}, pull back to a in A_{n-1}.\n\
     d*[c] = [a]. Well-defined by exactness."
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_surface_homology_euler() {
        let h = surface_homology();
        assert_eq!(h[0].euler_characteristic, 2, "chi(S^2) = 2");
        assert_eq!(h[1].euler_characteristic, 0, "chi(T^2) = 0");
    }

    #[test]
    fn test_klein_bottle_torsion() {
        let h = surface_homology();
        assert!(h[2].torsion.is_some(), "Klein bottle has torsion in H_1");
    }
}
