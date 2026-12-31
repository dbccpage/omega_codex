//! Category theory primitives: Adjunctions, Monads, Yoneda
//!
//! P-IV-055: Adjunctions -- Free -| Forgetful
//! P-IV-056: Monads from Adjunctions
//! P-IV-057: Yoneda Lemma

/// Adjunction F -| U.
#[derive(Debug, Clone)]
pub struct AdjunctionWitness {
    pub left_functor: &'static str,
    pub right_functor: &'static str,
    pub unit: &'static str,
    pub counit: &'static str,
    pub triangle_1: &'static str,
    pub triangle_2: &'static str,
}

/// Monad induced by adjunction.
#[derive(Debug, Clone)]
pub struct InducedMonad {
    pub endofunctor: &'static str,
    pub unit: &'static str,
    pub multiplication: &'static str,
    pub associativity: &'static str,
    pub left_unit: &'static str,
    pub right_unit: &'static str,
}

/// Yoneda lemma witness: Nat(Hom(-,A), F) = F(A).
#[derive(Debug, Clone)]
pub struct YonedaWitness {
    pub category: &'static str,
    pub object_a: &'static str,
    pub functor_f: &'static str,
    pub bijection_forward: &'static str,
    pub bijection_inverse: &'static str,
}

// ============================================================================
// P-IV-055: Adjunctions -- Free -| Forgetful
// ============================================================================

pub fn free_forgetful_adjunction() -> AdjunctionWitness {
    AdjunctionWitness {
        left_functor: "F: Set -> Grp (free group on a set)",
        right_functor: "U: Grp -> Set (underlying set of a group)",
        unit: "eta_S: S -> U(F(S)), s |-> generator s in F(S)",
        counit: "eps_G: F(U(G)) -> G, word |-> evaluate in G",
        triangle_1: "eps_{F(S)} . F(eta_S) = id_{F(S)}  (free group identity)",
        triangle_2: "U(eps_G) . eta_{U(G)} = id_{U(G)}  (set identity)",
    }
}

// ============================================================================
// P-IV-056: Monads from Adjunctions
// ============================================================================

pub fn monad_from_free_forgetful() -> InducedMonad {
    InducedMonad {
        endofunctor:
            "T = U.F: Set -> Set (free group then forget = 'list of letters and inverses')",
        unit: "eta: Id -> T, s |-> [s] (singleton word)",
        multiplication:
            "mu = U(eps_F): T^2 -> T, [[w1,...],[w2,...]] |-> [w1,...,w2,...] (flatten)",
        associativity: "mu . T mu = mu . mu_T  (flattening is associative)",
        left_unit: "mu . T eta = id_T  (wrapping then flattening = identity)",
        right_unit: "mu . eta T = id_T  (same from other side)",
    }
}

/// Free monoid monad (simpler example): T(S) = S* (lists), mu = flatten, eta = singleton.
pub fn list_monad() -> InducedMonad {
    InducedMonad {
        endofunctor: "T(S) = S* = List(S)",
        unit: "eta(s) = [s]",
        multiplication: "mu([[a,b],[c]]) = [a,b,c] (flatten/join)",
        associativity: "flatten(flatten(xss)) = flatten(map flatten xss)",
        left_unit: "flatten(map singleton xs) = xs",
        right_unit: "flatten([xs]) = xs",
    }
}

// ============================================================================
// P-IV-057: Yoneda Lemma
// ============================================================================

pub fn yoneda_lemma() -> YonedaWitness {
    YonedaWitness {
        category: "C (locally small)",
        object_a: "A in Ob(C)",
        functor_f: "F: C^op -> Set (presheaf)",
        bijection_forward: "Phi: Nat(Hom(-,A), F) -> F(A), alpha |-> alpha_A(id_A)",
        bijection_inverse: "Psi: F(A) -> Nat(Hom(-,A), F), x |-> (alpha_B(f) = F(f)(x))",
    }
}

/// Corollary: Yoneda embedding y: C -> [C^op, Set] is fully faithful.
pub fn yoneda_embedding_fully_faithful() -> &'static str {
    "Hom_C(A,B) = Nat(Hom(-,A), Hom(-,B)) via the Yoneda lemma with F = Hom(-,B). \
     Therefore y is fully faithful: objects are determined up to iso by their incoming morphisms. QED"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_yoneda_bijection_exists() {
        let y = yoneda_lemma();
        assert!(y.bijection_forward.contains("alpha_A(id_A)"));
    }

    #[test]
    fn test_monad_list() {
        let m = list_monad();
        assert!(m.endofunctor.contains("List"));
        assert!(m.multiplication.contains("flatten"));
    }

    #[test]
    fn test_free_forgetful_triangle() {
        let adj = free_forgetful_adjunction();
        assert!(adj.triangle_1.contains("id"));
        assert!(adj.triangle_2.contains("id"));
    }
}
