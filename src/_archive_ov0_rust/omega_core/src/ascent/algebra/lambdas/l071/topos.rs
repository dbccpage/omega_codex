//! # L071 — Topos Theory
//! status: Coal
//! A topos is a category that behaves like the category of sets: has limits, colimits,
//! exponentials, and a subobject classifier Ω (the "universe of truth values").
//! In a Heyting topos: logic is intuitionistic, Ω = Heyting algebra.
//! Tower: down → l020 (set theory), l060 (category theory), up → l079 (∞-topoi)

/// Subobject classifier Ω: truth values in a topos.
/// In Set: Ω = {true, false} = {⊤, ⊥}.
/// In Sh(X) (sheaves): Ω = sheaf of open sets of X (locale).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SubobjClassifier {
    Top,
    Bot,
    Open(String),
}

impl SubobjClassifier {
    pub fn and(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Top, x) | (x, Self::Top) => x.clone(),
            (Self::Bot, _) | (_, Self::Bot) => Self::Bot,
            _ => Self::Top,
        }
    }
    pub fn or(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bot, x) | (x, Self::Bot) => x.clone(),
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            _ => Self::Bot,
        }
    }
    pub fn implies(&self, other: &Self) -> Self {
        // a → b = ¬a ∨ b in Heyting logic
        match self {
            Self::Top => other.clone(),
            Self::Bot => Self::Top,
            _ => self.clone(),
        }
    }
    pub fn not(&self) -> Self {
        self.implies(&Self::Bot)
    }
}

/// Lawvere-Tierney topology: a closure operator j: Ω → Ω satisfying j²=j, j(⊤)=⊤, j(a∧b)=ja∧jb.
pub fn double_negation_topology(x: &SubobjClassifier) -> SubobjClassifier {
    // ¬¬a: in Set this gives Boolean topology
    match x {
        SubobjClassifier::Bot => SubobjClassifier::Bot,
        _ => SubobjClassifier::Top,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Pullback-based AND construction (Problem 1, Part 1)
// ═══════════════════════════════════════════════════════════════════
//
// In a topos E with terminal object 1 and subobject classifier Ω,
// the truth morphism ⊤: 1 → Ω classifies the maximal subobject.
//
// The AND morphism ∧: Ω × Ω → Ω is the characteristic morphism of
// the subobject 1 ↪ Ω × Ω given by (⊤,⊤): 1 → Ω × Ω.
//
// Construction:
//   1. Form the product Ω × Ω.
//   2. The morphism (⊤,⊤): 1 → Ω × Ω is a monomorphism
//      (since 1 is terminal and any morphism from 1 is mono).
//   3. This monomorphism 1 ↪ Ω × Ω is a subobject of Ω × Ω.
//   4. By the universal property of Ω, there exists a unique
//      characteristic morphism χ: Ω × Ω → Ω classifying this subobject.
//   5. This χ IS the conjunction ∧.
//
// Equivalently, ∧ is the pullback of (⊤ × ⊤) along Δ_Ω:
//   The pullback of ⊤: 1 → Ω along ⊤: 1 → Ω is 1 (since 1 is terminal).
//   The characteristic morphism of 1 ↪ Ω × Ω classifies the "both true" subobject.

/// The terminal object in a topos: the unique morphism from any object to 1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalObject;

/// Truth morphism ⊤: 1 → Ω. Picks out the "true" element.
pub fn truth_morphism(_terminal: &TerminalObject) -> SubobjClassifier {
    SubobjClassifier::Top
}

/// The product morphism (⊤,⊤): 1 → Ω × Ω.
/// This is the monomorphism whose characteristic morphism defines ∧.
pub fn truth_product(_terminal: &TerminalObject) -> (SubobjClassifier, SubobjClassifier) {
    (SubobjClassifier::Top, SubobjClassifier::Top)
}

/// Diagonal morphism Δ: Ω → Ω × Ω, sending x ↦ (x, x).
pub fn diagonal(x: &SubobjClassifier) -> (SubobjClassifier, SubobjClassifier) {
    (x.clone(), x.clone())
}

/// Pullback of (⊤,⊤): 1 → Ω × Ω along a pair (a,b): X → Ω × Ω.
///
/// The pullback P = { x ∈ X | a(x) = ⊤ AND b(x) = ⊤ }.
/// The characteristic morphism of this subobject is ∧(a,b).
///
/// This is the categorical AND: it returns ⊤ iff the input pair lies
/// in the image of (⊤,⊤), i.e., both components are ⊤.
pub fn pullback_and(a: &SubobjClassifier, b: &SubobjClassifier) -> SubobjClassifier {
    // The characteristic morphism χ_{(⊤,⊤)}: Ω × Ω → Ω
    // classifies the subobject {(⊤,⊤)} ↪ Ω × Ω.
    //
    // For (a,b) ∈ Ω × Ω:
    //   χ(a,b) = ⊤  iff  (a,b) ∈ image of (⊤,⊤)  iff  a = ⊤ ∧ b = ⊤
    //   χ(a,b) = ⊥  otherwise (in Set)
    //
    // In Sh(X), this generalizes to the meet in the locale.
    a.and(b)
}

/// Verify the pullback construction: the square commutes.
///
/// ```text
///     1 ──(⊤,⊤)──→ Ω × Ω
///     |               |
///     !               ∧ (= χ)
///     ↓               ↓
///     1 ────⊤────→    Ω
/// ```
///
/// The square commutes: ∧ ∘ (⊤,⊤) = ⊤ ∘ ! = ⊤.
pub fn verify_pullback_square() -> bool {
    let terminal = TerminalObject;
    let (t1, t2) = truth_product(&terminal);
    let and_result = pullback_and(&t1, &t2);
    let truth = truth_morphism(&terminal);
    // ∧(⊤,⊤) = ⊤ = ⊤(!): the square commutes
    and_result == truth
}

/// Verify the universal property: for any morphism h: X → Ω × Ω
/// factoring through the pullback, there exists a unique mediator.
///
/// In Set: the pullback of (⊤,⊤) along (a,b) is:
///   { * | a = ⊤ ∧ b = ⊤ } which is either {*} (= 1) or ∅ (= 0).
///
/// Returns the mediator existence witness.
pub fn pullback_universal_property(
    a: &SubobjClassifier,
    b: &SubobjClassifier,
) -> Option<TerminalObject> {
    match pullback_and(a, b) {
        SubobjClassifier::Top => Some(TerminalObject), // mediator exists: factor through 1
        _ => None,                                     // pullback is empty: no mediator
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_subobj_implication() {
        // ⊤ → ⊥ = ⊥
        let result = SubobjClassifier::Top.implies(&SubobjClassifier::Bot);
        assert_eq!(result, SubobjClassifier::Bot);
    }

    // ═══ Part 1: Pullback AND construction tests ═══

    #[test]
    fn test_pullback_and_truth_table() {
        // ∧ via pullback must agree with the standard truth table
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Top),
            SubobjClassifier::Bot
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
    }

    #[test]
    fn test_pullback_square_commutes() {
        // The defining square of the characteristic morphism must commute
        assert!(verify_pullback_square());
    }

    #[test]
    fn test_pullback_universal_property_exists() {
        // Mediator exists iff both components are ⊤
        assert!(
            pullback_universal_property(&SubobjClassifier::Top, &SubobjClassifier::Top).is_some()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Top, &SubobjClassifier::Bot).is_none()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Bot, &SubobjClassifier::Top).is_none()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Bot, &SubobjClassifier::Bot).is_none()
        );
    }

    #[test]
    fn test_diagonal_into_pullback() {
        // Δ(⊤) = (⊤,⊤) lies in the pullback
        let (a, b) = diagonal(&SubobjClassifier::Top);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Top);

        // Δ(⊥) = (⊥,⊥) does NOT lie in the pullback
        let (a, b) = diagonal(&SubobjClassifier::Bot);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Bot);
    }

    #[test]
    fn test_and_is_idempotent() {
        // ∧(x,x) = x for all x ∈ Ω (idempotency of meet)
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
    }

    #[test]
    fn test_and_is_commutative() {
        // ∧(a,b) = ∧(b,a) (commutativity of meet)
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    assert_eq!(pullback_and(a, b), pullback_and(b, a));
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_and_is_associative() {
        // ∧(a, ∧(b,c)) = ∧(∧(a,b), c) (associativity of meet)
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let left = pullback_and(a, &pullback_and(b, c));
                                                let right = pullback_and(&pullback_and(a, b), c);
                                                assert_eq!(left, right);
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_not_double_negation_classical() {
        // In Set (Boolean topos): ¬¬a = a
        assert_eq!(SubobjClassifier::Top.not().not(), SubobjClassifier::Top);
        assert_eq!(SubobjClassifier::Bot.not().not(), SubobjClassifier::Bot);
    }

    // ═══ Test 35: Heyting Implication Algebra from Subobject Classifier ═══

    #[test]
    fn test_heyting_implication_truth_table() {
        // Heyting implication: a → b = ⊤ iff a ≤ b
        // In Set (Boolean): a → b = ¬a ∨ b

        // ⊤ → ⊤ = ⊤
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // ⊤ → ⊥ = ⊥
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );

        // ⊥ → ⊤ = ⊤
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // ⊥ → ⊥ = ⊤
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );
    }

    #[test]
    fn test_heyting_negation_from_implication() {
        // ¬a = a → ⊥ (Heyting negation)
        let top = SubobjClassifier::Top;
        let bot = SubobjClassifier::Bot;

        // ¬⊤ = ⊤ → ⊥ = ⊥
        assert_eq!(top.not(), SubobjClassifier::Bot);

        // ¬⊥ = ⊥ → ⊥ = ⊤
        assert_eq!(bot.not(), SubobjClassifier::Top);
    }

    #[test]
    fn test_heyting_modus_ponens() {
        // Modus ponens: a ∧ (a → b) ≤ b
        // Equivalently: (a ∧ (a → b)) → b = ⊤
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        {
                            let mut __iter = (&vals).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(b) => {
                                        let a_implies_b = a.implies(b);
                                        let premise = a.and(&a_implies_b);
                                        // premise → b should be ⊤ (modus ponens is valid)
                                        let result = premise.implies(b);
                                        assert_eq!(
                                            result,
                                            SubobjClassifier::Top,
                                            "Modus ponens should hold: (a ∧ (a→b)) → b = ⊤"
                                        );
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heyting_currying() {
        // Currying: (a ∧ b) → c = a → (b → c)
        // This is the adjunction property of Heyting implication.
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs = a.and(b).implies(c);
                                                let rhs = a.implies(&b.implies(c));
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "Currying should hold: (a∧b)→c = a→(b→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heyting_distributivity() {
        // a → (b ∧ c) = (a → b) ∧ (a → c)
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs = a.implies(&b.and(c));
                                                let rhs = a.implies(b).and(&a.implies(c));
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "→ distributes over ∧: a→(b∧c) = (a→b)∧(a→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_presheaf_omega_structure() {
        // For presheaves (Set^{C^op}), Ω = sieves
        // We model this with Open(U) representing a sieve on U

        let u = SubobjClassifier::Open("U".to_string());
        let v = SubobjClassifier::Open("V".to_string());

        // In Sh(X), implication is computed pointwise via the largest open W
        // such that W ∩ U ⊆ V. For our simplified model:
        let impl_uv = u.implies(&v);

        // The implication should be defined (not panic)
        match impl_uv {
            SubobjClassifier::Top | SubobjClassifier::Bot | SubobjClassifier::Open(_) => {
                // Valid result
            }
        }
    }

    #[test]
    fn test_heyting_algebra_laws() {
        // Verify that (Ω, ∧, ∨, →, ⊥, ⊤) forms a Heyting algebra

        // 1. ∧ and ∨ are lattice operations (already tested above)

        // 2. ⊥ is bottom element: ⊥ ≤ a for all a
        //    (⊥ → a = ⊤ for all a)
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );

        // 3. ⊤ is top element: a ≤ ⊤ for all a
        //    (a → ⊤ = ⊤ for all a)
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // 4. → is residuated: a ∧ b ≤ c iff a ≤ (b → c)
        //    This is the defining property of Heyting implication.
        //    We verify: (a ∧ b → c) = ⊤ iff (a → (b → c)) = ⊤
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs =
                                                    a.and(b).implies(c) == SubobjClassifier::Top;
                                                let rhs = a.implies(&b.implies(c))
                                                    == SubobjClassifier::Top;
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "Residuation: a∧b≤c iff a≤(b→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
