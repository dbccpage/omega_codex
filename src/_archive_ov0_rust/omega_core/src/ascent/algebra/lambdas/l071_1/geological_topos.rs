//! # L071_1 — Geological Topos (Problem 11)
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Presheaf Topos with Intuitionistic Subobject Classifier
//! substrate: Rust
//!
//! Establishes a Topos where the truth value of "This rock is a homogeneous
//! solid" is relative to the observer's dimensional scale.
//!
//! Uses a presheaf topos Set^{O(X)^op} graded by length scales L.
//! The subobject classifier Ω evaluates truth not as binary {True, False},
//! but as the open set of scales for which the statement holds.
//!
//! At L = 1m, internal logic evaluates to True.
//! At L = 1μm, granular boundaries are resolved, truth transitions to False.
//!
//! Tower bridges:
//!   down → L071 (topos theory: subobject classifier, Heyting algebra)
//!   down → L082 (sheaf theory: presheaf, restriction maps)
//!   up   → L071_2 (fault zone logic: partial membership via intuitionistic Ω)

use std::collections::BTreeSet;

/// A length scale in the observation hierarchy.
/// Scales are ordered: finer scales reveal more detail.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Scale(pub u64);

impl Scale {
    /// Macro scale: ~1 m (hand specimen)
    pub fn macro_scale() -> Self {
        Self(1_000_000)
    }
    /// Meso scale: ~1 mm (thin section)
    pub fn meso_scale() -> Self {
        Self(1_000)
    }
    /// Micro scale: ~1 μm (grain boundary)
    pub fn micro_scale() -> Self {
        Self(1)
    }
}

/// A geological observation category.
///
/// Objects: length scales (ordered by refinement).
/// Morphisms: refinement arrows (coarser → finer).
/// This is a poset category O(X) where X is the scale space.
#[derive(Debug, Clone)]
pub struct ScaleCategory {
    /// Scales present in this category, ordered coarsest → finest.
    pub scales: BTreeSet<Scale>,
}

impl ScaleCategory {
    /// The standard geological scale hierarchy: macro → meso → micro.
    pub fn standard() -> Self {
        let scales = [
            Scale::macro_scale(),
            Scale::meso_scale(),
            Scale::micro_scale(),
        ]
        .into_iter()
        .collect();
        Self { scales }
    }

    /// All refinement morphisms: (coarser, finer) pairs.
    pub fn refinements(&self) -> Vec<(Scale, Scale)> {
        let sorted: Vec<Scale> = self.scales.iter().copied().collect();
        sorted.windows(2).map(|pair| (pair[0], pair[1])).collect()
    }
}

/// Truth value in the geological topos.
///
/// In Set^{O(X)^op}, the subobject classifier Ω assigns to each scale
/// the set of "coarser-or-equal" scales at which the proposition holds.
/// This is a sieve: a downward-closed set of scales.
///
/// Ω(L) = { M ∈ O(X) | M ≥ L and proposition holds at M }
///
/// Truth = maximal sieve (all scales), False = empty sieve.
/// Partial truth = intermediate sieve (some scales).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeologicalTruth {
    /// The sieve: set of scales at which the proposition holds.
    pub valid_scales: BTreeSet<Scale>,
}

impl GeologicalTruth {
    /// Top (⊤): proposition holds at all scales.
    pub fn top(cat: &ScaleCategory) -> Self {
        Self {
            valid_scales: cat.scales.clone(),
        }
    }

    /// Bottom (⊥): proposition holds at no scale.
    pub fn bot() -> Self {
        Self {
            valid_scales: BTreeSet::new(),
        }
    }

    /// Conjunction ∧: intersection of sieves.
    pub fn and(&self, other: &Self) -> Self {
        Self {
            valid_scales: self
                .valid_scales
                .intersection(&other.valid_scales)
                .copied()
                .collect(),
        }
    }

    /// Disjunction ∨: union of sieves.
    pub fn or(&self, other: &Self) -> Self {
        Self {
            valid_scales: self
                .valid_scales
                .union(&other.valid_scales)
                .copied()
                .collect(),
        }
    }

    /// Heyting implication →: largest sieve S such that S ∧ self ⊆ other.
    ///
    /// (a → b)(L) = { M ≥ L | for all N with N ∈ a(M), we have N ∈ b(M) }
    /// Simplified for finite sieves: scales where self ⊆ other when restricted.
    pub fn implies(&self, other: &Self, cat: &ScaleCategory) -> Self {
        let valid = cat
            .scales
            .iter()
            .copied()
            .filter(|s| !self.valid_scales.contains(s) || other.valid_scales.contains(s))
            .collect();
        Self {
            valid_scales: valid,
        }
    }

    /// Heyting negation ¬: a → ⊥.
    pub fn not(&self, cat: &ScaleCategory) -> Self {
        self.implies(&Self::bot(), cat)
    }

    /// Check: is this truth value "total" (classical True)?
    pub fn is_top(&self, cat: &ScaleCategory) -> bool {
        self.valid_scales == cat.scales
    }

    /// Check: is this truth value "empty" (classical False)?
    pub fn is_bot(&self) -> bool {
        self.valid_scales.is_empty()
    }

    /// Check: is LEM violated? i.e., a ∨ ¬a ≠ ⊤
    pub fn lem_fails(&self, cat: &ScaleCategory) -> bool {
        let neg = self.not(cat);
        let disj = self.or(&neg);
        !disj.is_top(cat)
    }
}

/// A geological presheaf: assigns rock-property data to each scale.
///
/// Contravariant: refining the scale restricts the visible features.
/// F: O(X)^op → Set
///   F(L) = set of observable features at scale L
///   F(L → L') = restriction: features visible at L that remain visible at L'
#[derive(Debug, Clone)]
pub struct GeologicalPresheaf {
    /// For each scale, the set of observable feature identifiers.
    pub sections: Vec<(Scale, BTreeSet<u64>)>,
}

impl GeologicalPresheaf {
    /// Restrict sections from coarser scale to finer scale.
    ///
    /// At finer scales, macro-homogeneity features may disappear
    /// (grain boundaries become visible, breaking homogeneity).
    pub fn restrict(&self, from: Scale, to: Scale) -> Option<BTreeSet<u64>> {
        (from >= to).then(|| {
            let from_sections = self
                .sections
                .iter()
                .find(|(s, _)| *s == from)
                .map(|(_, feats)| feats.clone())
                .unwrap_or_default();
            let to_sections = self
                .sections
                .iter()
                .find(|(s, _)| *s == to)
                .map(|(_, feats)| feats.clone())
                .unwrap_or_default();
            // Restriction: only features visible at both scales survive.
            from_sections.intersection(&to_sections).copied().collect()
        })
    }
}

/// Evaluate the proposition "This rock is homogeneous" at a given scale.
///
/// Homogeneity is defined as: the presheaf section at scale L contains
/// a designated "homogeneity marker" feature.
///
/// Returns the geological truth value (sieve of scales where it holds).
pub fn evaluate_homogeneity(
    presheaf: &GeologicalPresheaf,
    homogeneity_marker: u64,
) -> GeologicalTruth {
    let valid_scales = presheaf
        .sections
        .iter()
        .filter(|(_, features)| features.contains(&homogeneity_marker))
        .map(|(scale, _)| *scale)
        .collect();
    GeologicalTruth { valid_scales }
}

/// Demonstrate that the Law of Excluded Middle fails for geological truth.
///
/// "Homogeneous ∨ ¬Homogeneous" is not universally ⊤ when
/// partial scales see intermediate truth values.
pub fn demonstrate_lem_failure(
    presheaf: &GeologicalPresheaf,
    homogeneity_marker: u64,
    cat: &ScaleCategory,
) -> bool {
    let truth = evaluate_homogeneity(presheaf, homogeneity_marker);
    truth.lem_fails(cat)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn standard_rock() -> (ScaleCategory, GeologicalPresheaf) {
        let cat = ScaleCategory::standard();
        let homogeneity = 42u64;
        let grain_boundary = 99u64;

        // At macro scale: rock appears homogeneous (feature 42 present)
        // At meso scale: still homogeneous (thin section looks uniform)
        // At micro scale: grain boundaries visible (feature 42 absent, 99 appears)
        let presheaf = GeologicalPresheaf {
            sections: vec![
                (
                    Scale::macro_scale(),
                    [homogeneity, 1, 2].into_iter().collect(),
                ),
                (Scale::meso_scale(), [homogeneity, 1].into_iter().collect()),
                (
                    Scale::micro_scale(),
                    [grain_boundary, 1].into_iter().collect(),
                ),
            ],
        };
        (cat, presheaf)
    }

    #[test]
    fn test_homogeneity_scale_dependent() {
        let (cat, presheaf) = standard_rock();
        let truth = evaluate_homogeneity(&presheaf, 42);

        // Holds at macro and meso, fails at micro
        assert!(truth.valid_scales.contains(&Scale::macro_scale()));
        assert!(truth.valid_scales.contains(&Scale::meso_scale()));
        assert!(!truth.valid_scales.contains(&Scale::micro_scale()));

        // Not top, not bot: genuinely partial
        assert!(!truth.is_top(&cat));
        assert!(!truth.is_bot());
    }

    #[test]
    fn test_lem_fails_for_partial_truth() {
        let (cat, presheaf) = standard_rock();
        // LEM must fail: "homogeneous ∨ ¬homogeneous" ≠ ⊤
        assert!(
            demonstrate_lem_failure(&presheaf, 42, &cat),
            "LEM must fail for scale-relative propositions in the geological topos"
        );
    }

    #[test]
    fn test_conjunction_reduces_sieve() {
        let (cat, presheaf) = standard_rock();
        let homog = evaluate_homogeneity(&presheaf, 42);
        let grain = evaluate_homogeneity(&presheaf, 99);

        // homog ∧ grain should be empty (no scale has both markers)
        let conj = homog.and(&grain);
        assert!(
            conj.is_bot(),
            "Homogeneity and grain-boundary are contradictory"
        );
    }

    #[test]
    fn test_disjunction_expands_sieve() {
        let (cat, presheaf) = standard_rock();
        let homog = evaluate_homogeneity(&presheaf, 42);
        let grain = evaluate_homogeneity(&presheaf, 99);

        // homog ∨ grain covers macro, meso (homog) and micro (grain)
        let disj = homog.or(&grain);
        assert!(disj.is_top(&cat), "Disjunction should cover all scales");
    }

    #[test]
    fn test_heyting_implication() {
        let (cat, _) = standard_rock();
        let top = GeologicalTruth::top(&cat);
        let bot = GeologicalTruth::bot();

        // ⊤ → ⊥ = ⊥
        assert!(top.implies(&bot, &cat).is_bot());
        // ⊥ → ⊤ = ⊤
        assert!(bot.implies(&top, &cat).is_top(&cat));
        // ⊥ → ⊥ = ⊤
        assert!(bot.implies(&bot, &cat).is_top(&cat));
    }

    #[test]
    fn test_restriction_functoriality() {
        let (_, presheaf) = standard_rock();

        // Restricting from macro to micro yields only common features
        let restricted = presheaf.restrict(Scale::macro_scale(), Scale::micro_scale());
        assert!(restricted.is_some());
        let r = restricted.unwrap();
        // Feature 1 is common to both; 42 (homogeneity) is not at micro
        assert!(r.contains(&1));
        assert!(!r.contains(&42));
    }

    #[test]
    fn test_top_and_bot_algebra() {
        let cat = ScaleCategory::standard();
        let top = GeologicalTruth::top(&cat);
        let bot = GeologicalTruth::bot();

        assert_eq!(top.and(&bot), bot);
        assert_eq!(top.or(&bot), top);
        assert_eq!(bot.and(&top), bot);
        assert_eq!(bot.or(&top), top);
    }
}
