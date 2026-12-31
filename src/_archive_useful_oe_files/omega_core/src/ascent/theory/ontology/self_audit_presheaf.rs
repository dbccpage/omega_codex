//! --- yaml
//! title: self_audit_presheaf
//! file_name: self_audit_presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/self_audit_presheaf.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 1d2edb96f40cf76147c5e5eef9a4be2a2b3da12516793c22d60184815b83c489
//! version: 2
//! ---

//! # Self-Audit Presheaf: F: AscentPoset^op → Ω
//!
//! Constructs a presheaf over the Omniversal Ascent poset (Meta-11 through Meta-26)
//! from the system's `EpistemicTrace`. The presheaf assigns an `OmegaVerdict` section
//! to each meta-level, and restriction maps propagate verdicts downward using the
//! existing `forget` functors (higher → lower = verdict meets).
//!
//! ## Coherence Criterion
//!
//! The system's self-reflection is globally consistent iff:
//!
//! ```text
//!   ||δσ||₁ = 0   ⟺   H¹(AscentPoset; Ω) = 0
//! ```
//!
//! where δσ is the coboundary of the section σ (verdict assignment).
//!
//! ## Architecture
//!
//! ```text
//! EpistemicTrace ──lift──→ SelfAuditPresheaf ──audit──→ AuditResult
//!                              │                            │
//!                              │  sections: Meta → Ω        │  norm, tears, H¹
//!                              │  restriction: n+1 → n      │
//!                              └────────────────────────────-┘
//! ```

use std::collections::BTreeMap;
use std::fmt;

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::omega_engine::agent_functor::EpistemicTrace;

// ============================================================================
// Ascent Poset: the base category
// ============================================================================

/// The minimal meta-level in the Omniversal Ascent (Affine types).
pub const META_MIN: u8 = 11;
/// The maximal meta-level in the Omniversal Ascent (The Continuum).
pub const META_MAX: u8 = 26;

/// Covering relations in the Ascent Poset.
/// Each tuple (lower, higher) represents a morphism lower → higher in the poset,
/// which induces a restriction map higher → lower in the presheaf (contravariance).
///
/// The levels correspond to:
///   11: Affine (Azazel)       12: Cohomological (Ariadne)
///   13: Conformal (Srinivasa) 14: Kolmogorov (Kolmogorov)
///   15: HoTT (Grothendieck)   16: Topos Boundary (Boole)
///   17: Autopoietic (the Forge's self-modification endofunctor)
///   18: Orbit Reduction       19: Rewrite Engine
///   20: Symmetry Break (Giordano)
///   21-26: Extended Ascent (Magic Gap, Proof Types, through The Continuum)
pub fn covering_edges() -> Vec<(u8, u8)> {
    (META_MIN..META_MAX).map(|n| (n, n + 1)).collect()
}

// ============================================================================
// MetaSection: a section of the presheaf at one meta-level
// ============================================================================

/// A section of the self-audit presheaf at a single meta-level.
///
/// Carries the OmegaVerdict (the truth value in the Heyting algebra Ω)
/// plus optional diagnostic metadata.
#[derive(Clone, Debug, PartialEq)]
pub struct MetaSection {
    /// The meta-level this section is assigned to.
    pub level: u8,
    /// The OmegaVerdict at this level.
    pub verdict: OmegaVerdict,
    /// Coherence score: 1.0 = fully coherent, 0.0 = fully torn.
    pub coherence: f64,
    /// Optional Betti certificate hash (from boundary check at this level).
    pub betti_hash: Option<u64>,
}

impl MetaSection {
    /// Create a section from a verdict.
    pub fn new(level: u8, verdict: OmegaVerdict) -> Self {
        let coherence = match verdict {
            OmegaVerdict::Diamond | OmegaVerdict::SovereignMirror => 1.0,
            OmegaVerdict::SovereignParadox => 0.8,
            OmegaVerdict::Goo => 0.5,
            OmegaVerdict::Coal => 0.2,
            OmegaVerdict::Void => 0.0,
        };
        Self {
            level,
            verdict,
            coherence,
            betti_hash: None,
        }
    }

    /// Attach a Betti certificate hash.
    pub fn with_betti_hash(mut self, hash: u64) -> Self {
        self.betti_hash = Some(hash);
        self
    }

    /// The numeric rank of this verdict in the Heyting lattice (0..5).
    pub fn verdict_rank(&self) -> u8 {
        match self.verdict {
            OmegaVerdict::Void => 0,
            OmegaVerdict::Coal => 1,
            OmegaVerdict::Goo => 2,
            OmegaVerdict::SovereignParadox => 3,
            OmegaVerdict::SovereignMirror => 4,
            OmegaVerdict::Diamond => 5,
        }
    }
}

// ============================================================================
// Coboundary defect: δσ at a single covering edge
// ============================================================================

/// A single coboundary defect at a covering edge (lower → higher).
#[derive(Clone, Debug)]
pub struct CoboundaryDefect {
    /// The lower meta-level.
    pub lower: u8,
    /// The higher meta-level.
    pub higher: u8,
    /// The verdict at the lower level.
    pub lower_verdict: OmegaVerdict,
    /// The verdict at the higher level.
    pub higher_verdict: OmegaVerdict,
    /// The restriction of the higher verdict to the lower level.
    /// For the presheaf: F(lower → higher) : F(higher) → F(lower).
    pub restricted_verdict: OmegaVerdict,
    /// The defect magnitude: |rank(restricted) - rank(actual)|.
    pub defect: u32,
}

// ============================================================================
// AuditResult: the full audit output
// ============================================================================

/// The result of a self-audit computation.
#[derive(Clone, Debug)]
pub struct AuditResult {
    /// The L₁ coboundary norm: ||δσ||₁ = Σ |defect(e)| over all covering edges.
    /// Zero means the presheaf is globally consistent (fixed point).
    pub coboundary_norm: u32,
    /// Number of meta-levels with sections.
    pub n_sections: usize,
    /// Number of covering edges with non-zero defect (tears).
    pub n_tears: usize,
    /// The individual defects at each covering edge.
    pub defects: Vec<CoboundaryDefect>,
    /// The global verdict: meet of all section verdicts.
    pub global_verdict: OmegaVerdict,
    /// Is the presheaf globally consistent? (||δσ||₁ == 0)
    pub is_consistent: bool,
}

impl AuditResult {
    /// Human-readable summary.
    pub fn summary(&self) -> String {
        if self.is_consistent {
            format!(
                "✅ Self-audit CONSISTENT: ||δσ||₁ = 0, {} sections, global = {}",
                self.n_sections, self.global_verdict
            )
        } else {
            format!(
                "⚠️  Self-audit TORN: ||δσ||₁ = {}, {} tears across {} sections, global = {}",
                self.coboundary_norm, self.n_tears, self.n_sections, self.global_verdict
            )
        }
    }
}

impl fmt::Display for AuditResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.summary())
    }
}

// ============================================================================
// SelfAuditPresheaf: F: AscentPoset^op → Ω
// ============================================================================

/// The Self-Audit Presheaf: a contravariant functor from the Ascent Poset
/// to the Heyting algebra Ω (OmegaVerdict).
///
/// For each meta-level n, F(n) is a `MetaSection`.
/// For each covering relation n → n+1 in the poset, the restriction map
/// F(n → n+1) : F(n+1) → F(n) is the `meet` of the higher verdict with
/// the lower verdict's expected coherence level.
#[derive(Clone, Debug)]
pub struct SelfAuditPresheaf {
    /// Sections indexed by meta-level (sorted by BTreeMap).
    pub sections: BTreeMap<u8, MetaSection>,
}

impl SelfAuditPresheaf {
    /// Create an empty presheaf.
    pub fn new() -> Self {
        Self {
            sections: BTreeMap::new(),
        }
    }

    /// Lift an `EpistemicTrace` into the presheaf.
    ///
    /// Each tier verdict in the trace is mapped to the corresponding meta-level.
    /// Tiers outside [META_MIN, META_MAX] are clamped.
    /// Missing levels receive `OmegaVerdict::Goo` (ambiguous / unobserved).
    pub fn from_epistemic_trace(trace: &EpistemicTrace) -> Self {
        let mut sections = BTreeMap::new();

        // First, populate from the trace
        for (&tier, &verdict) in &trace.tier_verdicts {
            if (META_MIN..=META_MAX).contains(&tier) {
                sections.insert(tier, MetaSection::new(tier, verdict));
            }
        }

        // Fill missing levels with Goo (unobserved)
        for level in META_MIN..=META_MAX {
            sections
                .entry(level)
                .or_insert_with(|| MetaSection::new(level, OmegaVerdict::Goo));
        }

        Self { sections }
    }

    /// Set the section at a specific meta-level.
    pub fn set_section(&mut self, level: u8, verdict: OmegaVerdict) {
        self.sections
            .insert(level, MetaSection::new(level, verdict));
    }

    /// Get the section at a specific meta-level.
    pub fn get_section(&self, level: u8) -> Option<&MetaSection> {
        self.sections.get(&level)
    }

    /// Restriction map: restrict the section at `higher` to the level `lower`.
    ///
    /// In the presheaf, for a covering relation lower → higher:
    ///   F(lower → higher) : F(higher) → F(lower)
    ///
    /// The restriction is the `meet` (greatest lower bound) because moving
    /// down the tower can only lose or preserve information, never gain it.
    /// This mirrors the forgetful functors: `forget(ChainComplex) = AffineResource`,
    /// `forget(HomSpace) = betti_1`, etc.
    pub fn restrict(&self, higher: u8, lower: u8) -> Option<OmegaVerdict> {
        if higher <= lower {
            return None; // Wrong direction
        }
        let higher_section = self.sections.get(&higher)?;
        let lower_section = self.sections.get(&lower)?;

        // The restriction is the meet: the higher verdict can't exceed
        // what the lower level supports.
        Some(higher_section.verdict.meet(&lower_section.verdict))
    }

    /// Compute the coboundary δσ at each covering edge.
    ///
    /// For each covering relation (n, n+1):
    ///   δσ(n, n+1) = |rank(restrict(F(n+1), n)) - rank(F(n))|
    ///
    /// If restrict(F(n+1)) == F(n), the section is compatible and the defect is 0.
    pub fn compute_coboundary(&self) -> Vec<CoboundaryDefect> {
        let mut defects = Vec::new();

        for (lower, higher) in covering_edges() {
            let lower_section = match self.sections.get(&lower) {
                Some(s) => s,
                None => continue,
            };
            let higher_section = match self.sections.get(&higher) {
                Some(s) => s,
                None => continue,
            };

            // The restricted verdict: what the higher level "looks like" when
            // projected down to the lower level.
            let restricted = higher_section.verdict.meet(&lower_section.verdict);

            // The defect is the absolute rank difference between
            // the actual lower verdict and what the higher level restricts to.
            let rank_actual = lower_section.verdict_rank() as i32;
            let rank_restricted = MetaSection::new(lower, restricted).verdict_rank() as i32;
            let defect = (rank_actual - rank_restricted).unsigned_abs();

            defects.push(CoboundaryDefect {
                lower,
                higher,
                lower_verdict: lower_section.verdict,
                higher_verdict: higher_section.verdict,
                restricted_verdict: restricted,
                defect,
            });
        }

        defects
    }

    /// Full self-audit: compute the presheaf's coboundary norm and coherence.
    pub fn audit(&self) -> AuditResult {
        let defects = self.compute_coboundary();
        let coboundary_norm: u32 = defects.iter().map(|d| d.defect).sum();
        let n_tears = defects.iter().filter(|d| d.defect > 0).count();
        let n_sections = self.sections.len();

        // Global verdict: meet of ALL section verdicts
        let global_verdict = self
            .sections
            .values()
            .map(|s| s.verdict)
            .fold(OmegaVerdict::Diamond, |acc, v| acc.meet(&v));

        AuditResult {
            coboundary_norm,
            n_sections,
            n_tears,
            defects,
            global_verdict,
            is_consistent: coboundary_norm == 0,
        }
    }

    /// Is the presheaf globally consistent?
    /// Equivalent to ||δσ||₁ == 0.
    pub fn is_globally_consistent(&self) -> bool {
        self.audit().is_consistent
    }
}

impl Default for SelfAuditPresheaf {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: build an EpistemicTrace with the given tier→verdict pairs.
    fn trace_from(pairs: &[(u8, OmegaVerdict)]) -> EpistemicTrace {
        let mut trace = EpistemicTrace::new();
        for &(tier, verdict) in pairs {
            trace.add_verdict(tier, verdict);
        }
        trace
    }

    #[test]
    fn test_consistent_trace_all_diamond() {
        // All levels Diamond → coboundary norm = 0
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert_eq!(result.coboundary_norm, 0);
        assert!(result.is_consistent);
        assert_eq!(result.n_tears, 0);
        assert_eq!(result.global_verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_consistent_trace_all_coal() {
        // All levels Coal → still consistent (all agree)
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Coal))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert_eq!(result.coboundary_norm, 0);
        assert!(result.is_consistent);
        assert_eq!(result.global_verdict, OmegaVerdict::Coal);
    }

    #[test]
    fn test_single_tear_detected() {
        // All Diamond except one Coal → at least one tear
        let mut pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        // Insert a Coal at Meta-15
        pairs.iter_mut().find(|(n, _)| *n == 15).unwrap().1 = OmegaVerdict::Coal;

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert!(
            result.coboundary_norm > 0,
            "Should detect non-zero coboundary norm"
        );
        assert!(result.n_tears > 0, "Should have at least one tear");
        assert!(!result.is_consistent);
        // Global verdict should be Coal (meet of all)
        assert_eq!(result.global_verdict, OmegaVerdict::Coal);
    }

    #[test]
    fn test_multi_tear() {
        // Alternating Diamond/Coal → many tears
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| {
                if n % 2 == 0 {
                    (n, OmegaVerdict::Diamond)
                } else {
                    (n, OmegaVerdict::Coal)
                }
            })
            .collect();

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert!(result.coboundary_norm > 0);
        assert!(
            result.n_tears > 1,
            "Alternating should produce multiple tears"
        );
    }

    #[test]
    fn test_restriction_semantics() {
        // Higher = Diamond, Lower = Diamond → restriction = Diamond
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Diamond);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        let restricted = presheaf.restrict(15, 14);
        assert_eq!(restricted, Some(OmegaVerdict::Diamond));
    }

    #[test]
    fn test_restriction_meet_semantics() {
        // Higher = Diamond, Lower = Coal → restriction = meet(Diamond, Coal) = Coal
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Coal);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        let restricted = presheaf.restrict(15, 14);
        assert_eq!(restricted, Some(OmegaVerdict::Coal));
    }

    #[test]
    fn test_restriction_wrong_direction() {
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Diamond);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        // lower → higher is invalid for restriction
        assert_eq!(presheaf.restrict(14, 15), None);
        // same level is invalid
        assert_eq!(presheaf.restrict(14, 14), None);
    }

    #[test]
    fn test_empty_trace_goo_fill() {
        // Empty trace → all levels filled with Goo → consistent
        let trace = EpistemicTrace::new();
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);

        assert_eq!(presheaf.sections.len(), (META_MAX - META_MIN + 1) as usize);
        for section in presheaf.sections.values() {
            assert_eq!(section.verdict, OmegaVerdict::Goo);
        }

        let result = presheaf.audit();
        assert!(result.is_consistent, "All-Goo should be consistent");
        assert_eq!(result.global_verdict, OmegaVerdict::Goo);
    }

    #[test]
    fn test_partial_trace_fills_gaps() {
        // Only Meta-11 and Meta-20 set; rest should be Goo
        let trace = trace_from(&[(11, OmegaVerdict::Diamond), (20, OmegaVerdict::Diamond)]);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);

        assert_eq!(
            presheaf.get_section(11).unwrap().verdict,
            OmegaVerdict::Diamond
        );
        assert_eq!(presheaf.get_section(15).unwrap().verdict, OmegaVerdict::Goo);
        assert_eq!(
            presheaf.get_section(20).unwrap().verdict,
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_audit_result_display() {
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        let summary = format!("{}", result);
        assert!(summary.contains("CONSISTENT"));
        assert!(summary.contains("||δσ||₁ = 0"));
    }

    #[test]
    fn test_coboundary_defect_details() {
        // Diamond everywhere except Meta-13 = Void
        let mut pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        pairs.iter_mut().find(|(n, _)| *n == 13).unwrap().1 = OmegaVerdict::Void;

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let defects = presheaf.compute_coboundary();

        // Edge 12→13: Diamond → Void should have large defect
        let edge_12_13 = defects.iter().find(|d| d.lower == 12 && d.higher == 13);
        assert!(edge_12_13.is_some());
        let defect = edge_12_13.unwrap();
        assert!(
            defect.defect > 0,
            "Diamond→Void boundary should have nonzero defect"
        );
        assert_eq!(defect.lower_verdict, OmegaVerdict::Diamond);
        assert_eq!(defect.higher_verdict, OmegaVerdict::Void);
    }

    #[test]
    fn test_monotone_verdicts_consistent() {
        // Monotone increasing: Void, Coal, Goo, ..., Diamond
        // This should be consistent because restriction(higher) = meet(higher, lower) = lower
        // and that equals the actual lower verdict.
        let levels: Vec<OmegaVerdict> = vec![
            OmegaVerdict::Void,             // 11
            OmegaVerdict::Coal,             // 12
            OmegaVerdict::Goo,              // 13
            OmegaVerdict::SovereignParadox, // 14
            OmegaVerdict::SovereignMirror,  // 15
            OmegaVerdict::Diamond,          // 16
        ];
        let mut pairs = Vec::new();
        for (i, &v) in levels.iter().enumerate() {
            pairs.push((META_MIN + i as u8, v));
        }
        // Fill rest with Diamond
        for n in (META_MIN + levels.len() as u8)..=META_MAX {
            pairs.push((n, OmegaVerdict::Diamond));
        }

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        // Monotone increasing IS consistent: restriction(higher) = meet(higher, lower) = lower = actual
        assert!(
            result.is_consistent,
            "Monotone increasing verdicts should be consistent: norm = {}",
            result.coboundary_norm
        );
    }

    #[test]
    fn test_betti_hash_attachment() {
        let section = MetaSection::new(12, OmegaVerdict::Diamond).with_betti_hash(0xDEAD_BEEF);
        assert_eq!(section.betti_hash, Some(0xDEAD_BEEF));
        assert_eq!(section.level, 12);
    }

    #[test]
    fn test_covering_edges() {
        let edges = covering_edges();
        assert_eq!(edges.len(), (META_MAX - META_MIN) as usize);
        assert_eq!(edges[0], (META_MIN, META_MIN + 1));
        assert_eq!(*edges.last().unwrap(), (META_MAX - 1, META_MAX));
    }
}
