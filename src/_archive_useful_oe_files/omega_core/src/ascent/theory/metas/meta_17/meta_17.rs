//! --- yaml
//! title: Meta 17
//! file_name: meta_17.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-17: Autopoietic (Demiurge) — Classification-Preserving Endofunctor
//!
//! FSP question: "Does the endofunctor preserve classification?"
//!
//! An autopoietic rewrite rewrites the tower (adds/removes/modifies lambdas)
//! while preserving the tower's classification (OmegaVerdict).
//! This meta checks that a proposed rewrite F: Tower → Tower satisfies
//! classify(F(T)) = classify(T) — the endofunctor preserves the invariant.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

/// An autopoietic rewrite proposal.
#[derive(Debug, Clone)]
pub struct RewriteProposal {
    /// Classification (OmegaVerdict) of the tower BEFORE the rewrite.
    pub pre_verdict: OmegaVerdict,
    /// Classification (OmegaVerdict) of the tower AFTER the rewrite.
    pub post_verdict: OmegaVerdict,
    /// ℓ¹ coboundary norm before rewrite.
    pub pre_l1_norm: f64,
    /// ℓ¹ coboundary norm after rewrite.
    pub post_l1_norm: f64,
    /// Number of lambdas modified.
    pub n_modified: usize,
    /// Number of lambdas added.
    pub n_added: usize,
    /// Number of lambdas removed.
    pub n_removed: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum AutopoieticVerdict {
    /// Rewrite preserves classification AND does not increase ℓ¹ norm.
    Preserving,
    /// Rewrite preserves classification but increases ℓ¹ norm (degrading).
    Degrading { l1_increase: f64 },
    /// Rewrite changes classification (breaks invariant).
    Breaking {
        from: OmegaVerdict,
        to: OmegaVerdict,
    },
    /// Rewrite improves classification (promotes to a higher verdict).
    Improving {
        from: OmegaVerdict,
        to: OmegaVerdict,
    },
}

impl RewriteProposal {
    /// Check if the classification is preserved.
    pub fn classification_preserved(&self) -> bool {
        self.pre_verdict == self.post_verdict
    }

    /// Check if the ℓ¹ norm is non-increasing.
    pub fn l1_non_increasing(&self) -> bool {
        self.post_l1_norm <= self.pre_l1_norm + 1e-12
    }

    /// Net change in ℓ¹ norm.
    pub fn l1_delta(&self) -> f64 {
        self.post_l1_norm - self.pre_l1_norm
    }

    /// Classify the rewrite.
    pub fn classify(&self) -> AutopoieticVerdict {
        if self.pre_verdict == self.post_verdict {
            if self.l1_non_increasing() {
                AutopoieticVerdict::Preserving
            } else {
                AutopoieticVerdict::Degrading {
                    l1_increase: self.l1_delta(),
                }
            }
        } else if self.post_verdict > self.pre_verdict {
            AutopoieticVerdict::Improving {
                from: self.pre_verdict,
                to: self.post_verdict,
            }
        } else {
            AutopoieticVerdict::Breaking {
                from: self.pre_verdict,
                to: self.post_verdict,
            }
        }
    }

    /// Project to OmegaVerdict.
    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.classify() {
            AutopoieticVerdict::Preserving => OmegaVerdict::Diamond,
            AutopoieticVerdict::Improving { .. } => OmegaVerdict::Diamond,
            AutopoieticVerdict::Degrading { .. } => OmegaVerdict::Goo,
            AutopoieticVerdict::Breaking { .. } => OmegaVerdict::Coal,
        }
    }
}

pub struct Meta17;

impl AscentLevel for Meta17 {
    type Object = RewriteProposal;
    fn character() -> &'static str {
        "Demiurge"
    }
    fn level() -> u8 {
        17
    }
}

impl Meta17 {
    pub fn lift(
        pre: OmegaVerdict,
        post: OmegaVerdict,
        pre_l1: f64,
        post_l1: f64,
        modified: usize,
        added: usize,
        removed: usize,
    ) -> RewriteProposal {
        RewriteProposal {
            pre_verdict: pre,
            post_verdict: post,
            pre_l1_norm: pre_l1,
            post_l1_norm: post_l1,
            n_modified: modified,
            n_added: added,
            n_removed: removed,
        }
    }
    pub fn forget(p: &RewriteProposal) -> AutopoieticVerdict {
        p.classify()
    }
    pub fn fsp_reduction(p: &RewriteProposal) -> FspView {
        FspView {
            level: 17,
            character: "Demiurge",
            description: format!(
                "{:?}→{:?}, Δℓ¹={:.4}, mod={}, +{}/-{}, {:?}",
                p.pre_verdict,
                p.post_verdict,
                p.l1_delta(),
                p.n_modified,
                p.n_added,
                p.n_removed,
                p.classify()
            ),
            classification: None,
            problem: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_preserving() {
        let p = RewriteProposal {
            pre_verdict: OmegaVerdict::Diamond,
            post_verdict: OmegaVerdict::Diamond,
            pre_l1_norm: 1.0,
            post_l1_norm: 0.8,
            n_modified: 1,
            n_added: 0,
            n_removed: 0,
        };
        assert!(matches!(p.classify(), AutopoieticVerdict::Preserving));
        assert_eq!(p.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_degrading() {
        let p = RewriteProposal {
            pre_verdict: OmegaVerdict::Diamond,
            post_verdict: OmegaVerdict::Diamond,
            pre_l1_norm: 1.0,
            post_l1_norm: 2.5,
            n_modified: 3,
            n_added: 2,
            n_removed: 0,
        };
        assert!(matches!(p.classify(), AutopoieticVerdict::Degrading { .. }));
        assert_eq!(p.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_breaking() {
        let p = RewriteProposal {
            pre_verdict: OmegaVerdict::Diamond,
            post_verdict: OmegaVerdict::Coal,
            pre_l1_norm: 1.0,
            post_l1_norm: 5.0,
            n_modified: 5,
            n_added: 0,
            n_removed: 3,
        };
        assert!(matches!(p.classify(), AutopoieticVerdict::Breaking { .. }));
        assert_eq!(p.to_verdict(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_improving() {
        let p = RewriteProposal {
            pre_verdict: OmegaVerdict::Goo,
            post_verdict: OmegaVerdict::Diamond,
            pre_l1_norm: 3.0,
            post_l1_norm: 0.5,
            n_modified: 2,
            n_added: 1,
            n_removed: 0,
        };
        assert!(matches!(p.classify(), AutopoieticVerdict::Improving { .. }));
        assert_eq!(p.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta17::character(), "Demiurge");
        assert_eq!(Meta17::level(), 17);
    }
}
