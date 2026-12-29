//! The DDC operation alphabet `{E, R, C, I, Λ, D, M, T}`, defined once.
//!
//! AuthorityEffect: None. A letter records which lawful transition was emitted; it does not
//! mint authority.
//!
//! This is the only definition of the alphabet in the Rust workspace. `omega_wdp::ddc`
//! re-exports it, and every other crate that reads or checks a DDC letter calls
//! [`DdcOp::from_canonical_letter`] (strict) or [`DdcOp::from_letter`] (with the declared
//! aliases) instead of listing the letters again. The census test
//! `tests/omega_wdp/test_ddc_single_alphabet.rs` fails if a second list appears.
//!
//! Source: `omega_engine_research_papers/infrastructure/workbench/reference_sources/`
//! `discrete_deformation_calculus_package/discrete_deformation_calculus.md` §1.

use serde::{Deserialize, Serialize};

/// The eight lawful transitions of Discrete Deformation Calculus (`discrete_deformation_calculus.md` §1).
///
/// The letters are the canonical DDC operational alphabet \(\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\}\).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DdcOp {
    /// `E` — exact repair: discharge the defect outright (residual → 0).
    ExactRepair,
    /// `R` — residual projection: carry forward what repair could not remove.
    ResidualProjection,
    /// `C` — context exposure: declare/split the carrier and its 2-window.
    ContextExposure,
    /// `I` — integration: append to the local ledger.
    Integration,
    /// `Λ`/`Meta` — structural lift or extension. Lift *trigger* is not lift
    /// *license*: a lift needs obstruction, preservation, and
    /// non-destruction witnesses plus a terminalizer route.
    Lift,
    /// `D` — descent / re-index (e.g. refine the window).
    Descent,
    /// `M` — mutation / typed refusal.
    Refusal,
    /// `T` — terminalization. Emitting `T` records a terminal status; it does
    /// **not** mint authority (`AuthorityEffect::None`).
    Terminalize,
}

/// Backward compatibility alias for [`DdcOp`].
pub type DdaOp = DdcOp;

impl DdcOp {
    /// The spine letter.
    pub fn letter(self) -> &'static str {
        match self {
            DdcOp::ExactRepair => "E",
            DdcOp::ResidualProjection => "R",
            DdcOp::ContextExposure => "C",
            DdcOp::Integration => "I",
            DdcOp::Lift => "Λ",
            DdcOp::Descent => "D",
            DdcOp::Refusal => "M",
            DdcOp::Terminalize => "T",
        }
    }

    /// Parse a spine letter into a DDC operation.
    pub fn from_letter(s: &str) -> Option<DdcOp> {
        match s {
            "E" => Some(DdcOp::ExactRepair),
            "R" => Some(DdcOp::ResidualProjection),
            "C" => Some(DdcOp::ContextExposure),
            "I" => Some(DdcOp::Integration),
            "Λ" | "\\Lambda" | "Lambda" | "Meta" => Some(DdcOp::Lift),
            "D" => Some(DdcOp::Descent),
            "M" => Some(DdcOp::Refusal),
            "T" => Some(DdcOp::Terminalize),
            _ => None,
        }
    }

    /// The canonical spine letters, in spine order.
    pub const CANONICAL_LETTERS: [&'static str; 8] = ["E", "R", "C", "I", "Λ", "D", "M", "T"];

    /// The letters in spine order, matching `core_operad_canon::DdcOp::LETTERS`.
    pub const LETTERS: &'static [&'static str] = &Self::CANONICAL_LETTERS;

    /// Parse a canonical spine letter only; no alias is accepted.
    pub fn from_canonical_letter(s: &str) -> Option<DdcOp> {
        DdcOp::alphabet().into_iter().find(|op| op.letter() == s)
    }

    /// The full declared alphabet, in spine order.
    pub fn alphabet() -> [DdcOp; 8] {
        [
            DdcOp::ExactRepair,
            DdcOp::ResidualProjection,
            DdcOp::ContextExposure,
            DdcOp::Integration,
            DdcOp::Lift,
            DdcOp::Descent,
            DdcOp::Refusal,
            DdcOp::Terminalize,
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_canonical_letters_are_the_letters_of_the_alphabet_in_order() {
        let letters: Vec<&str> = DdcOp::alphabet().iter().map(|op| op.letter()).collect();
        assert_eq!(letters, DdcOp::CANONICAL_LETTERS);
        for op in DdcOp::alphabet() {
            assert_eq!(DdcOp::from_canonical_letter(op.letter()), Some(op));
            assert_eq!(DdcOp::from_letter(op.letter()), Some(op));
        }
    }

    #[test]
    fn a_letter_outside_the_alphabet_is_refused() {
        for bad in ["RepairReentry", "Z", "L", "e", "", "Lambda"] {
            assert_eq!(DdcOp::from_canonical_letter(bad), None, "{bad:?}");
        }
        assert_eq!(DdcOp::from_letter("RepairReentry"), None);
        assert_eq!(DdcOp::from_letter("Lambda"), Some(DdcOp::Lift));
    }
}
