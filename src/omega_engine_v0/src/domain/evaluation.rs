//! Evaluation records for RN-021 and RN-022.
//!
//! Two independent axes and one provenance class per record:
//!
//! - RN-021: validity and novelty are independent dimensions.
//!   [`EvaluationRecord`] stores them as separate fields, set
//!   separately; neither is computed from the other, and all four
//!   quadrants are representable (a verified result can be entirely
//!   established mathematics; a novel claim can be invalid).
//! - RN-022: provenance is one of four classes — imported,
//!   represented, independently reconstructed, independently
//!   verified. The class `IndependentlyVerified` is assignable only
//!   when the record carries a checker-run reference (the checker
//!   identity and the receipt/record of its run on this item). A
//!   hash, a label, or a self-report is not a checker run and cannot
//!   promote a record to that class.
//!
//! This module classifies; it does not verify anything itself.
//! AuthorityEffect: None.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Validity {
    Valid,
    Invalid,
    Unassessed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Novelty {
    Novel,
    Established,
    Unassessed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProvenanceClass {
    Imported,
    Represented,
    IndependentlyReconstructed,
    IndependentlyVerified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvaluationRefusal {
    /// `IndependentlyVerified` was claimed without a checker-run
    /// reference.
    VerifiedWithoutCheckerRun,
    /// A checker-run reference was supplied for a class that does
    /// not use one; the reference would be decoration.
    CheckerRunOnUnverifiedClass,
    EmptyItem,
}

impl fmt::Display for EvaluationRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EVALUATION_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationRecord {
    item: String,
    validity: Validity,
    novelty: Novelty,
    provenance: ProvenanceClass,
    checker_run: Option<String>,
}

impl EvaluationRecord {
    /// `checker_run` names the checker and its run record (for
    /// example `"cargo test domain::witness (this PR), receipt in
    /// paper_claim_ledger.md"`). It is required exactly when
    /// `provenance` is `IndependentlyVerified`.
    pub fn try_new(
        item: impl Into<String>,
        validity: Validity,
        novelty: Novelty,
        provenance: ProvenanceClass,
        checker_run: Option<String>,
    ) -> Result<Self, EvaluationRefusal> {
        let item = item.into();
        if item.trim().is_empty() {
            return Err(EvaluationRefusal::EmptyItem);
        }
        let checker_run = checker_run.filter(|s| !s.trim().is_empty());
        match provenance {
            ProvenanceClass::IndependentlyVerified if checker_run.is_none() => {
                Err(EvaluationRefusal::VerifiedWithoutCheckerRun)
            }
            ProvenanceClass::IndependentlyVerified => Ok(Self {
                item,
                validity,
                novelty,
                provenance,
                checker_run,
            }),
            _ if checker_run.is_some() => Err(EvaluationRefusal::CheckerRunOnUnverifiedClass),
            _ => Ok(Self {
                item,
                validity,
                novelty,
                provenance,
                checker_run: None,
            }),
        }
    }

    pub fn item(&self) -> &str {
        &self.item
    }
    pub fn validity(&self) -> Validity {
        self.validity
    }
    pub fn novelty(&self) -> Novelty {
        self.novelty
    }
    pub fn provenance(&self) -> ProvenanceClass {
        self.provenance
    }
    pub fn checker_run(&self) -> Option<&str> {
        self.checker_run.as_deref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rn021_validity_and_novelty_are_independent_axes() {
        // All four quadrants are representable, with the axes set
        // independently per record.
        let quadrants = [
            (Validity::Valid, Novelty::Novel),
            (Validity::Valid, Novelty::Established),
            (Validity::Invalid, Novelty::Novel),
            (Validity::Invalid, Novelty::Established),
        ];
        for (i, (v, n)) in quadrants.iter().enumerate() {
            let rec = EvaluationRecord::try_new(
                format!("item-{i}"),
                *v,
                *n,
                ProvenanceClass::Represented,
                None,
            )
            .expect("quadrant record");
            assert_eq!(rec.validity(), *v);
            assert_eq!(rec.novelty(), *n);
        }
        // A verified result can be entirely established mathematics:
        // validity and provenance say nothing about novelty.
        let old_theorem = EvaluationRecord::try_new(
            "relational join associativity",
            Validity::Valid,
            Novelty::Established,
            ProvenanceClass::IndependentlyVerified,
            Some("cargo test domain::witness::rn017 (this PR)".to_string()),
        )
        .expect("verified but established");
        assert_eq!(old_theorem.novelty(), Novelty::Established);
        assert_eq!(old_theorem.validity(), Validity::Valid);
    }

    #[test]
    fn rn022_verified_class_requires_a_checker_run() {
        // A label alone cannot promote a record to verified.
        assert_eq!(
            EvaluationRecord::try_new(
                "promoted-by-label",
                Validity::Valid,
                Novelty::Established,
                ProvenanceClass::IndependentlyVerified,
                None,
            ),
            Err(EvaluationRefusal::VerifiedWithoutCheckerRun)
        );
        // An empty string is not a checker run either.
        assert_eq!(
            EvaluationRecord::try_new(
                "promoted-by-blank",
                Validity::Valid,
                Novelty::Established,
                ProvenanceClass::IndependentlyVerified,
                Some("  ".to_string()),
            ),
            Err(EvaluationRefusal::VerifiedWithoutCheckerRun)
        );
        // The four classes are distinct and separately assignable.
        for (class, run) in [
            (ProvenanceClass::Imported, None),
            (ProvenanceClass::Represented, None),
            (ProvenanceClass::IndependentlyReconstructed, None),
            (
                ProvenanceClass::IndependentlyVerified,
                Some("checker + run record".to_string()),
            ),
        ] {
            let rec = EvaluationRecord::try_new(
                "row",
                Validity::Unassessed,
                Novelty::Unassessed,
                class,
                run,
            )
            .expect("class row");
            assert_eq!(rec.provenance(), class);
        }
        // A checker-run reference on an unverified class is refused:
        // it would decorate a row with evidence it does not have.
        assert_eq!(
            EvaluationRecord::try_new(
                "decorated",
                Validity::Unassessed,
                Novelty::Unassessed,
                ProvenanceClass::Imported,
                Some("some test ran somewhere".to_string()),
            ),
            Err(EvaluationRefusal::CheckerRunOnUnverifiedClass)
        );
    }
}
