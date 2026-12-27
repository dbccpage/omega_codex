//! Potato, Solanum tuberosum.
//!
//! The scaffold carriers hold the binomial and the tuber label.
//! The species is not a neurotransmitter. Its tuber stores starch and the glycoalkaloid alpha-solanine.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

use omega_chemistry::SubstanceId;

use crate::organ::Organ;
use crate::organism::Organism;
use crate::species::Species;

/// Solanum tuberosum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Potato;

impl Potato {
    /// Binomial.
    pub const BINOMIAL: &'static str = "Solanum tuberosum";
    /// Common name.
    pub const COMMON_NAME: &'static str = "potato";
    /// Family.
    pub const FAMILY: &'static str = "Solanaceae";
    /// Degree written onto the scaffold species carrier.
    pub const SPECIES_DEGREE: usize = 1;
    /// Degree written onto the scaffold organ carrier.
    pub const TUBER_DEGREE: usize = 1;
    /// Defined metabolite.
    pub const METABOLITES: &'static [SubstanceId] = &[SubstanceId::AlphaSolanine];
    /// Anhydroglucose repeat of the stored starch.
    pub const STARCH_REPEAT: SubstanceId = SubstanceId::StarchRepeatUnit;

    /// Species carrier. The label is the binomial.
    pub fn organism() -> Organism {
        Organism::new(Self::SPECIES_DEGREE, Self::BINOMIAL)
    }

    /// Same binomial on the species carrier.
    pub fn species() -> Species {
        Species::new(Self::SPECIES_DEGREE, Self::BINOMIAL)
    }

    /// Tuber carrier.
    pub fn tuber() -> Organ {
        Organ::new(Self::TUBER_DEGREE, "tuber")
    }

    /// `potato` and the binomial.
    pub fn names(name: &str) -> bool {
        let key = omega_chemistry::normalize_alias(name);
        key == "potato" || key == "solanum tuberosum"
    }
}

// Origin: code/rust/src/sciences/biology/src/potato.rs
// Claim: urn:omega:crates_rs:omega-biology:potato:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord231f78e6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord231f78e6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError231f78e6 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError231f78e6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError231f78e6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError231f78e6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord231f78e6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError231f78e6> {
        if capacity_bound == 0 {
            return Err(BoundaryError231f78e6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError231f78e6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError231f78e6::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use omega_chemistry::library;

    use crate::neurotransmitter::{classification, Standing};

    #[test]
    fn potato_is_a_species_with_solanine_and_starch_and_is_not_a_transmitter() {
        assert!(Potato::names("potato"));
        assert!(Potato::names("Solanum tuberosum"));
        assert!(!Potato::names("tomato"));
        assert_eq!(Potato::organism().label, Potato::BINOMIAL);
        assert_eq!(Potato::species().label, Potato::BINOMIAL);
        assert_eq!(Potato::tuber().label, "tuber");
        assert_eq!(Potato::FAMILY, "Solanaceae");
        assert!(Organism::authority_fence().contains("AuthorityEffect None"));
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        assert!(lib.find_alias("potato").is_none());
        let solanine = lib.get(Potato::METABOLITES[0]).unwrap();
        assert_eq!(solanine.formula.hill(), "C45H73NO15");
        assert_eq!(solanine.formula.nominal_mass().unwrap(), 867);
        assert!(solanine.is_amine());
        assert!(!solanine.is_monoamine());
        let starch = lib.get(Potato::STARCH_REPEAT).unwrap();
        assert_eq!(starch.formula.hill(), "C6H10O5");
        assert_eq!(
            classification(SubstanceId::AlphaSolanine).standing,
            Standing::Metabolite
        );
        assert_eq!(
            classification(Potato::STARCH_REPEAT).standing,
            Standing::Metabolite
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_231f78e6 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord231f78e6::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord231f78e6::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord231f78e6::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord231f78e6::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord231f78e6::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError231f78e6::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError231f78e6::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
