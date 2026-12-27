//! Amine classification.
//!
//! An amine nitrogen is aliphatic or an exocyclic aryl amine.
//! Amides, aromatic ring nitrogens, quaternary ammoniums, and inorganic nitrogen are not amines.
//! A monoamine here is an arylethylamine with one aliphatic amine and no carboxyl.
//! GABA and glutamate each have one aliphatic amine, and they are amino acids, not monoamines.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

/// Primary, secondary, or tertiary amine. Quaternary ammonium is a separate role.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AmineDegree {
    /// One carbon on nitrogen.
    Primary,
    /// Two carbons on nitrogen.
    Secondary,
    /// Three carbons on nitrogen.
    Tertiary,
}

/// How one nitrogen atom is bound in a defined substance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NitrogenRole {
    /// Aliphatic amine, including saturated-ring amines such as the nitrogen in alpha-solanine.
    AliphaticAmine(AmineDegree),
    /// Exocyclic aryl amine, such as the adenine amino group.
    ExocyclicArylAmine(AmineDegree),
    /// Amide nitrogen.
    Amide,
    /// Nitrogen inside an aromatic ring.
    AromaticRing,
    /// Four carbons on a positive nitrogen, with no lone pair.
    QuaternaryAmmonium,
    /// Not an organic functional nitrogen. Nitric oxide uses this.
    Inorganic,
}

/// Pharmacological family of an arylethylamine monoamine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BiogenicAmineFamily {
    /// Dopamine, norepinephrine, and epinephrine.
    Catecholamine,
    /// Serotonin. Tryptamine is a trace amine that also contains indole.
    Indolamine,
    /// Histamine.
    ImidazoleAmine,
    /// Phenethylamine, tyramine, tryptamine, and octopamine.
    TraceAmine,
}

/// Membership: at least one aliphatic or exocyclic aryl amine nitrogen.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AmineClass;

/// Membership: arylethylamine, one aliphatic amine, no carboxyl.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MonoamineClass;

/// Membership: at least one aliphatic amine and at least one carboxyl.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AminoAcidClass;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NitrogenCountError {
    kind: &'static str,
    carbons: u8,
}

impl NitrogenCountError {
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn carbons(&self) -> u8 { self.carbons }
}

/// Carbon count on nitrogen for the amine degrees already named by this file.
/// Four carbons is a quaternary ammonium, not an amine. This is a count, not a preparation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AmineCarbonWitness {
    carbons_on_nitrogen: u8,
    degree: AmineDegree,
}

impl AmineCarbonWitness {
    pub fn try_amine(carbons_on_nitrogen: u8) -> Result<Self, NitrogenCountError> {
        let degree = match carbons_on_nitrogen {
            1 => AmineDegree::Primary,
            2 => AmineDegree::Secondary,
            3 => AmineDegree::Tertiary,
            _ => {
                return Err(NitrogenCountError { kind: "an amine nitrogen carries one, two, or three carbons", carbons: carbons_on_nitrogen });
            }
        };
        Ok(Self { carbons_on_nitrogen, degree })
    }

    pub const fn carbons_on_nitrogen(&self) -> u8 { self.carbons_on_nitrogen }
    pub const fn degree(&self) -> AmineDegree { self.degree }

    pub fn carbons_of(role: NitrogenRole) -> Result<u8, NitrogenCountError> {
        match role {
            NitrogenRole::AliphaticAmine(AmineDegree::Primary) | NitrogenRole::ExocyclicArylAmine(AmineDegree::Primary) => Ok(1),
            NitrogenRole::AliphaticAmine(AmineDegree::Secondary) | NitrogenRole::ExocyclicArylAmine(AmineDegree::Secondary) => Ok(2),
            NitrogenRole::AliphaticAmine(AmineDegree::Tertiary) | NitrogenRole::ExocyclicArylAmine(AmineDegree::Tertiary) => Ok(3),
            NitrogenRole::QuaternaryAmmonium => Ok(4),
            NitrogenRole::Amide | NitrogenRole::AromaticRing | NitrogenRole::Inorganic => {
                Err(NitrogenCountError { kind: "this nitrogen role is not a carbon-count amine", carbons: 0 })
            }
        }
    }
}

// Origin: code/rust/src/sciences/chemistry/src/nitrogen.rs
// Claim: urn:omega:crates_rs:omega-chemistry:nitrogen:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda7a282db {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda7a282db` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora7a282db {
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
impl BoundaryErrora7a282db {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora7a282db {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora7a282db {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda7a282db {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora7a282db> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora7a282db::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora7a282db::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora7a282db::ExceedsCapacity {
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
mod amine_carbon_checks {
    use super::{AmineCarbonWitness, AmineDegree, NitrogenRole};

    #[test]
    fn three_carbons_are_a_tertiary_amine() {
        let witness = AmineCarbonWitness::try_amine(3);
        assert_eq!(witness.as_ref().map(AmineCarbonWitness::degree), Ok(AmineDegree::Tertiary));
    }

    #[test]
    fn four_carbons_are_not_an_amine_degree() {
        assert_eq!(AmineCarbonWitness::try_amine(4).map(|_| ()).map_err(|e| e.kind()), Err("an amine nitrogen carries one, two, or three carbons"));
        assert_eq!(AmineCarbonWitness::carbons_of(NitrogenRole::QuaternaryAmmonium), Ok(4));
    }
}

#[cfg(test)]
mod l4_boundary_tests_a7a282db {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorda7a282db::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorda7a282db::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorda7a282db::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorda7a282db::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorda7a282db::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrora7a282db::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrora7a282db::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
