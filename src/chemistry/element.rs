//! Elements used by the defined formulas.
//!
//! Mass numbers are the principal isotope, as integers. A measured dalton mass is not an integer and is not stored.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_db3eea38;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_db3eea38<T> = std::result::Result<T, BoundaryError_db3eea38>;

/// Element in a defined formula.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Element {
    /// Hydrogen.
    H,
    /// Carbon.
    C,
    /// Nitrogen.
    N,
    /// Oxygen.
    O,
    /// Sulfur.
    S,
}

impl Element {
    /// Elements this crate assigns counts for.
    pub const ALL: [Element; 5] = [Self::H, Self::C, Self::N, Self::O, Self::S];

    /// Atomic number.
    pub const fn atomic_number(self) -> u8 {
        match self {
            Self::H => 1,
            Self::C => 6,
            Self::N => 7,
            Self::O => 8,
            Self::S => 16,
        }
    }

    /// Mass number of the principal isotope. Not a standard atomic weight.
    pub const fn nominal_mass_number(self) -> u32 {
        match self {
            Self::H => 1,
            Self::C => 12,
            Self::N => 14,
            Self::O => 16,
            Self::S => 32,
        }
    }

    /// Hill-system symbol.
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::H => "H",
            Self::C => "C",
            Self::N => "N",
            Self::O => "O",
            Self::S => "S",
        }
    }

    /// Carbon, then hydrogen, then the remaining symbols in alphabetical order.
    pub const fn hill_rank(self) -> u8 {
        match self {
            Self::C => 0,
            Self::H => 1,
            Self::N => 2,
            Self::O => 3,
            Self::S => 4,
        }
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn principal_isotope_mass_numbers_are_integers() {
        assert_eq!(Element::H.atomic_number(), 1);
        assert_eq!(Element::H.nominal_mass_number(), 1);
        assert_eq!(Element::C.nominal_mass_number(), 12);
        assert_eq!(Element::N.nominal_mass_number(), 14);
        assert_eq!(Element::O.nominal_mass_number(), 16);
        assert_eq!(Element::S.nominal_mass_number(), 32);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElementTableError {
    MassBelowAtomic { symbol: &'static str, z: u8, a: u32 },
    HillRank { rank: u8 },
    AtomicSum { sum: u32 },
}

// Origin: code/rust/src/sciences/chemistry/src/element.rs
// Claim: urn:omega:crates_rs:omega-chemistry:element:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ElementTableError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ElementTableError {}

/// Principal-isotope table law: A ≥ Z, Hill ranks are a bijection on 0..4,
/// and the atomic numbers sum to 1+6+7+8+16.
pub fn element_table_witness() -> Result<(), ElementTableError> {
    let mut seen = [false; 5];
    let mut z_sum = 0u32;
    for element in Element::ALL {
        let z = element.atomic_number();
        let a = element.nominal_mass_number();
        if u32::from(z) > a {
            return Err(ElementTableError::MassBelowAtomic {
                symbol: element.symbol(),
                z,
                a,
            });
        }
        z_sum = z_sum
            .checked_add(u32::from(z))
            .ok_or(ElementTableError::AtomicSum { sum: u32::MAX })?;
        let rank = element.hill_rank();
        let slot = match seen.get_mut(usize::from(rank)) {
            Some(slot) => slot,
            None => return Err(ElementTableError::HillRank { rank }),
        };
        if *slot {
            return Err(ElementTableError::HillRank { rank });
        }
        *slot = true;
    }
    if seen.iter().any(|occupied| !*occupied) {
        return Err(ElementTableError::HillRank { rank: 0 });
    }
    if z_sum != 38 {
        return Err(ElementTableError::AtomicSum { sum: z_sum });
    }
    Ok(())
}

#[cfg(test)]
mod element_table_witness_tests {
    use super::*;

    #[test]
    fn hill_order_and_atomic_sum_hold() {
        assert_eq!(element_table_witness(), Ok(()));
    }
}
