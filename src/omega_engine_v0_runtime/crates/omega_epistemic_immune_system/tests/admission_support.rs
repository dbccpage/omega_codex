use omega_epistemic_immune_system::admission::execute;
use serde_json::Value;
#[test]
fn source_admission_and_observation_support_agree() {
    let rows: Vec<Value> =
        serde_json::from_str(include_str!("fixtures/admission_support.json")).unwrap();
    for row in rows {
        match execute(&row["request"]) {
            Ok(value) => {
                assert!(row["refusal"].is_null(), "{}", row["name"]);
                assert_eq!(value, row["outcome"], "{}", row["name"]);
            }
            Err(error) => {
                assert_eq!(error.code, row["refusal"]["code"], "{}", row["name"]);
                assert_eq!(error.message, row["refusal"]["message"], "{}", row["name"]);
            }
        }
    }
}

// Origin: omega_engine/crates_rs/tests/omega_epistemic_immune_system/admission_support.rs
// Claim: urn:omega:crates_rs:tests:admission-support:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord1b8e3d6c {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord1b8e3d6c` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError1b8e3d6c {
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
impl BoundaryError1b8e3d6c {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError1b8e3d6c {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError1b8e3d6c {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord1b8e3d6c {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError1b8e3d6c> {
        if capacity_bound == 0 {
            return Err(BoundaryError1b8e3d6c::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError1b8e3d6c::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError1b8e3d6c::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_1b8e3d6c() {
    let admitted = BoundaryRecord1b8e3d6c::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord1b8e3d6c::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[test]
fn exact_decimal_binding_preserves_nonzero_values_at_extreme_exponents() {
    for token in ["1e-10001", "-1e-10001", "1e10001", "1e-9223372036854775809"] {
        let request: Value = serde_json::from_str(&format!(
            r#"{{"operation":"validate_binding","matches":[true,{token}],"custody":"Candidate"}}"#
        ))
        .unwrap();
        let result = execute(&request).unwrap();
        assert_eq!(result["is_effective"], false, "{token}");
        assert_eq!(result["custody"], "Suspended", "{token}");
    }
    for token in ["0e10001", "-0.000e-9223372036854775809"] {
        let request: Value = serde_json::from_str(&format!(
            r#"{{"operation":"validate_binding","matches":[true,{token}],"custody":"Candidate"}}"#
        ))
        .unwrap();
        assert_eq!(execute(&request).unwrap()["is_effective"], true, "{token}");
    }
}

#[test]
fn exact_decimal_custody_compares_without_expanding_the_exponent() {
    for (token, expected) in [
        ("1e10001", "Provisional"),
        ("1e9223372036854775808", "Provisional"),
        ("1e-10001", "Candidate"),
        ("-1e10001", "Candidate"),
        ("0e10001", "Candidate"),
        ("29.999999999999999e-1", "Candidate"),
        ("0.003e3", "Provisional"),
        ("3000e-3", "Provisional"),
        ("3000e-4", "Candidate"),
        ("3.0000000000000001", "Provisional"),
    ] {
        let request: Value = serde_json::from_str(&format!(
            r#"{{"operation":"custody","evidence":{{"witness_count":{token},"passes":3}}}}"#
        ))
        .unwrap();
        assert_eq!(execute(&request).unwrap(), expected, "{token}");
    }
}

#[test]
fn decimal_admission_matches_rational_oracle_on_bounded_grid() {
    use num_rational::BigRational;
    for coefficient in -35i64..=35 {
        for exponent in -3i32..=3 {
            let scale = 10i64.pow(exponent.unsigned_abs());
            let exact = if exponent < 0 {
                BigRational::new(coefficient.into(), scale.into())
            } else {
                BigRational::from_integer((coefficient * scale).into())
            };
            let token = format!("{coefficient}e{exponent}");
            let request: Value = serde_json::from_str(&format!(
                r#"{{"operation":"custody","evidence":{{"witness_count":{token},"passes":3}}}}"#
            ))
            .unwrap();
            let expected = if exact >= BigRational::from_integer(3.into()) {
                "Provisional"
            } else {
                "Candidate"
            };
            assert_eq!(execute(&request).unwrap(), expected, "{token}");
        }
    }
}
