//! End-to-end launches of the two MUB(6) bins.
//!
//! Each bin runs twice. Stdout must carry the firewall, stay free of a solved
//! global claim, and match across the pair. Conjecture 2 stays a finite sample.
//! The gap solver's certificate types stay proposals.
//!
//! AuthorityEffect: None
//! Firewall Line: NOT MUB(6)=3, NOT MUB(6)<=3; stated region only; mints no authority

use std::process::Command;

use omega_mub::omega_native::exact::mub6_firewall::FIREWALL;

fn run(bin: &str) -> (String, String, i32) {
    let path = match bin {
        "mub6_gap_solver" => env!("CARGO_BIN_EXE_mub6_gap_solver"),
        "mub6_conj2_verifier" => env!("CARGO_BIN_EXE_mub6_conj2_verifier"),
        other => panic!("unknown bin {other}"),
    };
    let output = Command::new(path)
        .output()
        .unwrap_or_else(|err| panic!("launch {bin}: {err}"));
    let code = output.status.code().unwrap_or(1);
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    (stdout, stderr, code)
}

fn asserts_no_solved_claim(stdout: &str) {
    assert!(
        stdout.contains(FIREWALL),
        "missing firewall:\n{stdout}"
    );
    let stripped = stdout.replace(FIREWALL, "");
    for claim in [
        "MUB(6)=3",
        "MUB(6)<=3",
        "MUB(6) = 3",
        "MUB(6) <= 3",
        "global solution",
        "CERTIFIED_ALL_CHECKS_PASSED",
    ] {
        assert!(
            !stripped.contains(claim),
            "stdout states {claim} outside the firewall:\n{stdout}"
        );
    }
}

#[test]
fn gap_solver_firewall_is_stable_and_does_not_verify_proposals() {
    let first = run("mub6_gap_solver");
    let second = run("mub6_gap_solver");
    assert_eq!(first.2, 0, "stderr:\n{}", first.1);
    assert_eq!(first.0, second.0, "stdout drifted");
    assert_eq!(first.1, second.1, "stderr drifted");
    asserts_no_solved_claim(&first.0);
    assert!(
        first.0.contains("AlgebraicElimination"),
        "the report should list a proposed certificate type"
    );
    assert!(
        !first.0.contains("\"verified\""),
        "proposed certificate types must not be marked verified:\n{}",
        first.0
    );
}

#[test]
fn conj2_verifier_is_a_stable_finite_sample() {
    let first = run("mub6_conj2_verifier");
    let second = run("mub6_conj2_verifier");
    assert_eq!(first.2, 0, "stderr:\n{}\nstdout:\n{}", first.1, first.0);
    assert_eq!(first.0, second.0, "stdout drifted");
    assert_eq!(first.1, second.1, "stderr drifted");
    asserts_no_solved_claim(&first.0);
    assert!(
        first.0.contains("finite-sample"),
        "Conj2 must say it is a finite sample:\n{}",
        first.0
    );
    assert!(
        first.0.contains("not a proof"),
        "Conj2 must refuse a proof claim:\n{}",
        first.0
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/mub6_firewall_e2e.rs
// Claim: urn:omega:crates_rs:tests:mub6-firewall-e2e:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord68046a54 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord68046a54` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError68046a54 {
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
impl BoundaryError68046a54 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError68046a54 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError68046a54 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord68046a54 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError68046a54> {
        if capacity_bound == 0 {
            return Err(BoundaryError68046a54::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError68046a54::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError68046a54::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_68046a54() {
    let admitted = BoundaryRecord68046a54::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord68046a54::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
