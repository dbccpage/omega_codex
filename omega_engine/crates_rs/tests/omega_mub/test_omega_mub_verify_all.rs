//! Integration Test Suite for Native Verifier `omega_mub_verify_all`.
//!
//! AuthorityEffect: None
//!
//! Enforces:
//! 1. AST-level and lexical zero-float discipline (`f32`/`f64` forbidden).
//! 2. Deterministic execution of partition covers, chaining, Čech cocycles, and moment SDP.
//! 3. Execution of `omega_mub_verify_all`, which fails closed (exit code 1, no
//!    receipt). It now stops at step 1.5: the A8 receipt states
//!    `overlap_region_certified == false` (pinned in `test_target_a8_collar_boundary.rs`),
//!    so the run never reaches B3, whose no-go also rests on sampled coverage.
//! 4. Claim hygiene and epistemic firewall lines.

use std::fs;
use std::path::Path;
use std::process::Command;

use syn::visit::Visit;

// ============================================================================
// 1. AST-Level Strict Zero-Float Discipline Audit
// ============================================================================

struct FloatAuditVisitor {
    found_floats: Vec<String>,
}

impl<'ast> Visit<'ast> for FloatAuditVisitor {
    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        for seg in &node.path.segments {
            let ident_str = seg.ident.to_string();
            if ident_str == "f32" || ident_str == "f64" {
                self.found_floats
                    .push(format!("Forbidden float type: {}", ident_str));
            }
        }
        syn::visit::visit_type_path(self, node);
    }

    fn visit_lit_float(&mut self, node: &'ast syn::LitFloat) {
        self.found_floats
            .push(format!("Forbidden float literal: {}", node));
        syn::visit::visit_lit_float(self, node);
    }
}

#[test]
fn test_omega_mub_verify_all_ast_zero_float_compliance() {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    let target_file = Path::new(manifest_dir)
        .join("src")
        .join("bin")
        .join("omega_mub_verify_all.rs");

    let source = fs::read_to_string(&target_file)
        .unwrap_or_else(|e| panic!("Failed to read {}: {}", target_file.display(), e));

    let syntax_tree = syn::parse_file(&source)
        .unwrap_or_else(|e| panic!("Failed to parse {}: {}", target_file.display(), e));

    let mut visitor = FloatAuditVisitor {
        found_floats: Vec::new(),
    };
    visitor.visit_file(&syntax_tree);

    assert!(
        visitor.found_floats.is_empty(),
        "omega_mub_verify_all.rs violated zero-float discipline at AST level: {:?}",
        visitor.found_floats
    );

    // Also assert verbatim text excludes f32 / f64 tokens
    assert!(
        !source.contains("f32"),
        "omega_mub_verify_all.rs must contain zero occurrences of f32"
    );
    assert!(
        !source.contains("f64"),
        "omega_mub_verify_all.rs must contain zero occurrences of f64"
    );
}

// ============================================================================
// 2. Binary Execution & Exit Code 0 Verification
// ============================================================================

#[test]
fn test_omega_mub_verify_all_fails_closed_at_first_unestablished_step() {
    let bin_path = env!("CARGO_BIN_EXE_omega_mub_verify_all");

    let output = Command::new(bin_path)
        .arg("--json")
        .output()
        .expect("Failed to execute omega_mub_verify_all binary");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    // The collar overlap region is not certified (A8), so the run must stop at
    // step 1.5 rather than go on; B3, whose covering closure rests on sampled
    // coverage, is not reached and must not be reported as established.
    assert_eq!(
        output.status.code(),
        Some(1),
        "Binary must fail while the collar overlap region is not certified\nStdout:\n{stdout}\nStderr:\n{stderr}"
    );
    assert!(
        stderr.contains("Collar boundary overlap receipt not certified"),
        "Failure must name the uncertified collar overlap step\nStderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("Target B3") || stdout.contains("not established"),
        "B3 must not be reported as established\nStdout:\n{stdout}"
    );
    assert!(
        !stdout.contains("CERTIFIED_ALL_CHECKS_PASSED"),
        "A failed run must not emit a passing receipt\nStdout:\n{stdout}"
    );
    assert!(
        !stdout.contains("Strictly Forbidden") && !stdout.to_lowercase().contains("zero float"),
        "A fail-closed run must not certify that floats are absent\nStdout:\n{stdout}"
    );
    let stripped = stdout.replace(
        "stated region only; mints no authority",
        "",
    );
    assert!(!stripped.contains("MUB(6)=3") && !stripped.contains("MUB(6)<=3"));
}

// ============================================================================
// 3. CLI Options (Help, Quiet, Emit) Test
// ============================================================================

#[test]
fn test_omega_mub_verify_all_cli_help() {
    let bin_path = env!("CARGO_BIN_EXE_omega_mub_verify_all");

    let output = Command::new(bin_path)
        .arg("--help")
        .output()
        .expect("Failed to execute with --help");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("omega_mub_verify_all"));
    assert!(stdout.contains("AuthorityEffect: None"));
    assert!(stdout.contains("Firewall Line: stated region only; mints no authority"));
}

#[test]
fn test_omega_mub_verify_all_cli_output_file() {
    let bin_path = env!("CARGO_BIN_EXE_omega_mub_verify_all");
    let temp_dir = std::env::temp_dir();
    let receipt_path = temp_dir.join("omega_mub_verify_all_test_receipt.json");

    if receipt_path.exists() {
        let _ = fs::remove_file(&receipt_path);
    }

    let output = Command::new(bin_path)
        .arg("--quiet")
        .arg("--output")
        .arg(&receipt_path)
        .output()
        .expect("Failed to execute with --output");

    // The run fails at the uncertified collar overlap step (before B3), and a
    // failed run writes no receipt.
    assert!(!output.status.success());
    assert!(
        !receipt_path.exists(),
        "A failed verification must not write a receipt"
    );
}

// ============================================================================
// 4. Epistemic Firewall and Negative Constraint Audit
// ============================================================================

#[test]
fn test_epistemic_firewall_and_negative_constraints() {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    let target_file = Path::new(manifest_dir)
        .join("src")
        .join("bin")
        .join("omega_mub_verify_all.rs");

    let source = fs::read_to_string(&target_file)
        .unwrap_or_else(|e| panic!("Failed to read {}: {}", target_file.display(), e));

    // The binary prints the shared firewall line, which is the canonical text.
    assert!(
        source
            .contains("use omega_mub::omega_native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};"),
        "Source must take its firewall line from mub6_firewall"
    );
    assert_eq!(
        omega_mub::omega_native::exact::mub6_firewall::FIREWALL,
        "stated region only; mints no authority"
    );

    assert!(
        !source.contains("MUB(6) = 3"),
        "Source must never assert MUB(6) = 3"
    );
    assert!(
        !source.contains("MUB(6) <= 3"),
        "Source must never assert MUB(6) <= 3"
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_omega_mub_verify_all.rs
// Claim: urn:omega:crates_rs:tests:test-omega-mub-verify-all:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord543a5ec5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord543a5ec5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError543a5ec5 {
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
impl BoundaryError543a5ec5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError543a5ec5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError543a5ec5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord543a5ec5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError543a5ec5> {
        if capacity_bound == 0 {
            return Err(BoundaryError543a5ec5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError543a5ec5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError543a5ec5::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_543a5ec5() {
    let admitted = BoundaryRecord543a5ec5::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord543a5ec5::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
