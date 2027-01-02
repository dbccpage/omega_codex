//! --- yaml
//! title: lean4_woland
//! file_name: lean4_woland.rs
//! file_location: omega_core/src/omega_engine/omega_engine_lean4_woland.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Type Theory / Lean 4
//! substrate: Rust
//! directive: 🍋 (no local builds on this machine)
//! lambda: L108
//! tower_address: ascent/lambdas/l108/lean4_woland.rs
//! content_hash: 1db7f00a45f4773f8ed9c4ff1b15c0a21165044d46176e64316eb1f169ebb3f0
//! version: 2
//! ---
//! # Lean4Woland — Gate 5 Formal Verification Compilation Gate
//!
//! Invokes `lake build` on a Lean 4 file and enforces **zero-sorry tolerance**.
//! Any `sorry` tactic remaining in source is an automatic failure — the
//! topological tear equals the sorry count.
//!
//! ## Architecture
//!
//! ```text
//! lean_file.lean
//!     |
//!     +-> Lean4Woland.check()
//!           |
//!           +-> scan source for `sorry` occurrences
//!           +-> invoke `lake build` via std::process::Command
//!           +-> WolandVerdict { passed, sorry_count, error_output }
//!           |
//!           +-> TopologicalObstruction: tear = sorry_count as f64
//! ```
//!
//! ## Relationship to lean4_bridge.rs
//!
//! `lean4_bridge.rs` is a PyO3 bridge for checking individual invariants.
//! `Lean4Woland` is a **gate** — it blocks the pipeline if *any* sorry
//! exists in the compilation unit. Different abstraction, different purpose.

use serde::{Deserialize, Serialize};
use std::path::Path;
use std::process::Command;

use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

// ============================================================
// WolandVerdict
// ============================================================

/// The result of a Lean 4 woland check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SentinelVerdict {
    /// Whether the file compiled cleanly with zero sorrys.
    pub passed: bool,
    /// Number of `sorry` occurrences found in source.
    pub sorry_count: u32,
    /// Error output from `lake build`, if any.
    pub error_output: String,
}

impl SentinelVerdict {
    /// Create a passing verdict (no sorrys, clean build).
    pub fn pass() -> Self {
        Self {
            passed: true,
            sorry_count: 0,
            error_output: String::new(),
        }
    }

    /// Create a failing verdict from sorry count (source scan).
    pub fn sorry_failure(count: u32) -> Self {
        Self {
            passed: false,
            sorry_count: count,
            error_output: format!("{} sorry tactic(s) found in source", count),
        }
    }

    /// Create a failing verdict from build error.
    pub fn build_failure(error: String) -> Self {
        Self {
            passed: false,
            sorry_count: 0,
            error_output: error,
        }
    }
}

// ============================================================
// Lean4Woland
// ============================================================

/// Gate 5 woland: enforces zero-sorry tolerance on Lean 4 files.
///
/// The woland performs two checks:
/// 1. **Source scan**: counts `sorry` occurrences in the Lean source.
///    Any sorry = automatic failure (sorry_count > 0).
/// 2. **Compilation**: invokes `lake build` on the file.
///    Build failure = automatic failure regardless of sorry count.
pub struct Lean4Sentinel;

impl Lean4Sentinel {
    /// Check a Lean 4 file for sorrys and compilation status.
    ///
    /// # Arguments
    ///
    /// * `lean_file` — Path to the `.lean` file to check.
    ///
    /// # Returns
    ///
    /// A `WolandVerdict` indicating pass/fail with details.
    pub fn check(lean_file: &str) -> SentinelVerdict {
        let path = Path::new(lean_file);

        // Phase 1: File existence
        if !path.exists() {
            return SentinelVerdict::build_failure(format!("Lean file not found: {}", lean_file));
        }

        // Phase 2: Source scan for sorry
        let source = match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                return SentinelVerdict::build_failure(format!(
                    "Failed to read {}: {}",
                    lean_file, e
                ));
            }
        };

        let sorry_count = count_sorry_occurrences(&source);
        if sorry_count > 0 {
            return SentinelVerdict::sorry_failure(sorry_count);
        }

        // Phase 3: lake build
        match invoke_lake_build(lean_file) {
            Ok(output) => {
                if output.status.success() {
                    SentinelVerdict::pass()
                } else {
                    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
                    SentinelVerdict::build_failure(format!(
                        "lake build failed (exit {}): {}",
                        output.status.code().unwrap_or(-1),
                        stderr.trim()
                    ))
                }
            }
            Err(e) => SentinelVerdict::build_failure(format!(
                "lake binary not found or failed to execute: {}",
                e
            )),
        }
    }
}

// ============================================================
// TopologicalObstruction impl
// ============================================================

/// Domain state for the Lean 4 woland.
///
/// Wraps a `WolandVerdict` so the woland can participate in the
/// Master Functor pipeline.
pub struct Lean4DomainState {
    pub verdict: SentinelVerdict,
}

impl TopologicalObstruction for Lean4Sentinel {
    type DomainState = Lean4DomainState;

    /// The tear magnitude equals the sorry count.
    /// Any sorry = topological tear (the proof manifold has holes).
    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        if state.verdict.passed {
            0.0
        } else {
            // sorry_count is the primary tear; build failures get tear=1.0
            let sorry_tear = state.verdict.sorry_count as f64;
            if sorry_tear > 0.0 {
                sorry_tear
            } else {
                1.0 // Build failure without sorry = structural tear
            }
        }
    }
}

// ============================================================
// Internal helpers
// ============================================================

/// Count the number of `sorry` tactic occurrences in Lean source.
///
/// Uses simple word-boundary matching to avoid false positives from
/// comments or string literals containing "sorry" as a substring.
fn count_sorry_occurrences(source: &str) -> u32 {
    let mut count = 0u32;
    for line in source.lines() {
        let trimmed = line.trim();
        // Skip comments
        if trimmed.starts_with("--") {
            continue;
        }
        // Count all occurrences of `sorry` or `admit` as standalone tokens
        // (preceded by whitespace/start and followed by whitespace/end/punctuation)
        let bytes = trimmed.as_bytes();
        let targets = [b"sorry".as_slice(), b"admit".as_slice()];

        for &target in &targets {
            let mut i = 0;
            while i + target.len() <= bytes.len() {
                if &bytes[i..i + target.len()] == target {
                    // Check word boundary before
                    let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
                    // Check word boundary after
                    let after_idx = i + target.len();
                    let after_ok =
                        after_idx >= bytes.len() || !bytes[after_idx].is_ascii_alphanumeric();
                    if before_ok && after_ok {
                        count += 1;
                    }
                    i += target.len();
                } else {
                    i += 1;
                }
            }
        }
    }
    count
}

/// Invoke `lake build` on the given Lean file.
fn invoke_lake_build(lean_file: &str) -> std::io::Result<std::process::Output> {
    Command::new("lake").arg("build").arg(lean_file).output()
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- WolandVerdict construction ---

    #[test]
    fn pass_verdict_has_zero_sorrys() {
        let v = SentinelVerdict::pass();
        assert!(v.passed);
        assert_eq!(v.sorry_count, 0);
        assert!(v.error_output.is_empty());
    }

    #[test]
    fn sorry_failure_captures_count() {
        let v = SentinelVerdict::sorry_failure(3);
        assert!(!v.passed);
        assert_eq!(v.sorry_count, 3);
        assert!(v.error_output.contains("3"));
    }

    #[test]
    fn build_failure_captures_error() {
        let v = SentinelVerdict::build_failure("segfault".to_string());
        assert!(!v.passed);
        assert_eq!(v.sorry_count, 0);
        assert!(v.error_output.contains("segfault"));
    }

    // --- count_sorry_occurrences ---

    #[test]
    fn clean_file_has_no_sorrys() {
        let source = r#"
theorem myproof : 1 + 1 = 2 := by
  decide
"#;
        assert_eq!(count_sorry_occurrences(source), 0);
    }

    #[test]
    fn file_with_two_sorrys() {
        let source = r#"
theorem a : True := by
  sorry
theorem b : False := by
  sorry
"#;
        assert_eq!(count_sorry_occurrences(source), 2);
    }

    #[test]
    fn sorry_in_comment_ignored() {
        let source = r#"
-- This uses sorry for testing
theorem a : True := by
  decide
"#;
        assert_eq!(count_sorry_occurrences(source), 0);
    }

    #[test]
    fn sorry_as_substring_not_counted() {
        let source = r#"
def sorrynotsorry := 42
"#;
        // "sorrynotsorry" should NOT match — word boundary check
        assert_eq!(count_sorry_occurrences(source), 0);
    }

    // --- TopologicalObstruction ---

    #[test]
    fn clean_verdict_has_zero_tear() {
        let sentinel = Lean4Sentinel;
        let state = Lean4DomainState {
            verdict: SentinelVerdict::pass(),
        };
        assert_eq!(sentinel.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn sorry_count_equals_tear() {
        let sentinel = Lean4Sentinel;
        let state = Lean4DomainState {
            verdict: SentinelVerdict::sorry_failure(2),
        };
        assert_eq!(sentinel.evaluate_obstruction(&state), 2.0);
    }

    #[test]
    fn build_failure_produces_unit_tear() {
        let sentinel = Lean4Sentinel;
        let state = Lean4DomainState {
            verdict: SentinelVerdict::build_failure("error".to_string()),
        };
        assert_eq!(sentinel.evaluate_obstruction(&state), 1.0);
    }

    // --- Serialization ---

    #[test]
    fn verdict_serialization_roundtrip() {
        let v = SentinelVerdict::sorry_failure(5);
        let json = serde_json::to_string(&v).unwrap();
        let back: SentinelVerdict = serde_json::from_str(&json).unwrap();
        assert_eq!(back.sorry_count, 5);
        assert!(!back.passed);
    }

    // --- Lean4Woland.check with missing file ---

    #[test]
    fn check_missing_file_returns_build_failure() {
        let verdict = Lean4Sentinel::check("/nonexistent/path/to/foo.lean");
        assert!(!verdict.passed);
        assert!(verdict.error_output.contains("not found"));
    }
}
