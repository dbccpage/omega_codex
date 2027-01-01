//! --- yaml
//! title: k1_invariant
//! file_name: k1_invariant.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/k1_invariant.rs
//! status: Coal
//! invariance_level: Tier 5
//! lambda: L029
//! tower_address: ascent/lambdas/l029/k1_invariant.rs
//! content_hash: f58b4a62ff515ec0f161b4491e8a78291b340fac25c835b7a2a066944d8bf7d4
//! version: 1
//! ---
//!
//! KERNEL-1: Invariant Extraction (The Noether Engine).
//!
//! # ⚠ MISPLACED MODULE — This is Meta-04 (Problem Formalizer), NOT a Lambda.
//! # ======================================================================
//! # This module takes raw text (&str) and extracts invariants via regex.
//! # Meta Test: Its input is descriptions of systems/lambdas. It OBSERVES
//! # and CLASSIFIES code/problem descriptions to extract "what must not change".
//! # TARGET META: Meta-04 (Problem Formalizer / Hilbert) — "8-dim field
//! # encoding + difficulty estimation". Invariant extraction IS formalization.
//! # Flagged by audit 2026-03-16.
//! # ======================================================================
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/k1_invariant.py`.
//! Extracts "What Must Not Change" from text via regex heuristics.
//!
//! Types: Invariant, InvariantSet.
//! Functions: extract_invariants.

use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Invariant {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub description: String,
    #[pyo3(get)]
    pub strength: f64,
}

#[pymethods]
impl Invariant {
    #[new]
    #[pyo3(signature = (name, description, strength=1.0))]
    fn py_new(name: String, description: String, strength: f64) -> Self {
        Self {
            name,
            description,
            strength,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "Invariant(name='{}', strength={:.1})",
            self.name, self.strength
        )
    }
}

// ---------------------------------------------------------------------------
// Core logic
// ---------------------------------------------------------------------------

/// Extract invariants from text using regex heuristics.
///
/// Heuristic 1: "must be/have/not/conserve/preserve/handle X"
/// Heuristic 2: "invariant: X"
/// Heuristic 3: "fixed point: X" or "fixed X"
pub fn extract_invariants(text: &str) -> Vec<Invariant> {
    let mut results = Vec::new();

    // Heuristic 1: Explicit "Must" constraints
    let re_must = Regex::new(r"(?i)must (?:be|have|not|conserve|preserve|handle) ([^.,\n]+)")
        .expect("valid regex");
    for cap in re_must.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Constraint: {matched}"),
                    description: format!("The system must {matched}"),
                    strength: 1.0,
                });
            }
        }
    }

    // Heuristic 2: "Invariant" keyword
    let re_inv = Regex::new(r"(?i)\binvariant\b:?\s*([^.,\n]+)").expect("valid regex");
    for cap in re_inv.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Explicit: {matched}"),
                    description: matched.to_string(),
                    strength: 1.0,
                });
            }
        }
    }

    // Heuristic 3: "Fixed" keyword
    let re_fixed =
        Regex::new(r"(?i)fixed(?:\s+point)?(?:\s*:\s*)?([^.,\n]+)").expect("valid regex");
    for cap in re_fixed.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Fixed Point: {matched}"),
                    description: format!("{matched} remains fixed under transformation."),
                    strength: 1.0,
                });
            }
        }
    }

    results
}

// ---------------------------------------------------------------------------
// PyO3 function wrapper
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "extract_invariants")]
pub fn py_extract_invariants(text: &str) -> Vec<Invariant> {
    extract_invariants(text)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Invariant>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_extract_invariants, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_must_constraints() {
        let text = "The system must preserve ordering. It must handle errors gracefully.";
        let invs = extract_invariants(text);
        assert_eq!(invs.len(), 2);
        assert!(invs[0].name.contains("Constraint:"));
        assert!(invs[0].name.contains("ordering"));
        assert!(invs[1].name.contains("errors gracefully"));
    }

    #[test]
    fn extracts_invariant_keyword() {
        let text = "Invariant: monotonicity of the sequence";
        let invs = extract_invariants(text);
        assert!(invs.iter().any(|i| i.name.contains("Explicit:")));
    }

    #[test]
    fn extracts_fixed_point() {
        let text = "Fixed Point: the identity element";
        let invs = extract_invariants(text);
        assert!(invs.iter().any(|i| i.name.contains("Fixed Point:")));
    }

    #[test]
    fn empty_text_returns_empty() {
        assert!(extract_invariants("").is_empty());
    }

    #[test]
    fn no_matches_returns_empty() {
        assert!(extract_invariants("This is ordinary text with no patterns.").is_empty());
    }
}
