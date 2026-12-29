//! Registry of the 22 canonical chapters and dispatch by chapter number.
//!
//! Port of `code/python/src/wdp/canonical_chapters.py` (reconstructed from the Python).
//! The `lean` field records the Lean module name the Python registry listed; this
//! port does not check that the module exists or corresponds to the chapter. The
//! `module` field names the Rust module. Python refused float and bool chapter numbers
//! at run time; here the argument is an integer.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::chapters::ch22_synthesis_calculus::CHAPTERS_1_TO_21;
use super::chapters::{evaluate_ch22, ChapterReport};
use super::core_types::{Outcome, RefusalCode, Refused};

/// One registry entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChapterEntry {
    pub number: u32,
    pub title: &'static str,
    pub module: &'static str,
    pub lean: &'static str,
}

const fn e(number: u32, title: &'static str, module: &'static str, lean: &'static str) -> ChapterEntry {
    ChapterEntry { number, title, module, lean }
}

pub const CANONICAL_CHAPTER_REGISTRY: [ChapterEntry; 22] = [
    e(1, "The admitted cut", "wdp::chapters::ch01_admitted_cut", "WitnessedDifference.PointedRelation"),
    e(2, "Residuals and the typed witness taxonomy", "wdp::chapters::ch02_residuals_witness", "WitnessedDifference.Difference"),
    e(3, "Symmetry, nonselection, and the price of retention", "wdp::chapters::ch03_symmetry_retention", "WitnessedDifference.Symmetry"),
    e(4, "Finite cochains, quotients, and certificates", "wdp::chapters::ch04_cochains_quotients", "WitnessedDifference.Boundaries"),
    e(5, "Optional quantum-capable carriers", "wdp::chapters::ch05_quantum_carriers", "WitnessedDifference.Boundaries"),
    e(6, "Recurrence, succession, and constitutive order", "wdp::chapters::ch06_succession_order", "WitnessedDifference.Succession"),
    e(7, "Duration, exactness, periods, and clocks", "wdp::chapters::ch07_duration_clocks", "WitnessedDifference.History"),
    e(8, "Multiplicity, additive weight, and finite probability", "wdp::chapters::ch08_multiplicity_weight", "WitnessedDifference.Probability"),
    e(9, "Probability scope fences", "wdp::chapters::ch09_probability_fences", "WitnessedDifference.Probability"),
    e(10, "A layered observer architecture", "wdp::chapters::ch10_layered_observer", "WitnessedDifference.ObserverResolution"),
    e(11, "Intersubjective presentation, descent, and redundancy", "wdp::chapters::ch11_intersubjective_descent", "WitnessedDifference.FiniteRouting"),
    e(12, "The observation ladder", "wdp::chapters::ch12_observation_ladder", "WitnessedDifference.Observer"),
    e(13, "Measurement as a typed extension of observation", "wdp::chapters::ch13_measurement_extension", "WitnessedDifference.Measurement"),
    e(14, "Self-reference and the awareness boundary", "wdp::chapters::ch14_self_reference", "WitnessedDifference.SelfReferenceBridges"),
    e(15, "Authority is a separate layer", "wdp::chapters::ch15_authority_isolation", "WitnessedDifference.PolicyObserverAdapter"),
    e(16, "Spatial/history diagnostics and curved-complex fork", "wdp::chapters::ch16_spatial_curvature", "WitnessedDifference.Descent"),
    e(17, "Finite weighted histories", "wdp::chapters::ch17_weighted_histories", "WitnessedDifference.SemiringCoarseGraining"),
    e(18, "Quantum reconstruction as an audit", "wdp::chapters::ch18_quantum_audit", "WitnessedDifference.ReconstructionClassification"),
    e(19, "The unpaid quantum interfaces", "wdp::chapters::ch19_unpaid_interfaces", "WitnessedDifference.PacketAdapter"),
    e(20, "Relative completeness for observer-indexed presentations", "wdp::chapters::ch20_relative_completeness", "WitnessedDifference.FaithfulRepresentation"),
    e(21, "Falsifiers, nonclaims, and open obligations", "wdp::chapters::ch21_open_obligations", "WitnessedDifference.FoundationalBridges"),
    e(22, "Synthesis: what the finite calculus establishes", "wdp::chapters::ch22_synthesis_calculus", "WitnessedDifference.FiniteDerivations"),
];

/// The evaluator of chapter `n`, if 1 <= n <= 22.
pub fn chapter_evaluator(n: i64) -> Option<fn() -> Outcome<ChapterReport>> {
    if n == 22 {
        return Some(evaluate_ch22);
    }
    CHAPTERS_1_TO_21
        .iter()
        .find(|(k, _)| i64::from(*k) == n)
        .map(|(_, f)| *f)
}

/// Evaluates chapter `n`; refuses `SCOPE_VIOLATION` outside 1..=22.
pub fn evaluate_canonical_chapter(n: i64) -> Outcome<ChapterReport> {
    match chapter_evaluator(n) {
        Some(f) => f(),
        None => Err(Refused::new(
            RefusalCode::ScopeViolation,
            format!("Chapter {n} out of canonical range [1, 22]"),
        )),
    }
}

/// Evaluates all 22 chapters, stopping at the first refusal.
pub fn evaluate_all_canonical_chapters() -> Outcome<BTreeMap<u32, ChapterReport>> {
    let mut out = BTreeMap::new();
    for entry in CANONICAL_CHAPTER_REGISTRY {
        let r = evaluate_canonical_chapter(i64::from(entry.number)).map_err(|e| {
            Refused::new(
                e.code,
                format!("Canonical Chapter {} evaluation refused: {}", entry.number, e.message),
            )
        })?;
        out.insert(entry.number, r);
    }
    Ok(out)
}
