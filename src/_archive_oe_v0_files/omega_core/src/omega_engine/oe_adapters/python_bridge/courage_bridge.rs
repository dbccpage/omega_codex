//! --- yaml
//! title: courage_bridge
//! file_name: courage_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/courage_bridge.rs
//! status: Coal
//! invariance_level: Tier 9 (Biological Physics)
//! logic_system: Subobject Classifier (Omega) with Sheaf Coherence
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.courage_bridge
//! version: 1
//! ---
//!
//! # Courage Solve Bridge
//!
//! Central PyO3 bridge for `courage/application/solve.py`.
//! Moves all pure computation from Python into Rust, leaving Python
//! as a thin adapter for: file I/O display, LLM API calls, and
//! narrative markdown assembly.
//!
//! ## Functions (11 + 1 orchestrator)
//!
//! | Function | Replaces |
//! |----------|----------|
//! | `courage_load_antibodies` | `_load_antibodies` |
//! | `courage_format_immune_block` | `_format_antibodies_for_llm` |
//! | `courage_format_immune_narrative` | `_format_antibodies_for_nar` |
//! | `courage_build_sign_field` | SHA256 hack |
//! | `courage_ablation_study` | inline eigenvalue classification |
//! | `courage_rotation_hint` | inline rotation hint |
//! | `courage_hamiltonian_antibodies` | inline antibody synthesis |
//! | `courage_consecration_gate` | inline consecration gate |
//! | `courage_torsion_ratio` | inline torsion ratio |
//! | `courage_motif_mining` | inline motif mining |
//! | `courage_static_analysis` | Margarita sandbox |
//! | `courage_full_pipeline` | unified orchestrator |

use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::io::{BufRead, BufReader};
use std::sync::LazyLock;

use crate::ascent::algebra::lambdas::l108::antibody_system::classify_failure;

// ============================================================================
// Static data
// ============================================================================

/// Concept angles for orthonormal rotation hints (28 entries).
static CONCEPT_ANGLES: &[&str] = &[
    "modular decomposition",
    "type-level invariants",
    "algebraic encoding",
    "continuation-passing",
    "free monad patterns",
    "phantom type witnessing",
    "lens/optic composition",
    "natural transformation",
    "Yoneda embedding",
    "profunctor optics",
    "categorical semantics",
    "initial algebra recursion",
    "coinductive corecursion",
    "dependent type simulation",
    "GAT patterns",
    "session types",
    "effect system encoding",
    "linear resource tracking",
    "refinement types",
    "proof-carrying code",
    "parametric polymorphism",
    "higher-kinded type simulation",
    "trait coherence",
    "associated type families",
    "existential type hiding",
    "rank-2 polymorphism",
    "defunctionalization",
    "church encoding",
];

/// Python-side ANTIBODY_MAP structure (mirrors solve.py's dict).
/// Maps category → {type, compact, verbose}.
static PY_ANTIBODY_MAP: LazyLock<
    HashMap<&'static str, (&'static str, &'static str, &'static str)>,
> = LazyLock::new(|| {
    let mut m = HashMap::new();
    // (type, compact, verbose)
    m.insert(
        "typeclass_synthesis_failure",
        (
            "enforce",
            "named_instances_only",
            "named instances only (haveI/letI), never anonymous typeclass binders in \u{2203}",
        ),
    );
    m.insert(
        "elaboration_error",
        (
            "enforce",
            "inferrable_implicits",
            "all implicits must be inferrable; use @ for explicit application",
        ),
    );
    m.insert(
        "incomplete_proof",
        (
            "suppress",
            "incomplete_proof",
            "complete proof required, never use sorry",
        ),
    );
    m.insert(
        "mathematical_inaccuracy",
        (
            "enforce",
            "boundary_derivatives",
            "use HasFDerivWithinAt at boundaries, right-derivative at t=0 for semigroups",
        ),
    );
    m.insert("missing_import", ("enforce", "all_imports", "include all imports; manifolds need Mathlib.Geometry.Manifold.SmoothManifoldWithCorners"));
    m.insert(
        "universe_mismatch",
        (
            "enforce",
            "explicit_universes",
            "explicit universe u v declarations, consistent across all structures",
        ),
    );
    m.insert(
        "missing_proof",
        (
            "suppress",
            "missing_proof",
            "every theorem and lemma must have a proof body",
        ),
    );
    m.insert(
        "dummy_definitions",
        (
            "enforce",
            "real_types_only",
            "no axiomatized shims \u{2014} use real types or build from primitives",
        ),
    );
    m.insert(
        "fragmented_submission",
        (
            "enforce",
            "single_complete_file",
            "output one complete file, no meta-commentary or self-reflection",
        ),
    );
    m.insert(
        "typeclass_resolution_error",
        (
            "enforce",
            "register_instances",
            "register instances with @[instance] or use letI/haveI in proof context",
        ),
    );
    m.insert(
        "trivial_counterexample",
        (
            "enforce",
            "injective_required",
            "\u{03B9} must be Injective (Function.Injective \u{03B9}), never allow zero map",
        ),
    );
    m.insert(
        "sorry_used",
        (
            "suppress",
            "sorry_used",
            "never use sorry \u{2014} provide complete proof terms",
        ),
    );
    m.insert(
        "missing_assumption",
        (
            "enforce",
            "smoothness_hypotheses",
            "include all required smoothness hypotheses (ContDiff \u{211D} n for args)",
        ),
    );
    m.insert(
        "type_error",
        (
            "enforce",
            "def_for_data",
            "use def for data, lemma/theorem for propositions only",
        ),
    );
    m.insert(
        "NO_CODE",
        (
            "suppress",
            "NO_CODE",
            "output must be valid code, no prose or commentary",
        ),
    );
    m.insert(
        "FORMAT_VIOLATION",
        (
            "enforce",
            "single_complete_file",
            "single complete file with imports at top",
        ),
    );
    m.insert(
        "parse_error",
        (
            "suppress",
            "parse_error",
            "output must be syntactically valid",
        ),
    );
    m.insert(
        "compilation_failure",
        (
            "suppress",
            "compilation_failure",
            "output must compile without errors",
        ),
    );
    m.insert(
        "tautological_lemma",
        (
            "suppress",
            "tautological_lemma",
            "no tautological restatements of axioms",
        ),
    );
    m.insert(
        "mathematical_error",
        (
            "suppress",
            "mathematical_error",
            "all mathematics must be correct",
        ),
    );
    m.insert(
        "H^1 semantic detachment",
        (
            "suppress",
            "H1_detachment",
            "maintain semantic coherence (H\u{00B9} = 0)",
        ),
    );
    m.insert(
        "H^2 formal bound violation",
        (
            "suppress",
            "H2_violation",
            "respect formal bounds (H\u{00B2} bounded)",
        ),
    );
    m.insert(
        "false_lemma",
        (
            "suppress",
            "false_lemma",
            "no false lemmas or incorrect claims",
        ),
    );
    m.insert(
        "incomplete_testing",
        (
            "suppress",
            "incomplete_testing",
            "tests must cover edge cases",
        ),
    );
    m.insert(
        "inappropriate_error_handling",
        (
            "enforce",
            "Result_not_panic",
            "use Result<T,E> for error handling, not panic",
        ),
    );
    m.insert(
        "brittle_testing",
        (
            "enforce",
            "epsilon_cmp",
            "use epsilon comparison for f64, not assert_eq!",
        ),
    );
    m.insert(
        "type_anemia",
        (
            "enforce",
            "newtype_pattern",
            "use newtypes for distinct physical quantities",
        ),
    );
    // Rust-side antibody map categories (subset that overlaps)
    m.insert(
        "NumericError",
        (
            "enforce",
            "verify_arithmetic",
            "verify all arithmetic \u{2014} compute Omega*t step by step, check units match",
        ),
    );
    m.insert(
        "UnitMismatch",
        (
            "enforce",
            "si_units",
            "10 MHz = 10e6 Hz, 25 ns = 25e-9 s \u{2014} always convert to SI base units first",
        ),
    );
    m.insert(
        "FormulaMisuse",
        (
            "enforce",
            "formula_check",
            "P(|1>) = sin^2(Omega*t/2) \u{2014} the /2 goes INSIDE the sin argument, not outside",
        ),
    );
    m.insert(
        "IncompleteCode",
        (
            "suppress",
            "complete_code",
            "output must be complete compilable Rust code with fn main() and all implementations",
        ),
    );
    m.insert("SyntaxFailure", ("suppress", "valid_syntax", "output valid Rust \u{2014} use std::f64::consts::PI, proper fn signatures, type annotations"));
    m.insert(
        "LogicalContradiction",
        (
            "enforce",
            "verify_results",
            "if you state a numerical result, verify it matches your formula computation",
        ),
    );
    m.insert(
        "DerivationGap",
        (
            "enforce",
            "show_derivation",
            "show the derivation steps, not just the final formula",
        ),
    );
    m
});

// ============================================================================
// Antibody data structures (serde for JSON interchange)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct AntibodyHint {
    category: String,
    #[serde(rename = "type")]
    ab_type: String,
    compact: String,
    verbose: String,
    frequency: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CompostMeta {
    #[serde(default)]
    failure_categories: Vec<String>,
    #[serde(default)]
    fingerprint: String,
    #[serde(default)]
    composted_at: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct GardenerAntibody {
    category: String,
    #[serde(default = "default_one")]
    frequency: usize,
    #[serde(default = "default_one")]
    severity: usize,
}

fn default_one() -> usize {
    1
}

// ============================================================================
// 1. courage_load_antibodies
// ============================================================================

/// Load antibodies from compost history and gardener JSON files.
///
/// Returns JSON array of antibody objects.
/// At most 10 antibodies returned, prioritized by fingerprint match then frequency.
#[pyfunction]
pub fn courage_load_antibodies(
    compost_dir: &str,
    antibody_dir: &str,
    fingerprint: &str,
) -> PyResult<String> {
    use std::collections::HashSet;
    use std::path::Path;

    let mut category_counts: HashMap<String, usize> = HashMap::new();
    let mut fingerprint_failures: Vec<String> = Vec::new();

    // Scan compost directory for failure frequency
    let compost_path = Path::new(compost_dir);
    if compost_path.is_dir() {
        if let Ok(entries) = std::fs::read_dir(compost_path) {
            for entry in entries.flatten() {
                let path = entry.path();
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if !name.ends_with(".compost.json") {
                    continue;
                }
                let content = match std::fs::read_to_string(&path) {
                    Ok(c) => c,
                    Err(_) => continue,
                };
                let meta: CompostMeta = match serde_json::from_str(&content) {
                    Ok(m) => m,
                    Err(_) => continue,
                };
                for cat in &meta.failure_categories {
                    *category_counts.entry(cat.clone()).or_insert(0) += 1;
                }
                if meta.fingerprint == fingerprint {
                    fingerprint_failures.extend(meta.failure_categories);
                }
            }
        }
    }

    // Load gardener-generated antibody JSON files (for future use / severity weighting)
    let _gardener_abs: HashMap<String, (usize, usize)> = {
        let mut m = HashMap::new();
        let ab_path = Path::new(antibody_dir);
        if ab_path.is_dir() {
            if let Ok(entries) = std::fs::read_dir(ab_path) {
                for entry in entries.flatten() {
                    let path = entry.path();
                    if path.extension().and_then(|e| e.to_str()) != Some("json") {
                        continue;
                    }
                    let content = match std::fs::read_to_string(&path) {
                        Ok(c) => c,
                        Err(_) => continue,
                    };
                    let gab: GardenerAntibody = match serde_json::from_str(&content) {
                        Ok(g) => g,
                        Err(_) => continue,
                    };
                    m.insert(gab.category, (gab.frequency, gab.severity));
                }
            }
        }
        m
    };

    let mut results: Vec<AntibodyHint> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    let make_hint = |cat: &str, freq: usize| -> AntibodyHint {
        if let Some(&(ab_type, compact, verbose)) = PY_ANTIBODY_MAP.get(cat) {
            AntibodyHint {
                category: cat.to_string(),
                ab_type: ab_type.to_string(),
                compact: compact.to_string(),
                verbose: verbose.to_string(),
                frequency: freq,
            }
        } else {
            // Try Rust-side classify_failure for canonical category
            let canonical = classify_failure(cat);
            if let Some(&(ab_type, compact, verbose)) = PY_ANTIBODY_MAP.get(canonical.as_str()) {
                AntibodyHint {
                    category: cat.to_string(),
                    ab_type: ab_type.to_string(),
                    compact: compact.to_string(),
                    verbose: verbose.to_string(),
                    frequency: freq,
                }
            } else {
                AntibodyHint {
                    category: cat.to_string(),
                    ab_type: "suppress".to_string(),
                    compact: cat.replace(' ', "_").replace('^', ""),
                    verbose: format!("avoid {cat}"),
                    frequency: freq,
                }
            }
        }
    };

    // Priority 1: exact-match failures for this fingerprint
    for cat in &fingerprint_failures {
        if !seen.contains(cat) {
            let freq = category_counts.get(cat).copied().unwrap_or(1);
            results.push(make_hint(cat, freq));
            seen.insert(cat.clone());
        }
    }

    // Priority 2: frequent failures (>= 3) across all prompts
    let mut sorted_counts: Vec<(String, usize)> = category_counts.into_iter().collect();
    sorted_counts.sort_by(|a, b| b.1.cmp(&a.1));
    for (cat, count) in &sorted_counts {
        if *count >= 3 && !seen.contains(cat) {
            results.push(make_hint(cat, *count));
            seen.insert(cat.clone());
        }
    }

    results.truncate(10);

    serde_json::to_string(&results)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 2. courage_format_immune_block
// ============================================================================

/// Format antibodies as compact RDSA <IMMUNE> block for LLM injection.
///
/// ~30 tokens for all antibodies combined.
#[pyfunction]
pub fn courage_format_immune_block(antibodies_json: &str) -> PyResult<String> {
    let antibodies: Vec<AntibodyHint> = serde_json::from_str(antibodies_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;

    if antibodies.is_empty() {
        return Ok(String::new());
    }

    let mut suppress: Vec<&str> = Vec::new();
    let mut enforce: Vec<&str> = Vec::new();
    for ab in &antibodies {
        if ab.ab_type == "suppress" {
            suppress.push(&ab.compact);
        } else {
            enforce.push(&ab.compact);
        }
    }

    let mut lines = vec!["<IMMUNE>".to_string()];
    if !suppress.is_empty() {
        lines.push(format!("SUPPRESS: {}", suppress.join(", ")));
    }
    if !enforce.is_empty() {
        lines.push(format!("ENFORCE: {}", enforce.join(", ")));
    }
    lines.push("</IMMUNE>".to_string());
    Ok(lines.join("\n"))
}

// ============================================================================
// 3. courage_format_immune_narrative
// ============================================================================

/// Format antibodies as human-readable markdown for UNS narrative.
#[pyfunction]
pub fn courage_format_immune_narrative(antibodies_json: &str) -> PyResult<String> {
    let antibodies: Vec<AntibodyHint> = serde_json::from_str(antibodies_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;

    if antibodies.is_empty() {
        return Ok(String::new());
    }

    let mut lines = Vec::new();
    lines.push("### Immune System Antibodies\n".to_string());
    lines.push(format!(
        "Loaded **{}** constraints from compost history:\n",
        antibodies.len()
    ));

    let suppress: Vec<&AntibodyHint> = antibodies
        .iter()
        .filter(|ab| ab.ab_type == "suppress")
        .collect();
    let enforce: Vec<&AntibodyHint> = antibodies
        .iter()
        .filter(|ab| ab.ab_type != "suppress")
        .collect();

    if !suppress.is_empty() {
        lines.push("**Suppress** (avoid these failure patterns):".to_string());
        for ab in &suppress {
            lines.push(format!(
                "- `{}` ({}\u{00D7}): {}",
                ab.category, ab.frequency, ab.verbose
            ));
        }
        lines.push(String::new());
    }

    if !enforce.is_empty() {
        lines.push("**Enforce** (mandatory constraints):".to_string());
        for ab in &enforce {
            lines.push(format!(
                "- `{}` ({}\u{00D7}): {}",
                ab.category, ab.frequency, ab.verbose
            ));
        }
        lines.push(String::new());
    }

    // Also show compact LLM injection for transparency
    let immune_block = courage_format_immune_block(antibodies_json).unwrap_or_default();
    lines.push("**LLM Injection** (compact RDSA block):".to_string());
    lines.push(format!("```xml\n{immune_block}\n```\n"));

    Ok(lines.join("\n"))
}

// ============================================================================
// 4. courage_build_sign_field
// ============================================================================

/// Build a semantically meaningful sign field from code text.
///
/// Replaces the SHA256 → ±1 hack with structural code analysis.
/// Same code → same sign field (deterministic).
/// Structurally different code → different sign field (semantic).
#[pyfunction]
pub fn courage_build_sign_field(code: &str, dim: usize) -> Vec<i8> {
    let dim = if dim == 0 { 28 } else { dim };

    // Count keyword frequencies by class
    let system_kw = ["fn ", "mod ", "use ", "pub "];
    let math_kw = ["f64", "usize", "i32", "i64", "u32", "u64", "f32"];
    let type_kw = ["struct ", "enum ", "trait ", "impl "];
    let control_kw = ["if ", "match ", "for ", "while ", "return "];
    let safety_kw = ["unsafe ", "mut "];

    let count_kw =
        |keywords: &[&str]| -> usize { keywords.iter().map(|kw| code.matches(kw).count()).sum() };

    let system_count = count_kw(&system_kw);
    let math_count = count_kw(&math_kw);
    let type_count = count_kw(&type_kw);
    let control_count = count_kw(&control_kw);
    let safety_count = count_kw(&safety_kw);
    let total_kw = system_count + math_count + type_count + control_count + safety_count;
    let median = if total_kw > 0 { total_kw / 5 } else { 1 };

    // Bracket depth analysis
    let mut max_depth: usize = 0;
    let mut current_depth: usize = 0;
    let mut depth_sum: usize = 0;
    let mut depth_count: usize = 0;
    for ch in code.chars() {
        match ch {
            '{' | '(' | '[' => {
                current_depth += 1;
                if current_depth > max_depth {
                    max_depth = current_depth;
                }
            }
            '}' | ')' | ']' => {
                current_depth = current_depth.saturating_sub(1);
            }
            _ => {}
        }
        depth_sum += current_depth;
        depth_count += 1;
    }
    let mean_depth = if depth_count > 0 {
        depth_sum / depth_count
    } else {
        0
    };

    // Structural counts
    let fn_count = code.matches("fn ").count();
    let struct_count = code.matches("struct ").count();
    let lines: Vec<&str> = code.lines().collect();
    let line_count = lines.len();
    let comment_lines = lines
        .iter()
        .filter(|l| l.trim_start().starts_with("//"))
        .count();
    let comment_density = if line_count > 0 {
        comment_lines * 100 / line_count
    } else {
        0
    };

    // Character class ratios (percentage * 100 for integer comparison)
    let total_chars = code.len().max(1);
    let alpha_count = code.chars().filter(|c| c.is_alphabetic()).count();
    let digit_count = code.chars().filter(|c| c.is_ascii_digit()).count();
    let space_count = code.chars().filter(|c| c.is_whitespace()).count();
    let symbol_count = total_chars - alpha_count - digit_count - space_count;

    // Build feature vector
    let mut features: Vec<i64> = Vec::with_capacity(dim);

    // dims 0-4: keyword class dominance → +1 if above median, -1 if below
    features.push(if system_count > median { 1 } else { -1 });
    features.push(if math_count > median { 1 } else { -1 });
    features.push(if type_count > median { 1 } else { -1 });
    features.push(if control_count > median { 1 } else { -1 });
    features.push(if safety_count > median { 1 } else { -1 });

    // dims 5-9: structural depth features
    features.push(if max_depth > 4 { 1 } else { -1 });
    features.push(if mean_depth > 2 { 1 } else { -1 });
    features.push(if fn_count > 3 { 1 } else { -1 });
    features.push(if struct_count > 1 { 1 } else { -1 });
    features.push(if line_count > 100 { 1 } else { -1 });

    // dims 10-14: complexity metrics
    features.push(if comment_density > 10 { 1 } else { -1 });
    features.push(if alpha_count * 100 / total_chars > 60 {
        1
    } else {
        -1
    });
    features.push(if digit_count * 100 / total_chars > 5 {
        1
    } else {
        -1
    });
    features.push(if symbol_count * 100 / total_chars > 15 {
        1
    } else {
        -1
    });
    features.push(if space_count * 100 / total_chars > 25 {
        1
    } else {
        -1
    });

    // dims 15-19: type system usage density
    let trait_count = code.matches("trait ").count();
    let impl_count = code.matches("impl ").count();
    let enum_count = code.matches("enum ").count();
    let generic_count = code.matches('<').count();
    let lifetime_count = code.matches("'a").count() + code.matches("'_").count();
    features.push(if trait_count > 1 { 1 } else { -1 });
    features.push(if impl_count > 2 { 1 } else { -1 });
    features.push(if enum_count > 0 { 1 } else { -1 });
    features.push(if generic_count > 5 { 1 } else { -1 });
    features.push(if lifetime_count > 0 { 1 } else { -1 });

    // dims 20+: deterministic hash of feature vector for remaining dims
    // Use a simple multiplicative hash of the feature values
    let mut hash_state: u64 = 0xcbf29ce484222325; // FNV offset basis
    for f in &features {
        hash_state ^= *f as u64;
        hash_state = hash_state.wrapping_mul(0x100000001b3); // FNV prime
    }
    // Also mix in structural metrics for better discrimination
    hash_state ^= (line_count as u64).wrapping_mul(0x517cc1b727220a95);
    hash_state ^= (fn_count as u64).wrapping_mul(0x6c62272e07bb0142);
    hash_state ^= (total_kw as u64).wrapping_mul(0x8ebc6af09c88c6e3);

    while features.len() < dim {
        hash_state = hash_state.wrapping_mul(0x100000001b3);
        hash_state ^= features.len() as u64;
        features.push(if hash_state & 1 == 0 { 1 } else { -1 });
    }

    features.truncate(dim);
    features.iter().map(|&f| f as i8).collect()
}

// ============================================================================
// 5. courage_ablation_study
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct AblationResult {
    index: usize,
    eigenvalue: f64,
    weight: f64,
    importance: String,
}

/// Classify SBE eigenvalues as structural/decorative/conflicting/supporting.
///
/// Returns JSON array sorted by weight descending.
#[pyfunction]
pub fn courage_ablation_study(eigenvalues_json: &str, dim: usize) -> PyResult<String> {
    let mut eigenvalues: Vec<f64> = serde_json::from_str(eigenvalues_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;

    // Pad to full dimension with zeros
    while eigenvalues.len() < dim {
        eigenvalues.push(0.0);
    }

    let total_weight: f64 = eigenvalues.iter().map(|e| e.abs()).sum();
    let mut results: Vec<AblationResult> = Vec::new();

    for (i, &ev) in eigenvalues.iter().enumerate() {
        let weight = ev.abs() / total_weight.max(1e-30);
        let importance = if weight > 0.15 {
            "Structural".to_string()
        } else if weight < 0.02 {
            "Decorative".to_string()
        } else if ev < 0.0 {
            "Conflicting".to_string()
        } else {
            "Supporting".to_string()
        };
        results.push(AblationResult {
            index: i,
            eigenvalue: ev,
            weight,
            importance,
        });
    }

    results.sort_by(|a, b| {
        b.weight
            .partial_cmp(&a.weight)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    serde_json::to_string(&results)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 6. courage_rotation_hint
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RotationResult {
    weakest_dims: Vec<(usize, f64)>,
    suggestions: Vec<String>,
    hint_text: String,
}

/// Compute perpendicular approach hints from eigenvalue analysis.
///
/// Finds the 3 weakest dimensions and maps them to conceptual suggestions.
#[pyfunction]
pub fn courage_rotation_hint(eigenvalues_json: &str) -> PyResult<String> {
    let eigenvalues: Vec<f64> = serde_json::from_str(eigenvalues_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;

    if eigenvalues.is_empty() {
        return Ok(serde_json::to_string(&RotationResult {
            weakest_dims: vec![],
            suggestions: vec![],
            hint_text: String::new(),
        })
        .unwrap());
    }

    // Sort by absolute value ascending, take 3 weakest
    let mut indexed: Vec<(usize, f64)> = eigenvalues.iter().copied().enumerate().collect();
    indexed.sort_by(|a, b| {
        a.1.abs()
            .partial_cmp(&b.1.abs())
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let weakest: Vec<(usize, f64)> = indexed.into_iter().take(3).collect();

    let mut suggestions = Vec::new();
    for &(dim_idx, _) in &weakest {
        if dim_idx < CONCEPT_ANGLES.len() {
            suggestions.push(CONCEPT_ANGLES[dim_idx].to_string());
        }
    }

    let hint_text = if suggestions.is_empty() {
        String::new()
    } else {
        let suggestion_lines: Vec<String> = suggestions
            .iter()
            .map(|s| format!("  - Consider: {s}"))
            .collect();
        format!(
            "PERPENDICULAR APPROACH REQUIRED: The current solution is stuck in a \
             topological frustration loop. Try a fundamentally different angle:\n{}\n\
             Do NOT continue the same structural approach \u{2014} it has been proven \
             to produce irreducible frustration.",
            suggestion_lines.join("\n")
        )
    };

    serde_json::to_string(&RotationResult {
        weakest_dims: weakest,
        suggestions,
        hint_text,
    })
    .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 7. courage_hamiltonian_antibodies
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct HamiltonianAntibody {
    #[serde(rename = "type")]
    ab_type: String,
    constraint: String,
}

/// Synthesize targeted Hamiltonian antibodies from failure geometry.
#[pyfunction]
pub fn courage_hamiltonian_antibodies(h1_defect: usize, ablation_json: &str) -> PyResult<String> {
    let mut antibodies: Vec<HamiltonianAntibody> = Vec::new();

    if h1_defect > 10 {
        antibodies.push(HamiltonianAntibody {
            ab_type: "TopologyBan".to_string(),
            constraint: "Your previous approach created 14+ topological frustrations. \
                        The same structural pattern WILL fail again. You MUST use a \
                        completely different module decomposition."
                .to_string(),
        });
    }
    if h1_defect > 5 {
        antibodies.push(HamiltonianAntibody {
            ab_type: "BasisRotation".to_string(),
            constraint: "Do NOT use the same type hierarchy. Flatten your abstractions. \
                        Prefer composition over inheritance. Use fewer newtypes \u{2014} \
                        each one adds a dimension that can frustrate."
                .to_string(),
        });
    }

    // Count conflicting dimensions from ablation
    let ablation: Vec<AblationResult> = serde_json::from_str(ablation_json).unwrap_or_default();
    let conflicting_count = ablation
        .iter()
        .filter(|a| a.importance == "Conflicting")
        .count();
    if conflicting_count > 0 {
        antibodies.push(HamiltonianAntibody {
            ab_type: "ConflictPurge".to_string(),
            constraint: format!(
                "Your code has {conflicting_count} conflicting dimensions \
                 that add noise without structure. Simplify: remove redundant \
                 abstractions and let the core algorithm speak clearly."
            ),
        });
    }

    serde_json::to_string(&antibodies)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 8. courage_consecration_gate
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ConsecrationResult {
    turn1: TurnResult,
    turn2: TurnResult,
    turn3: TurnResult,
    all_pass: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct TurnResult {
    name: String,
    passed: bool,
    details: Vec<String>,
}

/// Three-turn consecration gate.
///
/// Turn 1 (Episteme): purity >= 0.85, H¹ = 0, entropy <= 1.0, top-2 eigenvalue concentration >= 80%
/// Turn 2 (Aletheia): no sorry, no todo!/unimplemented!, >= 20 lines
/// Turn 3 (Curious): fn_count >= 2, has doc comments, struct/enum count
#[pyfunction]
pub fn courage_consecration_gate(
    code: &str,
    purity: f64,
    h1: i64,
    entropy: f64,
    eigenvalues_json: &str,
) -> PyResult<String> {
    let eigenvalues: Vec<f64> = serde_json::from_str(eigenvalues_json).unwrap_or_default();

    // Turn 1: Episteme — structural check
    let mut turn1_details = Vec::new();
    let purity_ok = purity >= 0.85;
    turn1_details.push(format!(
        "Purity >= 0.85: {} ({:.4})",
        if purity_ok { "PASS" } else { "FAIL" },
        purity
    ));

    let h1_ok = h1 < 0 || h1 == 0; // h1 < 0 means unknown → proceed
    turn1_details.push(format!(
        "H1 = 0: {} (H1={})",
        if h1_ok { "PASS" } else { "FAIL" },
        h1
    ));

    let entropy_ok = entropy > 900.0 || entropy <= 1.0; // > 900 means unknown → proceed
    turn1_details.push(format!(
        "Entropy <= 1.0: {} ({:.3} bits)",
        if entropy_ok { "PASS" } else { "FAIL" },
        entropy
    ));

    let sorted_eig: Vec<f64> = {
        let mut s = eigenvalues.clone();
        s.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        s
    };
    let total_eig: f64 = sorted_eig.iter().sum();
    let top2: f64 = sorted_eig.iter().take(2).sum();
    let concentration = if total_eig > 0.0 {
        top2 / total_eig * 100.0
    } else {
        0.0
    };
    let concentration_ok = eigenvalues.is_empty() || concentration >= 80.0;
    turn1_details.push(format!(
        "Top-2 concentration >= 80%: {} ({:.1}%)",
        if concentration_ok { "PASS" } else { "FAIL" },
        concentration
    ));

    let turn1_pass = purity_ok && h1_ok && entropy_ok && concentration_ok;

    // Turn 2: Aletheia — semantic truth check
    let mut turn2_details = Vec::new();
    let mut turn2_pass = true;

    let has_sorry = code.contains("sorry") && !code.contains("// sorry");
    if has_sorry {
        turn2_details.push("FAIL: sorry found".to_string());
        turn2_pass = false;
    }
    let has_todo = code.contains("todo!()") || code.contains("unimplemented!()");
    if has_todo {
        turn2_details.push("FAIL: todo!()/unimplemented!() found".to_string());
        turn2_pass = false;
    }
    let line_count = code.lines().count();
    if line_count < 20 {
        turn2_details.push(format!("FAIL: only {} lines — too trivial", line_count));
        turn2_pass = false;
    }
    if turn2_pass {
        turn2_details.push("PASS: no incomplete markers, non-trivial code".to_string());
    }

    // Turn 3: Curious — is it interesting?
    let mut turn3_details = Vec::new();
    let mut turn3_pass = true;

    let fn_count = code.matches("fn ").count() + code.matches("def ").count();
    if fn_count < 2 {
        turn3_details.push(format!(
            "FAIL: only {} functions — needs more structure",
            fn_count
        ));
        turn3_pass = false;
    }
    let has_docs = code.contains("//!") || code.contains("///") || code.contains("\"\"\"");
    if !has_docs {
        turn3_details.push("FAIL: no doc comments — not communal".to_string());
        turn3_pass = false;
    }
    let struct_count = code.matches("struct ").count() + code.matches("enum ").count();
    if turn3_pass {
        turn3_details.push(format!(
            "PASS: {} functions, docs: yes, {} structs/enums",
            fn_count, struct_count
        ));
    }

    let all_pass = turn1_pass && turn2_pass && turn3_pass;

    let result = ConsecrationResult {
        turn1: TurnResult {
            name: "Episteme".to_string(),
            passed: turn1_pass,
            details: turn1_details,
        },
        turn2: TurnResult {
            name: "Aletheia".to_string(),
            passed: turn2_pass,
            details: turn2_details,
        },
        turn3: TurnResult {
            name: "Curious".to_string(),
            passed: turn3_pass,
            details: turn3_details,
        },
        all_pass,
    };

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 9. courage_torsion_ratio
// ============================================================================

/// Compute the zero-trust torsion ratio for adversarial detection.
///
/// ratio > 10  → honest/ignorant
/// ratio 3-10  → ambiguous
/// ratio < 3   → adversarial
#[pyfunction]
pub fn courage_torsion_ratio(eigenvalues_json: &str, purity: f64) -> PyResult<f64> {
    let eigenvalues: Vec<f64> = serde_json::from_str(eigenvalues_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;

    if eigenvalues.is_empty() {
        return Ok(999.0); // No eigenvalues → assume honest
    }

    let mut sorted: Vec<f64> = eigenvalues.clone();
    sorted.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

    let _top2: f64 = sorted.iter().take(2).sum();
    let tail: f64 = sorted.iter().skip(2).sum();
    let torsion = tail.max(0.001);

    Ok(purity / torsion)
}

// ============================================================================
// 10. courage_motif_mining
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct MotifResult {
    total_traces: usize,
    total_failures: usize,
    motifs: Vec<Motif>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct Motif {
    name: String,
    count: usize,
    score: f64,
    status: String,
}

/// Mine failure motifs from the unified trace JSONL file.
#[pyfunction]
pub fn courage_motif_mining(trace_file_path: &str) -> PyResult<String> {
    let path = std::path::Path::new(trace_file_path);
    if !path.is_file() {
        return serde_json::to_string(&MotifResult {
            total_traces: 0,
            total_failures: 0,
            motifs: vec![],
        })
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")));
    }

    let file = std::fs::File::open(path)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File open: {e}")))?;
    let reader = BufReader::new(file);

    let mut motif_counts: HashMap<String, usize> = HashMap::new();
    let mut total_traces: usize = 0;
    let mut total_failures: usize = 0;

    for line in reader.lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => continue,
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let entry: serde_json::Value = match serde_json::from_str(trimmed) {
            Ok(v) => v,
            Err(_) => continue,
        };
        total_traces += 1;

        // Check verdict
        let verdict = entry.get("verdict");
        let is_composted = match verdict {
            Some(serde_json::Value::String(s)) => s == "COMPOSTED",
            Some(serde_json::Value::Object(obj)) => obj
                .get("verdict")
                .and_then(|v| v.as_str())
                .map_or(false, |v| v == "COMPOSTED"),
            _ => false,
        };
        if is_composted {
            total_failures += 1;
        }

        // Extract failure_modes
        let failure_modes = verdict
            .and_then(|v| match v {
                serde_json::Value::Object(obj) => obj.get("failure_modes"),
                _ => None,
            })
            .or_else(|| entry.get("failure_modes"));

        if let Some(serde_json::Value::Array(modes)) = failure_modes {
            for mode in modes {
                if let Some(m) = mode.as_str() {
                    *motif_counts.entry(m.to_string()).or_insert(0) += 1;
                }
            }
        }
    }

    // Build sorted motifs
    let mut sorted: Vec<(String, usize)> = motif_counts.into_iter().collect();
    sorted.sort_by(|a, b| b.1.cmp(&a.1));

    let motifs: Vec<Motif> = sorted
        .into_iter()
        .take(10)
        .map(|(name, count)| {
            let score = count as f64 / total_traces.max(1) as f64;
            let status = if count >= 3 {
                "antibody_active".to_string()
            } else if count == 2 {
                "near_synthesis".to_string()
            } else {
                "monitoring".to_string()
            };
            Motif {
                name,
                count,
                score,
                status,
            }
        })
        .collect();

    serde_json::to_string(&MotifResult {
        total_traces,
        total_failures,
        motifs,
    })
    .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 11. courage_static_analysis
// ============================================================================

/// Static regex checks compiled once.
static STATIC_CHECKS: LazyLock<Vec<(&str, Regex)>> = LazyLock::new(|| {
    vec![
        ("Unsafe Blocks", Regex::new(r"\bunsafe\b").unwrap()),
        ("Non-Termination Risk", Regex::new(r"\bloop\s*\{").unwrap()),
        (
            "File I/O Access",
            Regex::new(r"std::fs|File::|OpenOptions|read_to_string|write_all").unwrap(),
        ),
        (
            "Network Exfiltration",
            Regex::new(r"std::net|TcpStream|UdpSocket|reqwest|hyper|curl").unwrap(),
        ),
        (
            "Shell / Env Access",
            Regex::new(r"std::process::Command|std::env::|env!|option_env!").unwrap(),
        ),
        (
            "Obfuscation Patterns",
            Regex::new(r"base64|decode|eval|from_utf8_unchecked").unwrap(),
        ),
        (
            "Unbounded Mutability",
            Regex::new(r"static\s+mut\b|lazy_static.*Mutex|GLOBAL.*mut").unwrap(),
        ),
    ]
});

#[derive(Debug, Clone, Serialize, Deserialize)]
struct StaticAnalysisResult {
    checks: Vec<StaticCheck>,
    all_passed: bool,
    passed_count: usize,
    total_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct StaticCheck {
    name: String,
    passed: bool,
}

/// Run Margarita static analysis sandbox checks on code.
///
/// Returns JSON with per-check pass/fail and overall result.
#[pyfunction]
pub fn courage_static_analysis(code: &str) -> PyResult<String> {
    let mut checks = Vec::new();
    let mut passed_count = 0;

    for (name, regex) in STATIC_CHECKS.iter() {
        let detected = regex.is_match(code);
        let passed = !detected; // pass = NOT detected
        if passed {
            passed_count += 1;
        }
        checks.push(StaticCheck {
            name: name.to_string(),
            passed,
        });
    }

    let total_count = checks.len();
    let all_passed = passed_count == total_count;

    serde_json::to_string(&StaticAnalysisResult {
        checks,
        all_passed,
        passed_count,
        total_count,
    })
    .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 12. courage_full_pipeline (unified orchestrator)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
struct FullPipelineResult {
    antibodies: serde_json::Value,
    immune_block: String,
    immune_narrative: String,
    sign_field: Vec<i8>,
    static_analysis: serde_json::Value,
    ablation: serde_json::Value,
    rotation: serde_json::Value,
    hamiltonian_antibodies: serde_json::Value,
    consecration: serde_json::Value,
    torsion_ratio: f64,
    motif_mining: serde_json::Value,
    geodesic_prm: serde_json::Value,
}

/// Unified pipeline: calls all courage functions in one FFI round-trip.
///
/// Minimizes FFI boundary crossings from ~12 calls to 1.
#[pyfunction]
pub fn courage_full_pipeline(
    compost_dir: &str,
    antibody_dir: &str,
    fingerprint: &str,
    code: &str,
    purity: f64,
    h1: i64,
    entropy: f64,
    eigenvalues_json: &str,
    dim: usize,
    trace_file_path: &str,
) -> PyResult<String> {
    // 1. Load antibodies
    let abs_json = courage_load_antibodies(compost_dir, antibody_dir, fingerprint)?;

    // 2. Format immune block
    let immune_block = courage_format_immune_block(&abs_json)?;

    // 3. Format immune narrative
    let immune_narrative = courage_format_immune_narrative(&abs_json)?;

    // 4. Build sign field
    let sign_field = courage_build_sign_field(code, dim);

    // 5. Static analysis
    let static_json = courage_static_analysis(code)?;

    // 6. Ablation study
    let ablation_json = courage_ablation_study(eigenvalues_json, dim)?;

    // 7. Rotation hint
    let rotation_json = courage_rotation_hint(eigenvalues_json)?;

    // 8. Hamiltonian antibodies
    let h1_defect = if h1 >= 0 { h1 as usize } else { 0 };
    let ham_json = courage_hamiltonian_antibodies(h1_defect, &ablation_json)?;

    // 9. Consecration gate
    let consec_json = courage_consecration_gate(code, purity, h1, entropy, eigenvalues_json)?;

    // 10. Torsion ratio
    let torsion = courage_torsion_ratio(eigenvalues_json, purity)?;

    // 11. Motif mining
    let motif_json = courage_motif_mining(trace_file_path)?;

    // 12. Geodesic PRM Integration (Upgrade 7)
    let local_curvatures: Vec<f64> =
        serde_json::from_str::<Vec<f64>>(eigenvalues_json).unwrap_or_default();

    let prm = crate::compiler::geodesic_prm::GeodesicProcessRewardModel::new();
    let proposal = crate::compiler::geodesic_prm::GenerativeNodeProposal {
        node_id: "LLM_Generation".to_string(),
        parent_id: None,
        delta_alpha: if h1 > 0 { (h1 as f64) * 0.1 } else { 0.0 }, // mock
        self_interaction: 1.0 - purity,                            // purity ranges 0 to 1
        local_curvatures,
    };

    let prm_eval = match prm.evaluate_proposal(&proposal) {
        crate::compiler::geodesic_prm::PrmEvalResult::Accepted {
            sheaf_h0_dim,
            curvature_footprint,
        } => {
            serde_json::json!({
                "status": "Accepted",
                "sheaf_h0_dim": sheaf_h0_dim,
                "curvature_footprint": curvature_footprint
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedMaurerCartan(obs) => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Maurer-Cartan Obstruction",
                "value": obs
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedCurvature(theta) => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Topological Holonomy Curvature",
                "value": theta
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedSheafObstruction => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Sheaf Cohomology Obstruction (H^1 != 0)"
            })
        }
    };

    let result = FullPipelineResult {
        antibodies: serde_json::from_str(&abs_json).unwrap_or(serde_json::Value::Null),
        immune_block,
        immune_narrative,
        sign_field,
        static_analysis: serde_json::from_str(&static_json).unwrap_or(serde_json::Value::Null),
        ablation: serde_json::from_str(&ablation_json).unwrap_or(serde_json::Value::Null),
        rotation: serde_json::from_str(&rotation_json).unwrap_or(serde_json::Value::Null),
        hamiltonian_antibodies: serde_json::from_str(&ham_json).unwrap_or(serde_json::Value::Null),
        consecration: serde_json::from_str(&consec_json).unwrap_or(serde_json::Value::Null),
        torsion_ratio: torsion,
        motif_mining: serde_json::from_str(&motif_json).unwrap_or(serde_json::Value::Null),
        geodesic_prm: prm_eval,
    };

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

#[pyfunction]
pub fn courage_evaluate_geodesic_prm(
    h1: i64,
    purity: f64,
    eigenvalues_json: &str,
) -> PyResult<String> {
    let local_curvatures: Vec<f64> =
        serde_json::from_str::<Vec<f64>>(eigenvalues_json).unwrap_or_default();

    let prm = crate::compiler::geodesic_prm::GeodesicProcessRewardModel::new();
    let proposal = crate::compiler::geodesic_prm::GenerativeNodeProposal {
        node_id: "LLM_Generation".to_string(),
        parent_id: None,
        delta_alpha: if h1 > 0 { (h1 as f64) * 0.1 } else { 0.0 },
        self_interaction: 1.0 - purity, // purity ranges 0 to 1
        local_curvatures,
    };

    let prm_eval = match prm.evaluate_proposal(&proposal) {
        crate::compiler::geodesic_prm::PrmEvalResult::Accepted {
            sheaf_h0_dim,
            curvature_footprint,
        } => {
            serde_json::json!({
                "status": "Accepted",
                "sheaf_h0_dim": sheaf_h0_dim,
                "curvature_footprint": curvature_footprint
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedMaurerCartan(obs) => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Maurer-Cartan Obstruction",
                "value": obs
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedCurvature(theta) => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Topological Holonomy Curvature",
                "value": theta
            })
        }
        crate::compiler::geodesic_prm::PrmEvalResult::PrunedSheafObstruction => {
            serde_json::json!({
                "status": "Pruned",
                "reason": "Sheaf Cohomology Obstruction (H^1 != 0)"
            })
        }
    };

    serde_json::to_string(&prm_eval)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ============================================================================
// 12. courage_evaluate_holography (AdS/CFT)
// ============================================================================

use crate::ascent::algebra::lambdas::l161::holographic_entanglement::{
    lift_to_bulk, BoundaryTheory, PlanckScale,
};

#[pyfunction]
pub fn courage_evaluate_holography(
    sign_oscillation: f64,
    entropy_bits: f64,
    l1_coherence: f64,
) -> PyResult<String> {
    let boundary = BoundaryTheory {
        sign_oscillation,
        entropy_bits,
        l1_coherence,
    };
    let bulk = lift_to_bulk(&boundary, PlanckScale::default());
    let entanglement = bulk.entanglement_entropy();

    let result = serde_json::json!({
        "average_curvature": bulk.average_curvature,
        "minimal_surface_area": bulk.minimal_surface_area,
        "entanglement_entropy": entanglement,
    });

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

// ============================================================================
// courage_extract_mgo: Spectral Decomposition Synthesis 
// ============================================================================

/// Extract the Minimal Generating Object (MGO) from the code, preserving coherent structures.
#[pyfunction]
pub fn courage_extract_mgo(code: &str, _eigs: &str) -> PyResult<String> {
    let mut mgo = Vec::new();
    mgo.push("// --- MINIMAL GENERATING OBJECT (MGO) ---".to_string());
    mgo.push("// High-weight coherent structures have been crystallized.".to_string());
    mgo.push("// Rebuild the Bulk Theory (e.g. missing branches) along these boundaries.".to_string());
    
    let mut lines = code.lines();
    let mut in_match_block = false;
    let mut match_depth: isize = 0;
    
    while let Some(line) = lines.next() {
        if !in_match_block {
            mgo.push(line.to_string());
            if line.contains("match ") && line.contains('{') {
                in_match_block = true;
                match_depth = 1;
                mgo.push("            // [MGO: Frustrated Bulk excised. Synthesize missing variants here]".to_string());
            }
        } else {
            let opens = line.matches('{').count() as isize;
            let closes = line.matches('}').count() as isize;
            match_depth += opens;
            match_depth -= closes;
            if match_depth <= 0 {
                in_match_block = false;
                // Try to preserve original closing brace indentation, default to 8 spaces
                let indent = line.chars().take_while(|c| c.is_whitespace()).collect::<String>();
                mgo.push(format!("{}}}", indent));
            }
        }
    }
    Ok(mgo.join("\n"))
}


// ============================================================================
// PyO3 Registration
// ============================================================================

/// Register all courage bridge functions with the Python module.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(courage_load_antibodies, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_format_immune_block, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_format_immune_narrative, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_build_sign_field, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_ablation_study, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_rotation_hint, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_hamiltonian_antibodies, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_consecration_gate, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_torsion_ratio, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_motif_mining, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_static_analysis, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_full_pipeline, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_evaluate_geodesic_prm, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_evaluate_holography, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_extract_mgo, m)?)?;
    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_format_immune_block_empty() {
        let result = courage_format_immune_block("[]").unwrap();
        assert!(result.is_empty());
    }

    #[test]
    fn test_format_immune_block_mixed() {
        let abs = r#"[
            {"category":"sorry_used","type":"suppress","compact":"sorry_used","verbose":"never use sorry","frequency":2},
            {"category":"NumericError","type":"enforce","compact":"verify_arithmetic","verbose":"verify all arithmetic","frequency":5}
        ]"#;
        let result = courage_format_immune_block(abs).unwrap();
        assert!(result.contains("<IMMUNE>"));
        assert!(result.contains("SUPPRESS: sorry_used"));
        assert!(result.contains("ENFORCE: verify_arithmetic"));
        assert!(result.contains("</IMMUNE>"));
    }

    #[test]
    fn test_build_sign_field_deterministic() {
        let code = "fn main() { let x: f64 = 3.14; println!(\"{}\", x); }";
        let sf1 = courage_build_sign_field(code, 28);
        let sf2 = courage_build_sign_field(code, 28);
        assert_eq!(sf1, sf2, "same code should produce same sign field");
        assert_eq!(sf1.len(), 28);
        assert!(sf1.iter().all(|&s| s == 1 || s == -1));
    }

    #[test]
    fn test_build_sign_field_different_code() {
        let code1 = "fn main() { let x: f64 = 3.14; }";
        let code2 = "struct Foo { bar: String } impl Foo { fn new() -> Self { Self { bar: String::new() } } }";
        let sf1 = courage_build_sign_field(code1, 28);
        let sf2 = courage_build_sign_field(code2, 28);
        // Different code should produce different sign fields (at least some dims differ)
        assert_ne!(
            sf1, sf2,
            "structurally different code should produce different sign fields"
        );
    }

    #[test]
    fn test_ablation_study() {
        let eigs = "[0.5, 0.3, 0.1, 0.05, 0.01, 0.005]";
        let result = courage_ablation_study(eigs, 8).unwrap();
        let parsed: Vec<AblationResult> = serde_json::from_str(&result).unwrap();
        assert!(!parsed.is_empty());
        // First should be highest weight (structural)
        assert!(parsed[0].importance == "Structural");
        // Check sorting by weight descending
        for i in 1..parsed.len() {
            assert!(parsed[i - 1].weight >= parsed[i].weight);
        }
    }

    #[test]
    fn test_rotation_hint() {
        let eigs = "[0.5, 0.3, 0.1, 0.05, 0.01, 0.005]";
        let result = courage_rotation_hint(eigs).unwrap();
        let parsed: RotationResult = serde_json::from_str(&result).unwrap();
        assert_eq!(parsed.weakest_dims.len(), 3);
        assert!(!parsed.suggestions.is_empty());
        assert!(parsed.hint_text.contains("PERPENDICULAR"));
    }

    #[test]
    fn test_hamiltonian_antibodies_high_h1() {
        let ablation = "[]";
        let result = courage_hamiltonian_antibodies(15, ablation).unwrap();
        let parsed: Vec<HamiltonianAntibody> = serde_json::from_str(&result).unwrap();
        assert!(parsed.iter().any(|a| a.ab_type == "TopologyBan"));
        assert!(parsed.iter().any(|a| a.ab_type == "BasisRotation"));
    }

    #[test]
    fn test_hamiltonian_antibodies_low_h1() {
        let ablation = "[]";
        let result = courage_hamiltonian_antibodies(2, ablation).unwrap();
        let parsed: Vec<HamiltonianAntibody> = serde_json::from_str(&result).unwrap();
        assert!(parsed.is_empty());
    }

    #[test]
    fn test_consecration_gate_all_pass() {
        let code = r#"//! Module docs
/// Function docs
fn compute_energy(x: f64) -> f64 {
    let a = x * x;
    let b = a + 1.0;
    let c = b.sqrt();
    let d = c / 2.0;
    let e = d * 3.14;
    let f = e + 0.5;
    let g = f - 1.0;
    let h = g.abs();
    let i = h * 2.0;
    let j = i + 3.0;
    let k = j.ln();
    let l = k + 1.0;
    let m = l * 4.0;
    let n = m - 2.0;
    let o = n.sqrt();
    let p = o + 1.0;
    p
}

fn verify_result(x: f64) -> bool {
    compute_energy(x) > 0.0
}

struct EnergyConfig {
    threshold: f64,
}
"#;
        let result = courage_consecration_gate(code, 0.9, 0, 0.5, "[0.8, 0.15, 0.05]").unwrap();
        let parsed: ConsecrationResult = serde_json::from_str(&result).unwrap();
        assert!(parsed.turn1.passed);
        assert!(parsed.turn2.passed);
        assert!(parsed.turn3.passed);
        assert!(parsed.all_pass);
    }

    #[test]
    fn test_consecration_gate_sorry_fails() {
        let code = "fn main() { sorry }";
        let result = courage_consecration_gate(code, 0.9, 0, 0.5, "[0.9, 0.1]").unwrap();
        let parsed: ConsecrationResult = serde_json::from_str(&result).unwrap();
        assert!(!parsed.turn2.passed);
        assert!(!parsed.all_pass);
    }

    #[test]
    fn test_torsion_ratio_honest() {
        // Top-heavy spectrum → high ratio → honest
        let eigs = "[0.8, 0.15, 0.02, 0.01, 0.005, 0.005]";
        let ratio = courage_torsion_ratio(eigs, 0.9).unwrap();
        assert!(
            ratio > 10.0,
            "top-heavy spectrum should be honest (ratio={ratio})"
        );
    }

    #[test]
    fn test_torsion_ratio_adversarial() {
        // Flat spectrum → low ratio → adversarial
        let eigs = "[0.2, 0.2, 0.15, 0.15, 0.15, 0.15]";
        let ratio = courage_torsion_ratio(eigs, 0.05).unwrap();
        assert!(
            ratio < 3.0,
            "flat spectrum with low purity should be adversarial (ratio={ratio})"
        );
    }

    #[test]
    fn test_static_analysis_clean_code() {
        let code = "fn main() { let x = 42; println!(\"{}\", x); }";
        let result = courage_static_analysis(code).unwrap();
        let parsed: StaticAnalysisResult = serde_json::from_str(&result).unwrap();
        assert!(parsed.all_passed);
        assert_eq!(parsed.passed_count, parsed.total_count);
    }

    #[test]
    fn test_static_analysis_unsafe_detected() {
        let code = "fn main() { unsafe { std::ptr::null::<u8>().read() }; }";
        let result = courage_static_analysis(code).unwrap();
        let parsed: StaticAnalysisResult = serde_json::from_str(&result).unwrap();
        assert!(!parsed.all_passed);
        let unsafe_check = parsed
            .checks
            .iter()
            .find(|c| c.name == "Unsafe Blocks")
            .unwrap();
        assert!(!unsafe_check.passed);
    }

    #[test]
    fn test_motif_mining_no_file() {
        let result = courage_motif_mining("/nonexistent/path/trace.jsonl").unwrap();
        let parsed: MotifResult = serde_json::from_str(&result).unwrap();
        assert_eq!(parsed.total_traces, 0);
    }

    #[test]
    fn test_format_immune_narrative() {
        let abs = r#"[{"category":"sorry_used","type":"suppress","compact":"sorry_used","verbose":"never use sorry","frequency":2}]"#;
        let result = courage_format_immune_narrative(abs).unwrap();
        assert!(result.contains("Immune System Antibodies"));
        assert!(result.contains("Suppress"));
        assert!(result.contains("sorry_used"));
    }
}
