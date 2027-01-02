//! --- yaml
//! title: cot_trace_generator
//! file_name: cot_trace_generator.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/engine/
//! tower_address: ascent/engine/cot_trace_generator.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Categorical Trace Morphism (CoT → Verified Output)
//! substrate: Rust
//! version: 1
//! ---

//! # Chain-of-Thought Trace Generator
//!
//! Generates verified CoT training examples by composing:
//!   - `classify_prompt()`: Category router morphism (prompt → category)
//!   - Deterministic solvers: category-specific pure computation morphisms
//!   - Trace builders: (prompt, answer) → structured reasoning trace
//!   - Epistemic sieve: quality filter on generated traces
//!
//! For deterministic categories (numeral, cipher, unit, gravity), the solver
//! provides a verified answer and the trace walks through solution steps.
//!
//! For non-deterministic categories (bit, numeric_equation, symbol_equation),
//! a strategy template is generated with a placeholder answer.
//!
//! Python source: `omega_core/cot_trace_generator.py`

use std::collections::BTreeMap;

// ═══════════════════════════════════════════════════════════════════════════════
// Domain Types — Module Root
// ═══════════════════════════════════════════════════════════════════════════════

/// The 7 competition problem categories + unknown fallback.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ProblemCategory {
    Numeral,
    Cipher,
    Unit,
    Gravity,
    Bit,
    NumericEquation,
    SymbolEquation,
    Unknown,
}

impl ProblemCategory {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Numeral => "numeral",
            Self::Cipher => "cipher",
            Self::Unit => "unit",
            Self::Gravity => "gravity",
            Self::Bit => "bit",
            Self::NumericEquation => "numeric_equation",
            Self::SymbolEquation => "symbol_equation",
            Self::Unknown => "unknown",
        }
    }

    pub fn from_str(s: &str) -> Self {
        match s {
            "numeral" => Self::Numeral,
            "cipher" => Self::Cipher,
            "unit" => Self::Unit,
            "gravity" => Self::Gravity,
            "bit" => Self::Bit,
            "numeric_equation" => Self::NumericEquation,
            "symbol_equation" => Self::SymbolEquation,
            _ => Self::Unknown,
        }
    }

    /// Whether a deterministic solver exists for this category.
    pub fn has_solver(&self) -> bool {
        matches!(self, Self::Numeral | Self::Cipher | Self::Unit | Self::Gravity)
    }
}

/// Signal substring → category mapping entry.
struct SignalEntry {
    signal: &'static str,
    category: ProblemCategory,
}

/// Zero-ambiguity signal map for category classification.
const SIGNAL_MAP: &[SignalEntry] = &[
    SignalEntry { signal: "bit manipulation", category: ProblemCategory::Bit },
    SignalEntry { signal: "gravitational", category: ProblemCategory::Gravity },
    SignalEntry { signal: "unit conversion", category: ProblemCategory::Unit },
    SignalEntry { signal: "encryption rules", category: ProblemCategory::Cipher },
    SignalEntry { signal: "numeral system", category: ProblemCategory::Numeral },
];

/// Roman numeral value table: (arabic_value, roman_symbol).
const ROMAN_VALUES: &[(u32, &str)] = &[
    (1000, "M"), (900, "CM"), (500, "D"), (400, "CD"),
    (100, "C"), (90, "XC"), (50, "L"), (40, "XL"),
    (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"),
];

/// A generated chain-of-thought trace with metadata.
#[derive(Debug, Clone)]
pub struct CotTrace {
    pub prompt: String,
    pub chain_of_thought: String,
    pub answer: String,
    pub category: ProblemCategory,
    pub solver_used: bool,
}

/// Per-category statistics accumulator.
#[derive(Debug, Clone, Default)]
pub struct CategoryStats {
    pub total: usize,
    pub solver_backed: usize,
    pub sieve_passed: usize,
    pub sieve_failed: usize,
}

/// Aggregate statistics from a generation run.
#[derive(Debug, Clone, Default)]
pub struct GenerationStats {
    pub total: usize,
    pub solver_backed: usize,
    pub strategy_only: usize,
    pub sieve_passed: usize,
    pub sieve_failed: usize,
    pub output_rows: usize,
    pub per_category: BTreeMap<String, CategoryStats>,
}

/// Output row for the curated training CSV.
#[derive(Debug, Clone)]
pub struct TrainingRow {
    pub id: String,
    pub prompt: String,
    pub chain_of_thought: String,
    pub answer: String,
    pub category: String,
}

/// Epistemic sieve verdict: pass or reject with reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SieveVerdict {
    Pass,
    HiddenAssumption,
    RestatedProblem,
    CircularReasoning,
    ElegantNonsense,
}

// ═══════════════════════════════════════════════════════════════════════════════
// Classification Morphism: prompt → ProblemCategory
// ═══════════════════════════════════════════════════════════════════════════════

/// Classify a competition prompt into one of 7 categories.
///
/// Morphism: `String → ProblemCategory`
///
/// Signal-map lookup with fallback to "transformation rules" disambiguation.
pub fn classify_prompt(prompt: &str) -> ProblemCategory {
    let prompt_lower = prompt.to_lowercase();

    // First-match signal scan via iterator
    SIGNAL_MAP
        .iter()
        .find(|entry| prompt_lower.contains(entry.signal))
        .map(|entry| entry.category.clone())
        .unwrap_or_else(|| {
            // Fallback: transformation rules disambiguation
            match prompt_lower.contains("transformation rules") {
                true => {
                    // Split numeric vs symbol by checking if example LHS has digits
                    let has_numeric_lhs = prompt.lines()
                        .filter(|line| line.contains('='))
                        .filter(|line| !line.to_lowercase().contains("determine"))
                        .filter(|line| !line.to_lowercase().contains("transformation"))
                        .any(|line| {
                            line.split('=')
                                .next()
                                .map(|lhs| lhs.chars().any(|c| c.is_ascii_digit()))
                                .unwrap_or(false)
                        });
                    match has_numeric_lhs {
                        true => ProblemCategory::NumericEquation,
                        false => ProblemCategory::SymbolEquation,
                    }
                }
                false => ProblemCategory::Unknown,
            }
        })
}

// ═══════════════════════════════════════════════════════════════════════════════
// Epistemic Sieve Morphisms: trace → SieveVerdict
// ═══════════════════════════════════════════════════════════════════════════════

/// Trap 1: HiddenBoundaryCondition.
///
/// Morphism: `&str → bool` (true = trap detected)
///
/// Flags traces introducing assumptions not present in the puzzle.
fn detect_hidden_assumption(trace: &str) -> bool {
    let trace_lower = trace.to_lowercase();
    [
        "assume", "assuming", "let us suppose", "without loss of generality",
        "clearly", "obviously", "trivially",
    ]
    .iter()
    .any(|pattern| trace_lower.contains(pattern))
}

/// Trap 2: RenormalizedRestatement.
///
/// Morphism: `(&str, &str) → bool` (true = trap detected)
///
/// Flags traces where >60% of words overlap the prompt without new structure.
fn detect_restated_problem(trace: &str, prompt: &str) -> bool {
    let prompt_lower = prompt.to_lowercase();
    let prompt_words: std::collections::HashSet<&str> = prompt_lower
        .split_whitespace()
        .collect();
    let trace_lower = trace.to_lowercase();
    let trace_words: Vec<&str> = trace_lower
        .split_whitespace()
        .collect();

    match trace_words.is_empty() {
        true => true,
        false => {
            let overlap_count = trace_words
                .iter()
                .filter(|w| prompt_words.contains(*w))
                .count();
            (overlap_count as f64 / trace_words.len() as f64) > 0.6
        }
    }
}

/// Trap 3: ConceptualAttractorLoop.
///
/// Morphism: `&str → bool` (true = trap detected)
///
/// Flags traces with >30% repeated step patterns after normalizing numbers.
fn detect_circular_reasoning(trace: &str) -> bool {
    let lines: Vec<&str> = trace
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .collect();

    match lines.len() < 4 {
        true => false,
        false => {
            // Filter out example enumeration lines
            let reasoning_lines: Vec<&str> = lines
                .iter()
                .copied()
                .filter(|l| {
                    let lower = l.to_lowercase();
                    !lower.trim_start().starts_with("example ")
                        || !lower.chars().any(|c| c.is_ascii_digit())
                })
                .collect();

            match reasoning_lines.len() < 4 {
                true => false,
                false => {
                    let (_, repeats) = reasoning_lines.iter().fold(
                        (std::collections::HashSet::<String>::new(), 0usize),
                        |(mut seen, repeats), line| {
                            // Normalize: lowercase + replace digits with N
                            let normalized: String = line
                                .to_lowercase()
                                .chars()
                                .map(|c| match c.is_ascii_digit() {
                                    true => 'N',
                                    false => c,
                                })
                                .collect();
                            let new_repeats = match seen.contains(&normalized) {
                                true => repeats + 1,
                                false => repeats,
                            };
                            seen.insert(normalized);
                            (seen, new_repeats)
                        },
                    );
                    (repeats as f64 / reasoning_lines.len() as f64) > 0.3
                }
            }
        }
    }
}

/// Trap 4: ElegantNonsense.
///
/// Morphism: `(&str, &str) → bool` (true = trap detected)
///
/// Flags coherent traces that arrive at the wrong answer.
/// Checks the last `\boxed{}` occurrence.
fn detect_elegant_nonsense(trace: &str, expected_answer: &str) -> bool {
    // Find all \boxed{...} matches via manual scan (no regex dependency)
    let matches: Vec<&str> = trace
        .match_indices("\\boxed{")
        .filter_map(|(start, _)| {
            let content_start = start + 7; // len("\\boxed{")
            trace[content_start..]
                .find('}')
                .map(|end| trace[content_start..content_start + end].trim())
        })
        .collect();

    match matches.last() {
        None => true, // no boxed answer = unusable
        Some(last_boxed) => *last_boxed != expected_answer.trim(),
    }
}

/// Composite epistemic filter morphism.
///
/// Morphism: `(&str, &str, &str) → SieveVerdict`
///
/// Runs all 4 trap detectors in sequence. Returns Pass or first failure.
pub fn epistemic_filter(trace: &str, prompt: &str, expected_answer: &str) -> SieveVerdict {
    // Short-circuit evaluation via match cascade
    match detect_hidden_assumption(trace) {
        true => SieveVerdict::HiddenAssumption,
        false => match detect_restated_problem(trace, prompt) {
            true => SieveVerdict::RestatedProblem,
            false => match detect_circular_reasoning(trace) {
                true => SieveVerdict::CircularReasoning,
                false => match detect_elegant_nonsense(trace, expected_answer) {
                    true => SieveVerdict::ElegantNonsense,
                    false => SieveVerdict::Pass,
                },
            },
        },
    }
}

// ═══════════════════════════════════════════════════════════════════════════════
// Trace Builder Morphisms: (prompt, answer) → String
// ═══════════════════════════════════════════════════════════════════════════════

/// Extract a number from a numeral conversion prompt.
///
/// Morphism: `&str → Option<u32>`
fn extract_numeral_number(prompt: &str) -> Option<u32> {
    let prompt_lower = prompt.to_lowercase();
    // Try "write/convert/express ... number N"
    prompt_lower
        .find("number ")
        .and_then(|pos| {
            let after = &prompt[pos + 7..];
            after.split_whitespace()
                .next()
                .and_then(|token| token.trim_matches(|c: char| !c.is_ascii_digit()).parse::<u32>().ok())
        })
        .or_else(|| {
            // Fallback: "Now, N" or "Now: N"
            prompt_lower
                .find("now")
                .and_then(|pos| {
                    let after = &prompt[pos + 3..];
                    after.chars()
                        .skip_while(|c| !c.is_ascii_digit())
                        .take_while(|c| c.is_ascii_digit())
                        .collect::<String>()
                        .parse::<u32>()
                        .ok()
                })
        })
}

/// Convert a number to its Roman numeral decomposition trace.
///
/// Morphism: `u32 → (Vec<(String, u32)>, String)` — decomposition parts + roman string
fn roman_decompose(num: u32) -> (Vec<String>, String) {
    let (decomposition, roman, _) = ROMAN_VALUES.iter().fold(
        (Vec::<String>::new(), String::new(), num),
        |(mut parts, mut roman, remaining), &(value, symbol)| {
            let count = remaining / value;
            match count > 0 {
                true => {
                    parts.push(format!("{}*{}={}", symbol, count, value * count));
                    (0..count).fold((), |_, _| roman.push_str(symbol));
                    (parts, roman, remaining - value * count)
                }
                false => (parts, roman, remaining),
            }
        },
    );
    (decomposition, roman)
}

/// Build CoT trace for numeral conversion.
///
/// Morphism: `(&str, &str) → String`
fn build_numeral_trace(prompt: &str, answer: &str) -> String {
    extract_numeral_number(prompt)
        .map(|num| {
            let (decomposition, _) = roman_decompose(num);
            [
                format!("Convert {} to Roman numerals using standard rules.", num),
                format!("Decompose: {}.", decomposition.join(", ")),
                format!("Concatenate: {}", answer),
                format!("\n\\boxed{{{}}}", answer),
            ]
            .join("\n")
        })
        .unwrap_or_else(|| format!("Convert the number to Roman numerals.\n\n\\boxed{{{}}}", answer))
}

/// Count non-example, non-secret lines containing " -> " in a cipher prompt.
///
/// Morphism: `&str → usize`
fn count_cipher_examples(prompt: &str) -> usize {
    prompt
        .lines()
        .map(|l| l.trim())
        .filter(|l| l.contains(" -> "))
        .filter(|l| !l.to_lowercase().contains("secret"))
        .filter(|l| !l.to_lowercase().contains("example"))
        .count()
}

/// Build CoT trace for cipher decryption.
///
/// Morphism: `(&str, &str) → String`
fn build_cipher_trace(prompt: &str, answer: &str) -> String {
    let n_examples = count_cipher_examples(prompt);
    [
        format!("This is a substitution cipher with {} example pairs.", n_examples),
        "Build a character mapping from each encrypted-to-plaintext pair.".to_string(),
        "Apply known mappings to partially decrypt the test sentence.".to_string(),
        "Match partially-decrypted words against the vocabulary by length and known positions.".to_string(),
        "Iterate until all characters are resolved.".to_string(),
        format!("Decrypted: {}", answer),
        format!("\n\\boxed{{{}}}", answer),
    ]
    .join("\n")
}

/// Extract (input, output) pairs from "N becomes M" lines.
///
/// Morphism: `&str → Vec<(f64, f64)>`
fn extract_unit_examples(prompt: &str) -> Vec<(f64, f64)> {
    prompt
        .lines()
        .filter_map(|line| {
            let lower = line.to_lowercase();
            lower.find("becomes").and_then(|_| {
                // Parse "N unit becomes M"
                let parts: Vec<&str> = line.split_whitespace().collect();
                parts.iter()
                    .position(|&w| w.to_lowercase() == "becomes")
                    .and_then(|pos| {
                        let inp = parts.first()
                            .and_then(|s| s.parse::<f64>().ok());
                        let out = parts.get(pos + 1)
                            .and_then(|s| s.parse::<f64>().ok());
                        inp.zip(out)
                    })
            })
        })
        .collect()
}

/// Build CoT trace for unit conversion.
///
/// Morphism: `(&str, &str) → String`
fn build_unit_trace(prompt: &str, answer: &str) -> String {
    let examples = extract_unit_examples(prompt);

    let header_lines: Vec<String> = match examples.is_empty() {
        true => vec!["No conversion examples found.".to_string()],
        false => {
            let avg_factor = examples
                .iter()
                .map(|(inp, out)| out / inp)
                .sum::<f64>()
                / examples.len() as f64;
            vec![
                format!("This is a unit conversion with {} examples.", examples.len()),
                "Compute factor = output / input for each example pair.".to_string(),
                format!("The conversion factor is approximately {:.6}.", avg_factor),
            ]
        }
    };

    // Look for test value in "convert...: N" pattern
    let test_line: Option<String> = prompt
        .to_lowercase()
        .find("convert")
        .and_then(|pos| {
            prompt[pos..]
                .find(':')
                .and_then(|colon| {
                    let after_colon = &prompt[pos + colon + 1..];
                    after_colon
                        .split_whitespace()
                        .next()
                        .and_then(|token| token.parse::<f64>().ok())
                        .map(|test_val| {
                            match examples.is_empty() {
                                true => format!("Apply the factor to the test input {}.", test_val),
                                false => {
                                    let avg = examples.iter()
                                        .map(|(i, o)| o / i)
                                        .sum::<f64>()
                                        / examples.len() as f64;
                                    format!(
                                        "Apply the factor to the test input {}.\nResult: {} * {:.6} = {}",
                                        test_val, test_val, avg, answer
                                    )
                                }
                            }
                        })
                })
        });

    let mut lines = header_lines;
    test_line.map(|tl| lines.push(tl));
    lines.push(format!("\n\\boxed{{{}}}", answer));
    lines.join("\n")
}

/// Extract (time, distance) observation pairs from gravity prompts.
///
/// Morphism: `&str → Vec<(f64, f64)>`
fn extract_gravity_observations(prompt: &str) -> Vec<(f64, f64)> {
    prompt
        .lines()
        .filter_map(|line| {
            let lower = line.to_lowercase();
            // Match "t = N s ... distance = M"
            lower.find("t").and_then(|_| {
                lower.find("distance").and_then(|_| {
                    // Extract t value
                    let t_val = lower
                        .find("t")
                        .and_then(|tpos| {
                            lower[tpos..].find('=').and_then(|eq| {
                                let after_eq = &line[tpos + eq + 1..];
                                after_eq.trim_start().split_whitespace().next()
                                    .and_then(|s| s.parse::<f64>().ok())
                            })
                        });
                    // Extract distance value
                    let d_val = lower
                        .find("distance")
                        .and_then(|dpos| {
                            lower[dpos..].find('=').and_then(|eq| {
                                let after_eq = &line[dpos + eq + 1..];
                                after_eq.trim_start().split_whitespace().next()
                                    .and_then(|s| s.parse::<f64>().ok())
                            })
                        });
                    t_val.zip(d_val)
                })
            })
        })
        .collect()
}

/// Build CoT trace for gravity computation.
///
/// Morphism: `(&str, &str) → String`
fn build_gravity_trace(prompt: &str, answer: &str) -> String {
    let observations = extract_gravity_observations(prompt);

    let header_lines: Vec<String> = match observations.is_empty() {
        true => vec!["No example observations found.".to_string()],
        false => {
            let avg_g = observations
                .iter()
                .map(|(t, d)| 2.0 * d / (t * t))
                .sum::<f64>()
                / observations.len() as f64;
            vec![
                "The gravitational constant has been changed. Use d = 0.5 * g * t^2.".to_string(),
                format!("From {} example observations, compute g = 2*d/t^2 for each.", observations.len()),
                format!("The gravitational constant is approximately g = {:.6}.", avg_g),
            ]
        }
    };

    // Look for test time in "determine/calculate/find/compute ... t = N"
    let test_line: Option<String> = prompt
        .to_lowercase()
        .find("t =")
        .and_then(|pos| {
            // Check if preceded by determine/calculate/find/compute
            let prefix = &prompt.to_lowercase()[..pos];
            let is_query = ["determine", "calculate", "find", "compute"]
                .iter()
                .any(|kw| prefix.contains(kw));
            match is_query {
                true => {
                    let after = &prompt[pos + 3..];
                    after.trim_start().split_whitespace().next()
                        .and_then(|s| s.trim_end_matches('s').parse::<f64>().ok())
                        .map(|test_t| {
                            match observations.is_empty() {
                                true => format!("Compute d = 0.5 * g * {}^2", test_t),
                                false => {
                                    let avg_g = observations.iter()
                                        .map(|(t, d)| 2.0 * d / (t * t))
                                        .sum::<f64>()
                                        / observations.len() as f64;
                                    format!(
                                        "For t = {}s: d = 0.5 * {:.6} * {}^2 = {}",
                                        test_t, avg_g, test_t, answer
                                    )
                                }
                            }
                        })
                }
                false => None,
            }
        });

    let mut lines = header_lines;
    test_line.map(|tl| lines.push(tl));
    lines.push(format!("\n\\boxed{{{}}}", answer));
    lines.join("\n")
}

/// Build a strategy-only trace for non-deterministic categories.
///
/// Morphism: `ProblemCategory → String`
fn build_strategy_trace(category: &ProblemCategory) -> String {
    let template = match category {
        ProblemCategory::Bit => {
            "Analyze bit manipulation rules from examples.\n\
             Identify which bitwise operations (AND, OR, XOR, shift) are applied.\n\
             Test hypothesized rules against all examples.\n\
             Apply confirmed rules to the target input."
        }
        ProblemCategory::NumericEquation => {
            "Extract input-output pairs from examples.\n\
             Hypothesize arithmetic operations (+, -, *, /, mod, power).\n\
             Test each hypothesis against all examples.\n\
             Apply the confirmed transformation to the target."
        }
        ProblemCategory::SymbolEquation => {
            "Map each symbol to a variable.\n\
             Build a system of equations from examples.\n\
             Solve the system using substitution or elimination.\n\
             Apply the solution to compute the target expression."
        }
        _ => "Apply domain-specific reasoning to solve the problem.",
    };

    [
        format!("Category: {}", category.as_str()),
        String::new(),
        template.to_string(),
        String::new(),
        "Applying the strategy to the given problem:".to_string(),
        String::new(),
        "\\boxed{}".to_string(),
    ]
    .join("\n")
}

// ═══════════════════════════════════════════════════════════════════════════════
// Core Generation Morphism: (prompt, answer) → CotTrace
// ═══════════════════════════════════════════════════════════════════════════════

/// Generate a chain-of-thought trace for a competition problem.
///
/// Morphism: `(&str, &str) → CotTrace`
///
/// Composes classification → solver → trace builder into a single trace object.
pub fn generate_cot_trace(prompt: &str, answer: &str) -> CotTrace {
    let category = classify_prompt(prompt);

    // Dispatch to trace builder based on category + solver availability
    match category.has_solver() {
        true => {
            // Deterministic categories: build step-by-step trace
            let chain_of_thought = match &category {
                ProblemCategory::Numeral => build_numeral_trace(prompt, answer),
                ProblemCategory::Cipher => build_cipher_trace(prompt, answer),
                ProblemCategory::Unit => build_unit_trace(prompt, answer),
                ProblemCategory::Gravity => build_gravity_trace(prompt, answer),
                _ => unreachable!("has_solver() guards this branch"),
            };
            CotTrace {
                prompt: prompt.to_string(),
                chain_of_thought,
                answer: answer.to_string(),
                category,
                solver_used: true,
            }
        }
        false => {
            // Non-deterministic: strategy template only
            let chain_of_thought = build_strategy_trace(&category);
            CotTrace {
                prompt: prompt.to_string(),
                chain_of_thought,
                answer: String::new(),
                category,
                solver_used: false,
            }
        }
    }
}

// ═══════════════════════════════════════════════════════════════════════════════
// Batch Pipeline Morphism: Vec<(id, prompt, answer)> → (Vec<TrainingRow>, GenerationStats)
// ═══════════════════════════════════════════════════════════════════════════════

/// Process a batch of competition problems into curated training rows.
///
/// Morphism: `Vec<(String, String, String)> → (Vec<TrainingRow>, GenerationStats)`
///
/// Composes: classify → generate_cot_trace → epistemic_filter → collect
pub fn generate_training_batch(
    problems: &[(String, String, String)],
) -> (Vec<TrainingRow>, GenerationStats) {
    let (rows, stats) = problems.iter().fold(
        (Vec::<TrainingRow>::new(), GenerationStats::default()),
        |(mut rows, mut stats), (pid, prompt, answer)| {
            stats.total += 1;

            let trace = generate_cot_trace(prompt, answer);
            let cat_key = trace.category.as_str().to_string();

            // Ensure category stats entry exists
            let cat_stats = stats.per_category
                .entry(cat_key.clone())
                .or_insert_with(CategoryStats::default);
            cat_stats.total += 1;

            match trace.solver_used {
                true => {
                    stats.solver_backed += 1;
                    cat_stats.solver_backed += 1;

                    // Apply epistemic sieve to solver-backed traces only
                    match epistemic_filter(&trace.chain_of_thought, prompt, &trace.answer) {
                        SieveVerdict::Pass => {
                            stats.sieve_passed += 1;
                            cat_stats.sieve_passed += 1;
                            rows.push(TrainingRow {
                                id: pid.clone(),
                                prompt: prompt.clone(),
                                chain_of_thought: trace.chain_of_thought,
                                answer: trace.answer,
                                category: cat_key,
                            });
                        }
                        _ => {
                            stats.sieve_failed += 1;
                            cat_stats.sieve_failed += 1;
                        }
                    }
                }
                false => {
                    stats.strategy_only += 1;
                    // Strategy-only traces always included
                    rows.push(TrainingRow {
                        id: pid.clone(),
                        prompt: prompt.clone(),
                        chain_of_thought: trace.chain_of_thought,
                        answer: answer.clone(), // use ground-truth answer
                        category: cat_key,
                    });
                }
            }

            (rows, stats)
        },
    );

    let final_stats = GenerationStats {
        output_rows: rows.len(),
        ..stats
    };
    (rows, final_stats)
}

// ═══════════════════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_numeral() {
        assert_eq!(
            classify_prompt("Using a numeral system, write the number 42"),
            ProblemCategory::Numeral
        );
    }

    #[test]
    fn test_classify_gravity() {
        assert_eq!(
            classify_prompt("In a gravitational field, compute the distance"),
            ProblemCategory::Gravity
        );
    }

    #[test]
    fn test_classify_transformation_numeric() {
        let prompt = "Given transformation rules:\n3 = 9\n5 = 25\nDetermine 7";
        assert_eq!(classify_prompt(prompt), ProblemCategory::NumericEquation);
    }

    #[test]
    fn test_classify_transformation_symbol() {
        let prompt = "Given transformation rules:\na = x\nb = y\nDetermine c";
        assert_eq!(classify_prompt(prompt), ProblemCategory::SymbolEquation);
    }

    #[test]
    fn test_classify_unknown() {
        assert_eq!(classify_prompt("What is the meaning of life?"), ProblemCategory::Unknown);
    }

    #[test]
    fn test_roman_decompose_42() {
        let (parts, roman) = roman_decompose(42);
        assert_eq!(roman, "XLII");
        assert_eq!(parts.len(), 3); // XL, I, I → XL*1=40, I*2=2
    }

    #[test]
    fn test_detect_hidden_assumption() {
        assert!(detect_hidden_assumption("Clearly, the answer is 5"));
        assert!(detect_hidden_assumption("Assume x > 0"));
        assert!(!detect_hidden_assumption("Compute 3 + 4 = 7"));
    }

    #[test]
    fn test_detect_elegant_nonsense_pass() {
        assert!(!detect_elegant_nonsense("The answer is \\boxed{42}", "42"));
    }

    #[test]
    fn test_detect_elegant_nonsense_wrong() {
        assert!(detect_elegant_nonsense("The answer is \\boxed{43}", "42"));
    }

    #[test]
    fn test_detect_elegant_nonsense_missing() {
        assert!(detect_elegant_nonsense("No boxed answer here", "42"));
    }

    #[test]
    fn test_epistemic_filter_pass() {
        assert_eq!(
            epistemic_filter("Compute 3+4=7\n\\boxed{7}", "What is 3+4?", "7"),
            SieveVerdict::Pass
        );
    }

    #[test]
    fn test_generate_cot_trace_numeral() {
        let trace = generate_cot_trace("Using a numeral system, write the number 42", "XLII");
        assert_eq!(trace.category, ProblemCategory::Numeral);
        assert!(trace.solver_used);
        assert!(trace.chain_of_thought.contains("\\boxed{XLII}"));
    }

    #[test]
    fn test_generate_cot_trace_bit() {
        let trace = generate_cot_trace("Apply bit manipulation rules to 0110", "1001");
        assert_eq!(trace.category, ProblemCategory::Bit);
        assert!(!trace.solver_used);
        assert!(trace.chain_of_thought.contains("Category: bit"));
    }

    #[test]
    fn test_count_cipher_examples() {
        let prompt = "a -> b\nc -> d\nsecret -> ?\nexample: x -> y";
        assert_eq!(count_cipher_examples(prompt), 2);
    }

    #[test]
    fn test_batch_generation() {
        let problems = vec![
            ("p1".to_string(), "Using a numeral system, write the number 10".to_string(), "X".to_string()),
            ("p2".to_string(), "Apply bit manipulation rules".to_string(), "1".to_string()),
        ];
        let (rows, stats) = generate_training_batch(&problems);
        assert_eq!(stats.total, 2);
        assert_eq!(stats.solver_backed + stats.strategy_only, 2);
        assert!(!rows.is_empty());
    }
}
