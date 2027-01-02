//! --- yaml
//! title: energy_auditor
//! file_name: energy_auditor.rs
//! lambda: Meta-09
//! tower_address: ascent/theory/metas/meta_09/energy_auditor.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Thermodynamic Solvency
//! substrate: Rust
//! content_hash: 2c7c4b7261be9a373a6e2fd82a7f6ede404d44aa2c853d24c7fbaa1d68154de5
//! version: 2
//! relocated_from: ascent/algebra/lambdas/l040/energy_auditor.rs
//! relocated_date: 2026-03-22
//! ---

//! # Energy Auditor — Thermodynamic Solvency Engine (Subagent 5)
//!
//! Rust replacement for the `EnergyAuditor` class in `green_synthesis.py`.
//!
//! ## Migration Note
//!
//! This module was relocated from `ascent/algebra/lambdas/l040/` to Meta-09
//! (System Governance) because it analyzes Python source code for
//! "parasite functions" and "thermodynamic solvency". It inspects and judges
//! CODE, not mathematical objects — its input is literally lambda source code
//! (`&str`).
//!
//! Meta Test: Its input is code (lambdas) -> it observes and classifies
//! lambdas -> it is a Meta.
//!
//! Target Meta: Meta-09 (System Governance / Hammurabi), specifically
//! kernel Lambda_budget "Keeps total complexity within bounds".
//!
//! ## Mandate: Every line of code must pay for its existence.
//!
//! Core Concepts:
//! - **Parasite Functions**: Functions that consume cycles without producing
//!   useful output (no return, no side-effect, no assertion)
//! - **Massless Logic**: Code that computes without producing useful output
//! - **Waveforms of Intent**: Data flows as waves, collapsing into concrete
//!   computation only when observed (return, assert, I/O)
//!
//! ## Thermodynamic Solvency Criteria
//! - `utility_ratio >= threshold` (default 0.5)
//! - `parasite_ratio <= max_parasite` (default 0.3)
//! - No function is 100% inert unless explicitly marked as stub

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// Classification of a source line's waveform behavior.
///
/// Used in `analyze_waveforms` to categorize each line as either
/// collapsing (producing observable output) or passing through
/// (intermediate computation).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WaveformLineKind {
    /// Line collapses the waveform: return, yield, assert, raise
    Collapse,
    /// Line is intermediate computation (assignment without observation)
    Passthrough,
    /// Line is neither collapse nor passthrough (comments, defs, blanks, etc.)
    Inert,
}

/// Categories of computational intent for waveform analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum IntentCategory {
    /// Transforms data, returns result.
    PureComputation,
    /// I/O, logging, state mutation.
    SideEffect,
    /// Validates invariants.
    Assertion,
    /// Delegates to other functions.
    Orchestration,
    /// pass, ..., bare return.
    Inert,
}

/// Energy profile of a single function.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionEnergy {
    pub name: String,
    pub line_number: u32,
    pub total_statements: u32,
    pub useful_statements: u32,
    pub category: IntentCategory,
    pub is_parasite: bool,
    pub reason: String,
}

/// Metrics for data flow as waveforms through the code.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WaveformMetrics {
    /// How many data transformations collapse to useful output.
    pub collapse_count: u32,
    /// How many transformations are pure pass-through (no collapse).
    pub passthrough_count: u32,
    /// Ratio of collapsed (observed) to total waveforms.
    pub observation_ratio: f64,
}

/// Complete result of an energy audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnergyAuditResult {
    pub passed: bool,
    pub utility_ratio: f64,
    pub total_loc: u32,
    pub useful_loc: u32,
    pub parasite_functions: Vec<FunctionEnergy>,
    pub waveform_metrics: WaveformMetrics,
    /// utility per line × observation ratio.
    pub energy_density: f64,
    pub failure_reason: String,
}

// ============================================================================
// Side-effect and assertion detection
// ============================================================================

/// Known side-effect function names (lowercase).
const SIDE_EFFECT_NAMES: &[&str] = &[
    "print", "log", "logger", "write", "send", "emit", "publish", "save", "store", "update",
    "delete", "insert", "append", "extend", "pop", "remove", "clear",
];

/// Known assertion-like keywords.
#[allow(dead_code)]
const ASSERTION_PATTERNS: &[&str] = &[
    "assert ",
    "raise ",
    "assertEqual",
    "assertTrue",
    "assertFalse",
    "assertRaises",
    "assertIsNone",
    "assertIsNotNone",
];

/// Inert statement patterns.
const INERT_PATTERNS: &[&str] = &["pass", "...", "return"];

// ============================================================================
// Energy Auditor
// ============================================================================

/// SUBAGENT 5: ENERGY AUDITOR (Tier 0)
///
/// Every line of code must pay for its existence.
pub struct EnergyAuditor {
    pub utility_threshold: f64,
    pub max_parasite_ratio: f64,
    pub allow_stubs: bool,
}

impl EnergyAuditor {
    pub fn new(utility_threshold: f64, max_parasite_ratio: f64, allow_stubs: bool) -> Self {
        Self {
            utility_threshold,
            max_parasite_ratio,
            allow_stubs,
        }
    }

    /// Perform a complete energy audit on the provided Python code.
    pub fn audit(&self, code: &str) -> Result<EnergyAuditResult, String> {
        // Strip comments and blanks for LOC counting
        let lines: Vec<&str> = code
            .lines()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with('#')
            })
            .collect();
        let total_loc = lines.len() as u32;

        if total_loc == 0 {
            return Err("Void Code: zero executable lines — thermodynamic vacuum".into());
        }

        // Analyze each function
        let function_energies = self.analyze_functions(code);

        // Calculate global inert lines
        let inert_count = self.count_inert_lines(&lines);
        let useful_loc = total_loc.saturating_sub(inert_count);
        let utility_ratio = useful_loc as f64 / total_loc as f64;

        // Identify parasites
        let parasites: Vec<FunctionEnergy> = function_energies
            .iter()
            .filter(|f| f.is_parasite)
            .cloned()
            .collect();

        let parasite_ratio = if !function_energies.is_empty() {
            parasites.len() as f64 / function_energies.len() as f64
        } else {
            0.0
        };

        // Calculate waveform metrics
        let waveform_metrics = self.analyze_waveforms(code);

        // Determine pass/fail via first-matching failure criterion
        let (passed, failure_reason) = match () {
            _ if utility_ratio < self.utility_threshold => (
                false,
                format!(
                    "Low Energy Density: utility_ratio={:.2} < threshold={:.2}",
                    utility_ratio, self.utility_threshold,
                ),
            ),
            _ if parasite_ratio > self.max_parasite_ratio => (
                false,
                format!(
                    "Thermodynamic Insolvency: parasite_ratio={:.2} exceeds limit={:.2}",
                    parasite_ratio, self.max_parasite_ratio,
                ),
            ),
            _ if !parasites.is_empty() && !self.allow_stubs => {
                let names: Vec<&str> = parasites.iter().map(|p| p.name.as_str()).collect();
                (
                    false,
                    format!("Parasite functions detected: {}", names.join(", ")),
                )
            }
            _ => (true, String::new()),
        };

        let energy_density = utility_ratio * waveform_metrics.observation_ratio;

        Ok(EnergyAuditResult {
            passed,
            utility_ratio,
            total_loc,
            useful_loc,
            parasite_functions: parasites,
            waveform_metrics,
            energy_density,
            failure_reason,
        })
    }

    /// Analyze all functions in the code for their energy profiles.
    fn analyze_functions(&self, code: &str) -> Vec<FunctionEnergy> {
        let mut energies = Vec::new();

        // Regex to find function definitions
        let func_re = regex::Regex::new(r"(?m)^[ \t]*(?:async\s+)?def\s+(\w+)\s*\(").unwrap();

        for cap in func_re.captures_iter(code) {
            let name = cap[1].to_string();
            let match_start = cap.get(0).unwrap().start();
            let line_number = code[..match_start].matches('\n').count() as u32 + 1;

            // Extract function body (heuristic: until next def or end of file)
            let body = self.extract_function_body(code, match_start);
            let energy = self.analyze_function_body(&name, line_number, &body);
            energies.push(energy);
        }

        energies
    }

    /// Extract a function body (heuristic: indented block after def).
    fn extract_function_body(&self, code: &str, def_start: usize) -> Vec<String> {
        let lines: Vec<&str> = code[def_start..].lines().collect();
        let mut body = Vec::new();

        if lines.is_empty() {
            return body;
        }

        // Skip the def line itself
        let mut found_body = false;
        let mut base_indent = 0;

        for (i, line) in lines.iter().enumerate() {
            if i == 0 {
                continue; // Skip def line
            }

            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }

            let indent = line.len() - line.trim_start().len();

            if !found_body {
                base_indent = indent;
                found_body = true;
            }

            // If we hit a line with less or equal indent to the def, stop
            if found_body && indent < base_indent && !trimmed.is_empty() {
                break;
            }

            if found_body {
                body.push(trimmed.to_string());
            }
        }

        body
    }

    /// Analyze a function body for its energy profile.
    fn analyze_function_body(
        &self,
        name: &str,
        line_number: u32,
        body: &[String],
    ) -> FunctionEnergy {
        let total_statements = body.len() as u32;
        let mut useful_statements = 0u32;
        let mut has_return = false;
        let mut has_side_effect = false;
        let mut has_assertion = false;
        let mut is_all_inert = true;

        for stmt in body {
            let lower = stmt.to_lowercase();

            // Check for return with value
            if stmt.starts_with("return ") && stmt.len() > 7 {
                has_return = true;
                useful_statements += 1;
                is_all_inert = false;
                continue;
            }

            // Check for raise
            if stmt.starts_with("raise ") {
                has_assertion = true;
                useful_statements += 1;
                is_all_inert = false;
                continue;
            }

            // Check for assert
            if stmt.starts_with("assert ") || stmt.starts_with("assert(") {
                has_assertion = true;
                useful_statements += 1;
                is_all_inert = false;
                continue;
            }

            // Check for inert
            if INERT_PATTERNS.contains(&stmt.as_str()) {
                continue;
            }

            // Docstring (triple quotes)
            if stmt.starts_with("\"\"\"") || stmt.starts_with("'''") {
                continue;
            }

            // Check for side effects
            if SIDE_EFFECT_NAMES.iter().any(|se| lower.contains(se)) {
                has_side_effect = true;
                useful_statements += 1;
                is_all_inert = false;
                continue;
            }

            // Assignment or expression
            useful_statements += 1;
            is_all_inert = false;
        }

        // Determine category via priority-ordered signal matching
        let category = match (is_all_inert, has_return, has_side_effect, has_assertion) {
            (true, _, _, _) => IntentCategory::Inert,
            (_, true, _, _) => IntentCategory::PureComputation,
            (_, _, true, _) => IntentCategory::SideEffect,
            (_, _, _, true) => IntentCategory::Assertion,
            _ => IntentCategory::Orchestration,
        };

        let is_parasite = is_all_inert || (!has_return && !has_side_effect && !has_assertion);

        let reason = if is_parasite {
            if is_all_inert {
                "Body is entirely inert (pass/...)".to_string()
            } else {
                "No return, no side-effect, no assertion — massless logic".to_string()
            }
        } else {
            String::new()
        };

        FunctionEnergy {
            name: name.to_string(),
            line_number,
            total_statements,
            useful_statements,
            category,
            is_parasite,
            reason,
        }
    }

    /// Count inert lines (pass, ..., bare return, docstrings).
    fn count_inert_lines(&self, lines: &[&str]) -> u32 {
        let mut count = 0u32;
        let mut in_docstring = false;

        for line in lines {
            let stripped = line.trim();

            // Track docstrings: classify delimiter lines by state
            if stripped.starts_with("\"\"\"") || stripped.starts_with("'''") {
                let is_single_line =
                    stripped.matches("\"\"\"").count() >= 2 || stripped.matches("'''").count() >= 2;
                match (in_docstring, is_single_line) {
                    // Closing delimiter of a multi-line docstring
                    (true, _) => in_docstring = false,
                    // Single-line docstring (e.g., """text""")
                    (false, true) => {}
                    // Opening delimiter of a multi-line docstring
                    (false, false) => in_docstring = true,
                }
                count += 1;
                continue;
            }

            if in_docstring {
                count += 1;
                continue;
            }

            if INERT_PATTERNS.contains(&stripped) {
                count += 1;
            }
        }

        count
    }

    /// Classify a single trimmed source line into its waveform kind.
    fn classify_waveform_line(trimmed: &str) -> WaveformLineKind {
        match () {
            // Return with value collapses the waveform
            _ if trimmed.starts_with("return ") && trimmed.len() > 7 => WaveformLineKind::Collapse,
            // Yield collapses (partial observation)
            _ if trimmed.starts_with("yield ") || trimmed.starts_with("yield from ") => {
                WaveformLineKind::Collapse
            }
            // Assert collapses (truth observation)
            _ if trimmed.starts_with("assert ") || trimmed.starts_with("assert(") => {
                WaveformLineKind::Collapse
            }
            // Raise collapses (exception observation)
            _ if trimmed.starts_with("raise ") => WaveformLineKind::Collapse,
            // Assignment without return is passthrough
            _ if trimmed.contains(" = ")
                && !trimmed.starts_with('#')
                && !trimmed.starts_with("def ")
                && !trimmed.starts_with("class ") =>
            {
                WaveformLineKind::Passthrough
            }
            _ => WaveformLineKind::Inert,
        }
    }

    /// Analyze data flow as waveforms of intent.
    fn analyze_waveforms(&self, code: &str) -> WaveformMetrics {
        let mut collapse_count = 0u32;
        let mut passthrough_count = 0u32;

        for line in code.lines() {
            let trimmed = line.trim();
            match Self::classify_waveform_line(trimmed) {
                WaveformLineKind::Collapse => collapse_count += 1,
                WaveformLineKind::Passthrough => passthrough_count += 1,
                WaveformLineKind::Inert => {}
            }
        }

        let total = collapse_count + passthrough_count;
        let observation_ratio = if total > 0 {
            collapse_count as f64 / total as f64
        } else {
            1.0
        };

        WaveformMetrics {
            collapse_count,
            passthrough_count,
            observation_ratio,
        }
    }
}

impl Default for EnergyAuditor {
    fn default() -> Self {
        Self::new(0.5, 0.3, true)
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_audit_good_code() {
        let code = r#"
def compute(x):
    result = x * 2
    return result

def transform(data):
    processed = [compute(d) for d in data]
    return processed
"#;
        let auditor = EnergyAuditor::default();
        let result = auditor.audit(code).unwrap();
        assert!(
            result.passed,
            "Good code should pass: {}",
            result.failure_reason
        );
        assert!(result.utility_ratio > 0.5);
        assert!(result.parasite_functions.is_empty());
    }

    #[test]
    fn test_audit_parasite_detection() {
        let code = r#"
def stub_function():
    pass

def another_stub():
    ...

def useful():
    return 42
"#;
        let auditor = EnergyAuditor::default();
        let result = auditor.audit(code).unwrap();
        assert_eq!(
            result.parasite_functions.len(),
            2,
            "Should detect 2 parasites"
        );
        assert!(result
            .parasite_functions
            .iter()
            .any(|p| p.name == "stub_function"));
        assert!(result
            .parasite_functions
            .iter()
            .any(|p| p.name == "another_stub"));
    }

    #[test]
    fn test_audit_empty_code() {
        let auditor = EnergyAuditor::default();
        assert!(auditor.audit("").is_err());
        assert!(auditor.audit("# just a comment").is_err());
    }

    #[test]
    fn test_audit_strict_mode() {
        let code = "def stub():\n    pass\n\ndef real():\n    return 1\n";
        let strict = EnergyAuditor::new(0.5, 0.3, false); // no stubs allowed
        let result = strict.audit(code).unwrap();
        // In strict mode, parasites should cause failure if detected
        if !result.parasite_functions.is_empty() {
            assert!(!result.passed, "Strict mode should fail on parasites");
            assert!(
                result.failure_reason.contains("Parasite")
                    || result.failure_reason.contains("parasite")
            );
        }
    }

    #[test]
    fn test_waveform_analysis() {
        let code = r#"
x = 1
y = 2
z = x + y
return z
assert z > 0
"#;
        let auditor = EnergyAuditor::default();
        let wf = auditor.analyze_waveforms(code);
        assert!(
            wf.collapse_count >= 2,
            "Should count return + assert as collapses"
        );
        assert!(
            wf.passthrough_count >= 2,
            "Should count assignments as passthroughs"
        );
        assert!(wf.observation_ratio > 0.0 && wf.observation_ratio < 1.0);
    }

    #[test]
    fn test_function_with_side_effects() {
        let code = r#"
def log_result(data):
    logger.info("processing")
    print(data)
"#;
        let auditor = EnergyAuditor::default();
        let functions = auditor.analyze_functions(code);
        assert!(!functions.is_empty());
        assert_eq!(functions[0].category, IntentCategory::SideEffect);
        assert!(!functions[0].is_parasite);
    }

    #[test]
    fn test_inert_line_counting() {
        let lines = vec!["pass", "...", "return", "x = 1", "print(x)"];
        let auditor = EnergyAuditor::default();
        let count = auditor.count_inert_lines(&lines);
        assert_eq!(count, 3, "pass, ..., and bare return are inert");
    }

    #[test]
    fn test_energy_density_calculation() {
        let code = r#"
def foo():
    x = compute()
    return x
"#;
        let auditor = EnergyAuditor::default();
        let result = auditor.audit(code).unwrap();
        assert!(result.energy_density > 0.0 && result.energy_density <= 1.0);
    }
}
