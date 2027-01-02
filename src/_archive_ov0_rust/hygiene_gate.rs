// --- yaml
// title: hella
// file_name: omega_engine_hella.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_hella.rs
// status: Diamond
// invariance_level: Tier 3
// logic_system: Hygiene & Verification
// substrate: Rust
// lambda: L108
// tower_address: ascent/lambdas/l108/hella.rs
// ---

//! # Hella Engine — The Maid (T005)
//!
//! Rust replacement for `application/services/hella.py`.
//! Enforces code hygiene: unused import detection and YAML frontmatter validation.
//!
//! ## Capabilities
//! 1. **Unused Import Detection** — regex-based analysis for Python files
//! 2. **YAML Frontmatter Validation** — parses `---` delimited YAML blocks
//! 3. **Cleaning Report** — structured output with issue categorization
//!
//! Unlike the Python version (which used `ast.parse`), this uses
//! regex-based import extraction and `aho_corasick` for name resolution,
//! which is faster and doesn't require a Python AST library.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::Path;

// ============================================================================
// Data types
// ============================================================================

/// A detected hygiene issue in a source file.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct HygieneIssue {
    /// Path to the file containing the issue.
    pub file_path: String,
    /// 1-based line number of the issue.
    pub line_number: u32,
    /// Category of issue (e.g., "UnusedImport", "InvalidYAML").
    pub issue_type: String,
    /// Human-readable explanation.
    pub description: String,
}

/// Result of a cleaning session.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CleaningReport {
    /// Path to the file that was checked or cleaned.
    pub target: String,
    /// List of detected hygiene issues.
    pub issues: Vec<HygieneIssue>,
    /// True if auto-cleaning was performed (vs. check-only).
    pub cleaned: bool,
    /// Summary of the cleaning operation.
    pub message: String,
}

impl CleaningReport {
    /// Return the number of issues detected.
    pub fn issue_count(&self) -> usize {
        self.issues.len()
    }

    /// Return true if no issues were detected.
    pub fn is_clean(&self) -> bool {
        self.issues.is_empty()
    }
}

// ============================================================================
// Hella Engine
// ============================================================================

/// HELLA ENGINE (T005) — The Maid.
///
/// Enforces code hygiene by detecting unused imports and validating
/// YAML frontmatter blocks. Operates as a fast T1 filter.
pub struct HellaEngine;

impl HellaEngine {
    pub fn new() -> Self {
        HellaEngine
    }

    /// Check file content for hygiene issues.
    ///
    /// Runs unused import detection (for Python) and YAML frontmatter validation.
    pub fn check_content(&self, file_path: &str, content: &str) -> Result<CleaningReport, String> {
        let mut issues = Vec::new();

        // 1. Unused Imports (Python files)
        if file_path.ends_with(".py") {
            let unused = self.find_unused_imports(content);
            for (name, lineno) in unused {
                issues.push(HygieneIssue {
                    file_path: file_path.to_string(),
                    line_number: lineno,
                    issue_type: "UnusedImport".to_string(),
                    description: format!("Import '{}' appears unused.", name),
                });
            }
        }

        // 2. YAML Frontmatter Check
        if content.starts_with("\"\"\"\\n--- yaml")
            || content.starts_with("\"\"\"\\n---")
            || content.contains("\n--- yaml\n")
            || content.contains("--- yaml")
        {
            let yaml_issues = self.check_frontmatter(content, file_path);
            issues.extend(yaml_issues);
        }

        let msg = format!("Found {} hygiene issues.", issues.len());
        Ok(CleaningReport {
            target: file_path.to_string(),
            issues,
            cleaned: false,
            message: msg,
        })
    }

    /// Check a file on disk for hygiene issues.
    pub fn check_file(&self, file_path: &Path) -> Result<CleaningReport, String> {
        if !file_path.exists() {
            return Err(format!("Target not found: {}", file_path.display()));
        }

        let content =
            std::fs::read_to_string(file_path).map_err(|e| format!("Read error: {}", e))?;

        self.check_content(&file_path.display().to_string(), &content)
    }

    /// Find unused imports via regex-based analysis.
    ///
    /// Logic:
    /// 1. Collect all imported names and their line numbers.
    /// 2. Collect all used names (identifiers in non-import lines).
    /// 3. Subtract used from imported to find unused.
    pub fn find_unused_imports(&self, content: &str) -> Vec<(String, u32)> {
        let mut imports: HashMap<String, u32> = HashMap::new();
        let mut used_names: HashSet<String> = HashSet::new();
        let import_re = regex::Regex::new(r"^\s*(?:from\s+\S+\s+)?import\s+(.+)$").unwrap();
        let from_re = regex::Regex::new(r"^\s*from\s+(\S+)\s+import").unwrap();
        let name_re = regex::Regex::new(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b").unwrap();

        for (i, line) in content.lines().enumerate() {
            let lineno = (i + 1) as u32;
            let stripped = line.trim();

            // Skip comments and empty lines
            if stripped.is_empty() || stripped.starts_with('#') {
                continue;
            }

            // Skip `from __future__ import ...` entirely
            if let Some(from_caps) = from_re.captures(stripped) {
                if &from_caps[1] == "__future__" {
                    continue;
                }
            }

            // Check if this is an import line
            if let Some(caps) = import_re.captures(stripped) {
                let import_list = &caps[1];
                // Parse import names: "import foo, bar as baz"
                for part in import_list.split(',') {
                    let part = part.trim();
                    if part.is_empty() || part == "*" {
                        continue;
                    }
                    // Handle "as" aliases
                    let name = if let Some(alias_pos) = part.find(" as ") {
                        part[alias_pos + 4..].trim()
                    } else {
                        // For "import foo.bar.baz", the bound name is "foo"
                        if !stripped.starts_with("from") && part.contains('.') {
                            part.split('.').next().unwrap_or(part)
                        } else {
                            part.split('.').next_back().unwrap_or(part)
                        }
                    };

                    let name = name.trim().to_string();
                    if name == "__future__" || name.is_empty() {
                        continue;
                    }
                    // Handle parenthesized imports — skip partial lines
                    if name.starts_with('(') || name.ends_with(')') || name.ends_with('\\') {
                        continue;
                    }
                    imports.insert(name, lineno);
                }
            } else {
                // Non-import line: collect all identifier usages
                for cap in name_re.captures_iter(stripped) {
                    used_names.insert(cap[1].to_string());
                }
            }
        }

        // Filter unused
        let mut unused: Vec<(String, u32)> = Vec::new();
        for (name, lineno) in &imports {
            if !used_names.contains(name) {
                unused.push((name.clone(), *lineno));
            }
        }

        // Sort by line number for deterministic output
        unused.sort_by_key(|(_, l)| *l);
        unused
    }

    /// Validate YAML frontmatter block.
    ///
    /// Extracts the block between the first pair of `---` delimiters
    /// and attempts to parse it.
    pub fn check_frontmatter(&self, content: &str, file_path: &str) -> Vec<HygieneIssue> {
        let mut issues = Vec::new();

        // Find --- delimiters (may be inside docstrings)
        if let Some(start) = content.find("---") {
            if let Some(end_offset) = content[start + 3..].find("---") {
                let yaml_block = &content[start + 3..start + 3 + end_offset];

                // Count lines before start for accurate line numbers
                let lines_before = content[..start].matches('\n').count() as u32 + 1;

                match serde_yaml::from_str::<serde_yaml::Value>(yaml_block) {
                    Ok(_) => {} // Valid YAML
                    Err(e) => {
                        issues.push(HygieneIssue {
                            file_path: file_path.to_string(),
                            line_number: lines_before,
                            issue_type: "InvalidYAML".to_string(),
                            description: format!("Frontmatter YAML error: {}", e),
                        });
                    }
                }
            }
        }

        issues
    }
}

impl Default for HellaEngine {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_find_unused_imports_basic() {
        let code = r#"
import os
import sys
from pathlib import Path

x = Path(".")
print(x)
"#;
        let engine = HellaEngine::new();
        let unused = engine.find_unused_imports(code);
        let names: Vec<&str> = unused.iter().map(|(n, _)| n.as_str()).collect();
        assert!(names.contains(&"os"), "os should be unused: {:?}", names);
        assert!(names.contains(&"sys"), "sys should be unused: {:?}", names);
        assert!(!names.contains(&"Path"), "Path is used: {:?}", names);
    }

    #[test]
    fn test_find_unused_imports_with_alias() {
        let code = r#"
import numpy as np
import pandas as pd

x = np.array([1, 2, 3])
"#;
        let engine = HellaEngine::new();
        let unused = engine.find_unused_imports(code);
        let names: Vec<&str> = unused.iter().map(|(n, _)| n.as_str()).collect();
        assert!(names.contains(&"pd"), "pd should be unused: {:?}", names);
        assert!(!names.contains(&"np"), "np is used: {:?}", names);
    }

    #[test]
    fn test_find_unused_imports_future_excluded() {
        let code = r#"
from __future__ import annotations
import os
"#;
        let engine = HellaEngine::new();
        let unused = engine.find_unused_imports(code);
        let names: Vec<&str> = unused.iter().map(|(n, _)| n.as_str()).collect();
        assert!(
            !names.contains(&"annotations"),
            "__future__ imports excluded"
        );
        assert!(names.contains(&"os"), "os should be unused");
    }

    #[test]
    fn test_valid_yaml_frontmatter() {
        let content = "---\ntitle: test_module\nstatus: Diamond\n---\nprint('hello')\n";
        let engine = HellaEngine::new();
        let issues = engine.check_frontmatter(content, "test.py");
        assert!(
            issues.is_empty(),
            "Valid YAML should produce 0 issues: {:?}",
            issues
        );
    }

    #[test]
    fn test_invalid_yaml_frontmatter() {
        let content = r#"---
title: test
status: [invalid yaml {{{{
---
"#;
        let engine = HellaEngine::new();
        let issues = engine.check_frontmatter(content, "test.py");
        assert!(!issues.is_empty(), "Invalid YAML should produce issues");
        assert_eq!(issues[0].issue_type, "InvalidYAML");
    }

    #[test]
    fn test_check_content_clean_file() {
        let code = r#"
import os

path = os.path.join("a", "b")
print(path)
"#;
        let engine = HellaEngine::new();
        let report = engine.check_content("test.py", code).unwrap();
        assert!(
            report.is_clean(),
            "File with all imports used should be clean"
        );
        assert_eq!(report.issue_count(), 0);
    }

    #[test]
    fn test_check_content_with_issues() {
        let code = r#"
import os
import sys
import json

data = json.loads("{}")
"#;
        let engine = HellaEngine::new();
        let report = engine.check_content("test.py", code).unwrap();
        assert!(!report.is_clean());
        assert_eq!(report.issue_count(), 2); // os and sys unused
    }

    #[test]
    fn test_cleaning_report_methods() {
        let report = CleaningReport {
            target: "test.py".to_string(),
            issues: vec![HygieneIssue {
                file_path: "test.py".to_string(),
                line_number: 1,
                issue_type: "UnusedImport".to_string(),
                description: "Import 'os' appears unused.".to_string(),
            }],
            cleaned: false,
            message: "Found 1 hygiene issues.".to_string(),
        };
        assert_eq!(report.issue_count(), 1);
        assert!(!report.is_clean());
    }

    #[test]
    fn test_non_python_file_skips_import_check() {
        let engine = HellaEngine::new();
        let report = engine
            .check_content("test.rs", "use std::io;\nfn main() {}")
            .unwrap();
        // Rust files skip Python import detection
        assert!(report.issues.iter().all(|i| i.issue_type != "UnusedImport"));
    }
}
