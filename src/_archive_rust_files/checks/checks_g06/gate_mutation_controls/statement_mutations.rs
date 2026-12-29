//! Statement mutations of one Lean module that must fail to compile.
//!
//! A table (JSON, under `data/`) lists mutations of a Lean source: each replaces one
//! anchored piece of text so that a definition, a theorem statement, a hypothesis or a
//! fixture changes and the statement becomes false. A mutation that still compiles means
//! the theorem did not carry the content it claims.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown:
//! * `decide`: the first error is a `decide` failure in that declaration, so the kernel
//!   evaluated the mutated finite statement to false.
//! * `refute`: the table holds `example (H : <mutated statement, quantified>) : False`
//!   with a counterexample; all refutations are appended to the unmutated module and must
//!   compile with no `sorry`. This shows the mutated statement is false, independently of
//!   why the mutated proof script stops.
//!
//! What this code checks without Lean: the table is well paired and every anchor occurs
//! exactly once in the source. What needs Lean (`lake env lean` on a copy in a temporary
//! directory; the repository source is never written): that the original compiles, that
//! the refutations compile, and that each mutant fails at the named declaration. Those
//! runs are gated by `OMEGA_TEST_LEAN_MUTATIONS=1`. Nothing here shows that the list of
//! mutations is complete.

use super::support::{count_occurrences, is_py_space, run_captured, split_lines, universal_newlines, Finished, TempDir};
use codex_check_common::repo_root;
use serde_json::Value;
use std::collections::BTreeSet;
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;

/// The environment gate of the real-Lean mutation tests.
pub const LEAN_MUTATIONS_ENV: &str = "OMEGA_TEST_LEAN_MUTATIONS";
/// Seconds allowed for one `lake env lean` run.
pub const COMPILE_TIMEOUT_SECS: u64 = 900;
/// Lean runs in parallel.
pub const WORKERS: usize = 4;

/// Whether `OMEGA_TEST_LEAN_MUTATIONS=1`.
pub fn lean_mutations_enabled() -> bool {
    std::env::var(LEAN_MUTATIONS_ENV).as_deref() == Ok("1")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mutation {
    pub label: String,
    /// Text that occurs exactly once in the source.
    pub old: String,
    pub new: String,
    /// Declaration of the first compile error.
    pub declaration: String,
    /// `decide` or `refute`.
    pub kind: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutationSet {
    /// Lean source, relative to the repository root.
    pub source: String,
    /// The closing `end <namespace>` line the refutations are put in front of.
    pub end_marker: String,
    /// File name of a compiled copy.
    pub mutant_file: String,
    /// Line prefixes that start a declaration, tried in this order.
    pub declaration_prefixes: Vec<String>,
    pub mutations: Vec<Mutation>,
    /// Label and Lean text, in table order.
    pub refutations: Vec<(String, String)>,
}

impl MutationSet {
    pub fn parse(json: &str) -> Result<MutationSet, String> {
        let v: Value = serde_json::from_str(json).map_err(|e| format!("mutation table: {e}"))?;
        let text = |v: &Value, key: &str| -> Result<String, String> {
            v[key].as_str().map(str::to_string).ok_or_else(|| format!("mutation table: missing string `{key}`"))
        };
        let list = |key: &str| -> Result<&Vec<Value>, String> {
            v[key].as_array().ok_or_else(|| format!("mutation table: missing array `{key}`"))
        };
        let mut mutations = Vec::new();
        for m in list("mutations")? {
            mutations.push(Mutation {
                label: text(m, "label")?,
                old: text(m, "old")?,
                new: text(m, "new")?,
                declaration: text(m, "declaration")?,
                kind: text(m, "kind")?,
            });
        }
        let mut refutations = Vec::new();
        for r in list("refutations")? {
            refutations.push((text(r, "label")?, text(r, "text")?));
        }
        let mut declaration_prefixes = Vec::new();
        for p in list("declaration_prefixes")? {
            declaration_prefixes.push(p.as_str().ok_or("mutation table: prefix is not a string")?.to_string());
        }
        Ok(MutationSet {
            source: text(&v, "source")?,
            end_marker: text(&v, "end_marker")?,
            mutant_file: text(&v, "mutant_file")?,
            declaration_prefixes,
            mutations,
            refutations,
        })
    }

    /// The table for `fm/lean/Math/WitnessedDifference/GammaReconciliation.lean`.
    pub fn gamma_reconciliation() -> MutationSet {
        MutationSet::parse(include_str!("../data/gamma_reconciliation_mutations.json"))
            .expect("data/gamma_reconciliation_mutations.json")
    }

    /// The table for `fm/lean/Math/WitnessedDifference/DropOneImports.lean`.
    pub fn drop_one_imports() -> MutationSet {
        MutationSet::parse(include_str!("../data/drop_one_imports_mutations.json"))
            .expect("data/drop_one_imports_mutations.json")
    }

    /// The unmutated source text (line ends read as `\n`).
    pub fn original(&self) -> Result<String, String> {
        let path = repo_root().join(&self.source);
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(universal_newlines(&text))
    }

    /// Faults of the table itself: a kind other than `decide` or `refute`, a `refute`
    /// mutation without a refutation, a `decide` mutation with one, a refutation of no
    /// mutation, or a repeated label.
    pub fn pairing_errors(&self) -> Vec<String> {
        let mut errors = Vec::new();
        let refuted: BTreeSet<&str> = self.refutations.iter().map(|(l, _)| l.as_str()).collect();
        let mut labels = BTreeSet::new();
        for m in &self.mutations {
            if !labels.insert(m.label.as_str()) {
                errors.push(format!("{}: repeated mutation label", m.label));
            }
            if m.kind != "decide" && m.kind != "refute" {
                errors.push(format!("{}: kind {:?} is neither decide nor refute", m.label, m.kind));
            }
            if (m.kind == "refute") != refuted.contains(m.label.as_str()) {
                errors.push(format!("{}: kind {} but refutation present = {}", m.label, m.kind, m.kind != "refute"));
            }
        }
        if refuted.len() != self.refutations.len() {
            errors.push("repeated refutation label".to_string());
        }
        for label in &refuted {
            if !labels.contains(label) {
                errors.push(format!("{label}: refutation of no mutation"));
            }
        }
        errors
    }

    /// Labels whose `old` text does not occur exactly once in `original`, with the count.
    pub fn anchor_errors(&self, original: &str) -> Vec<String> {
        self.mutations
            .iter()
            .filter_map(|m| {
                let n = count_occurrences(original, &m.old);
                (n != 1).then(|| format!("{}: anchor occurs {n} times", m.label))
            })
            .collect()
    }

    /// Label and mutated source of every mutation (first occurrence replaced).
    pub fn mutants(&self, original: &str) -> Vec<(String, String)> {
        self.mutations.iter().map(|m| (m.label.clone(), original.replacen(&m.old, &m.new, 1))).collect()
    }

    /// All refutations joined by a newline, in table order.
    pub fn refutation_block(&self) -> String {
        self.refutations.iter().map(|(_, t)| t.as_str()).collect::<Vec<_>>().join("\n")
    }

    /// The original with the refutation block placed before the closing marker, which must
    /// occur exactly once.
    pub fn with_refutations(&self, original: &str) -> Result<String, String> {
        let n = count_occurrences(original, &self.end_marker);
        if n != 1 {
            return Err(format!("{:?} occurs {n} times in {}", self.end_marker, self.source));
        }
        let block = format!("{}\n{}", self.refutation_block(), self.end_marker);
        Ok(original.replacen(&self.end_marker, &block, 1))
    }

    /// Compile one text with `lake env lean` from the repository root. The text is written
    /// to a new directory under the system temporary directory, removed afterwards.
    pub fn compile(&self, text: &str) -> Result<Finished, String> {
        let tmp = TempDir::new("omega-statement-mutant-")?;
        let path = tmp.path().join(&self.mutant_file);
        std::fs::write(&path, text.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut cmd = Command::new("lake");
        cmd.arg("env").arg("lean").arg(&path).current_dir(repo_root());
        run_captured(&mut cmd, Some(Duration::from_secs(COMPILE_TIMEOUT_SECS)))
    }

    /// Compile several texts, `WORKERS` at a time; results in input order.
    pub fn compile_all(&self, texts: &[String]) -> Vec<Result<Finished, String>> {
        let next = Mutex::new(0usize);
        let results: Mutex<Vec<Option<Result<Finished, String>>>> = Mutex::new(vec![None; texts.len()]);
        std::thread::scope(|scope| {
            for _ in 0..WORKERS.min(texts.len()) {
                scope.spawn(|| loop {
                    let i = {
                        let mut n = next.lock().unwrap();
                        let i = *n;
                        *n += 1;
                        i
                    };
                    if i >= texts.len() {
                        break;
                    }
                    let result = self.compile(&texts[i]);
                    results.lock().unwrap()[i] = Some(result);
                });
            }
        });
        results.into_inner().unwrap().into_iter().map(|r| r.expect("every text compiled")).collect()
    }

    /// Why one mutant's compile result is not the expected failure; `None` when it failed
    /// with its first error inside the named declaration (and, for `decide`, on a `decide`
    /// that evaluated the proposition to false).
    pub fn mutant_fault(&self, mutation: &Mutation, mutated: &str, result: &Finished) -> Option<String> {
        if result.returncode == 0 {
            return Some(format!("{} still compiles", mutation.label));
        }
        let output = result.output();
        let Some((line_no, line)) = first_error(&output) else {
            return Some(format!("{}: no error line in the output", mutation.label));
        };
        let landed = declaration_at(mutated, line_no, &self.declaration_prefixes);
        if landed.as_deref() != Some(mutation.declaration.as_str()) {
            return Some(format!(
                "{}: first error in {:?}, expected {:?}: {line}",
                mutation.label, landed, mutation.declaration
            ));
        }
        if mutation.kind == "decide" && !line.contains("`decide` proved that the proposition") {
            return Some(format!("{}: first error is not a decide refutation: {line}", mutation.label));
        }
        None
    }

    /// Runs Lean. Compile every mutant and list the mutations that did not fail as stated
    /// (empty when all did). `Err` when an anchor is missing or a compile could not be run.
    pub fn mutation_faults(&self, original: &str) -> Result<Vec<String>, String> {
        let anchors = self.anchor_errors(original);
        if !anchors.is_empty() {
            return Err(anchors.join("; "));
        }
        let mutants = self.mutants(original);
        let texts: Vec<String> = mutants.iter().map(|(_, t)| t.clone()).collect();
        let mut faults = Vec::new();
        for ((mutation, text), result) in self.mutations.iter().zip(&texts).zip(self.compile_all(&texts)) {
            match result {
                Ok(done) => faults.extend(self.mutant_fault(mutation, text, &done)),
                Err(e) => return Err(format!("{}: {e}", mutation.label)),
            }
        }
        Ok(faults)
    }
}

/// The declaration name on `line` when it starts with one of `prefixes` followed by white
/// space: the run of non-space characters after it (possibly empty).
fn declaration_start(line: &str, prefixes: &[String]) -> Option<String> {
    for prefix in prefixes {
        let Some(rest) = line.strip_prefix(prefix.as_str()) else { continue };
        let after = rest.trim_start_matches(is_py_space);
        if after.len() == rest.len() {
            continue;
        }
        let end = after.find(is_py_space).unwrap_or(after.len());
        return Some(after[..end].to_string());
    }
    None
}

/// Name of the declaration that contains 1-based line `line_no`: the nearest line at or
/// above it that starts a declaration.
pub fn declaration_at(text: &str, line_no: usize, prefixes: &[String]) -> Option<String> {
    let lines = split_lines(text);
    let last = line_no.min(lines.len());
    lines[..last].iter().rev().find_map(|line| declaration_start(line, prefixes))
}

/// Line number and text of the first output line that holds `:<line>:<column>: error`.
pub fn first_error(output: &str) -> Option<(usize, &str)> {
    split_lines(output).into_iter().find_map(|line| error_line_number(line).map(|n| (n, line)))
}

/// `:(\d+):\d+: error` anywhere in `line`: the first group of the leftmost match.
fn error_line_number(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b != b':' {
            continue;
        }
        let digits = |from: usize| bytes[from..].iter().take_while(|c| c.is_ascii_digit()).count();
        let first = digits(i + 1);
        if first == 0 || bytes.get(i + 1 + first) != Some(&b':') {
            continue;
        }
        let second_at = i + 1 + first + 1;
        let second = digits(second_at);
        if second == 0 || !line[second_at + second..].starts_with(": error") {
            continue;
        }
        return line[i + 1..i + 1 + first].parse().ok();
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prefixes() -> Vec<String> {
        ["theorem", "def", "@[reducible] def"].iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn declaration_is_the_nearest_start_above() {
        let text = "def a : Nat := 1\n\ntheorem b (n : Nat) :\n    n = n := by\n  rfl\n@[reducible] def c := 2\n";
        assert_eq!(declaration_at(text, 1, &prefixes()).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 2, &prefixes()).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 5, &prefixes()).as_deref(), Some("b"));
        assert_eq!(declaration_at(text, 6, &prefixes()).as_deref(), Some("c"));
        assert_eq!(declaration_at(text, 99, &prefixes()).as_deref(), Some("c"));
        assert_eq!(declaration_at("  theorem indented : True := trivial\n", 1, &prefixes()), None);
        assert_eq!(declaration_at("theorems x\n", 1, &prefixes()), None);
        assert_eq!(declaration_at(text, 0, &prefixes()), None);
    }

    #[test]
    fn first_error_reads_the_line_number() {
        let out = "x.lean:3:1: warning: unused\nC:\\t\\x.lean:12:4: error: `decide` proved that the proposition\nx.lean:20:0: error: y\n";
        let (n, line) = first_error(out).unwrap();
        assert_eq!(n, 12);
        assert!(line.contains("`decide` proved"));
        assert_eq!(first_error("error: no position\n:1: error\n"), None);
    }
}
