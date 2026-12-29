//! Statement-mutation suites whose every mutant names where its first error must land.
//!
//! Built on `checks_g09::lean_mutation` (temporary directories, captured runs, the
//! `OMEGA_TEST_LEAN_MUTATIONS` gate). A [`Suite`] holds one Lean module, a table of mutations
//! and a table of refutations:
//!
//! * a mutation is a one-place text edit that makes a statement false, with the declaration
//!   in which the first compile error must lie and the kind of evidence:
//!   - `decide`: the first error is a `decide` failure in that declaration, so the kernel
//!     evaluated the mutated finite statement to false;
//!   - `refute`: the refutation table holds `example (H : <mutated statement>) : False` with
//!     a counterexample; all refutations are appended to the unmutated module and must
//!     compile with no `sorry`. That shows the mutated statement is false, independently of
//!     why the mutated proof script stops.
//!
//! What a pass of the compiling checks shows: the unmutated module compiles; every refutation
//! compiles against it; every mutant fails with its first error in the named declaration (and,
//! for `decide`, with Lean's "`decide` proved that the proposition ... is false" message). It
//! does not show that the mutations exhaust the ways a statement could be weakened.
//!
//! The table checks need no Lean and always run. The compiling checks run only when the gate
//! is set; otherwise they print a line beginning `skipped` and pass. Mutants are written to
//! temporary directories; the repository source is only read.

use checks_g09::lean_mutation::{gate_on, run_captured, Compiled, TempDir};
use codex_check_common::repo_root;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Duration;

/// label, text to replace, replacement, declaration of the first error, kind
pub type StatementMutation = (&'static str, &'static str, &'static str, &'static str, &'static str);

/// Seconds one `lean` run may take before the test fails as inconclusive.
pub const COMPILE_LIMIT_SECS: u64 = 900;
/// Mutants compiled at the same time.
pub const WORKERS: usize = 4;

/// A Lean source relative to the repository root, newlines as `\n`.
pub fn read_source(rel: &str) -> String {
    let path = repo_root().join(rel);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())).replace("\r\n", "\n")
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Whether `word` occurs in `text` with a word boundary on both sides (regex `\bword\b`).
pub fn has_word(text: &str, word: &str) -> bool {
    let boundary = |a: Option<char>, b: Option<char>| a.map_or(false, is_word) != b.map_or(false, is_word);
    text.match_indices(word).any(|(i, _)| {
        let end = i + word.len();
        boundary(text[..i].chars().next_back(), word.chars().next()) && boundary(word.chars().next_back(), text[end..].chars().next())
    })
}

/// Name of the declaration that contains 1-based line `line_no`: the word after the keyword on
/// the nearest line, at or before `line_no`, that begins with one of `keywords` followed by
/// white space.
pub fn declaration_at(text: &str, line_no: usize, keywords: &[&str]) -> Option<String> {
    let lines: Vec<&str> = text.split('\n').collect();
    for i in (0..line_no.min(lines.len())).rev() {
        for kw in keywords {
            if let Some(rest) = lines[i].strip_prefix(kw) {
                if rest.starts_with(char::is_whitespace) {
                    return Some(rest.trim_start().split_whitespace().next().unwrap_or("").to_string());
                }
            }
        }
    }
    None
}

/// The line numbers `N` of every `<prefix>:N:C: <what>` in `output`, in order of appearance.
pub fn located(output: &str, prefix: &str, what: &str) -> Vec<usize> {
    let mut out = Vec::new();
    let head = format!("{prefix}:");
    for (i, _) in output.match_indices(&head) {
        let rest = &output[i + head.len()..];
        let line: String = rest.chars().take_while(char::is_ascii_digit).collect();
        let Some(rest) = rest[line.len()..].strip_prefix(':') else { continue };
        let col: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if !line.is_empty() && !col.is_empty() && rest[col.len()..].starts_with(&format!(": {what}")) {
            out.extend(line.parse::<usize>());
        }
    }
    out
}

/// The first output line that holds `:N:C: error`, with N.
pub fn first_error(output: &str) -> Option<(usize, String)> {
    output.lines().find_map(|line| located(line, "", "error").first().map(|n| (*n, line.to_string())))
}

/// Compile `text` as `<temporary directory>/<file_name>` with `command` (for example
/// `["lake", "env", "lean"]`) from the repository root, with extra environment variables.
pub fn compile(command: &[String], env: &[(String, String)], file_name: &str, text: &str) -> Compiled {
    let dir = TempDir::new("omega-mutant");
    let path = dir.0.join(file_name);
    std::fs::write(&path, text).expect("write mutant");
    let mut cmd = Command::new(&command[0]);
    cmd.args(&command[1..]).arg(&path).current_dir(repo_root());
    for (k, v) in env {
        cmd.env(k, v);
    }
    run_captured(cmd, Some(Duration::from_secs(COMPILE_LIMIT_SECS)))
}

/// `f` applied to every item, up to `workers` at a time; results in the order of `items`.
pub fn par_map<T: Sync, R: Send>(items: &[T], workers: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<R>>> = items.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers.clamp(1, items.len().max(1)) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                let Some(item) = items.get(i) else { break };
                *results[i].lock().unwrap() = Some(f(item));
            });
        }
    });
    results.into_iter().map(|r| r.into_inner().unwrap().expect("a worker stopped before finishing")).collect()
}

/// One module with its mutation and refutation tables.
pub struct Suite {
    /// Lean source, relative to the repository root.
    pub source: &'static str,
    /// File name given to every compiled copy.
    pub mutant_file: &'static str,
    /// The line that closes the module's namespace; refutations are inserted before it.
    pub namespace_end: &'static str,
    /// Keywords that begin a declaration line, for [`declaration_at`].
    pub decl_keywords: &'static [&'static str],
    pub mutations: &'static [StatementMutation],
    pub refutations: &'static [(&'static str, &'static str)],
    /// Compile each mutant on a copy cut at the first `/-! ## ` section header after the
    /// mutated text (nothing after that point can affect the first error).
    pub truncate: bool,
}

impl Suite {
    pub fn original(&self) -> String {
        read_source(self.source)
    }

    /// Always-on table checks: at least six mutations; labels distinct; every anchor occurs
    /// exactly once in the source and differs from its replacement; every kind is `decide` or
    /// `refute`; a mutation has a refutation exactly when its kind is `refute`; no refutation
    /// names a placeholder; the namespace end occurs once.
    pub fn assert_tables_well_formed(&self) {
        let original = self.original();
        let mut faults = Vec::new();
        if self.mutations.len() < 6 {
            faults.push(format!("only {} mutations", self.mutations.len()));
        }
        for (i, (label, old, new, _decl, kind)) in self.mutations.iter().enumerate() {
            if self.mutations[..i].iter().any(|m| m.0 == *label) {
                faults.push(format!("{label}: label used twice"));
            }
            let n = original.matches(old).count();
            if n != 1 {
                faults.push(format!("{label}: anchor occurs {n} times in {}", self.source));
            }
            if old == new {
                faults.push(format!("{label}: the replacement equals the anchor"));
            }
            if !["decide", "refute"].contains(kind) {
                faults.push(format!("{label}: unknown kind {kind}"));
            }
            let refuted = self.refutations.iter().filter(|(l, _)| l == label).count();
            if refuted != usize::from(*kind == "refute") {
                faults.push(format!("{label}: kind {kind} with {refuted} refutation(s)"));
            }
        }
        for (label, text) in self.refutations {
            if !self.mutations.iter().any(|m| m.0 == *label) {
                faults.push(format!("{label}: refutation of no mutation"));
            }
            if has_word(text, "sorry") || has_word(text, "admit") {
                faults.push(format!("{label}: the refutation names a placeholder"));
            }
        }
        let ends = original.matches(self.namespace_end).count();
        if ends != 1 {
            faults.push(format!("namespace end occurs {ends} times"));
        }
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }

    fn lake_env_lean() -> Vec<String> {
        ["lake", "env", "lean"].iter().map(|s| s.to_string()).collect()
    }

    /// The unmutated source compiles with `lake env lean`.
    pub fn assert_original_compiles(&self) {
        if gate_on("original_compiles") {
            self.original_compiles_with(&Self::lake_env_lean(), &[]);
        }
    }

    /// All refutations, inserted before the namespace end of the unmutated module, compile
    /// with no error and no `sorry`.
    pub fn assert_refutations_compile(&self) {
        if gate_on("refutations_compile") {
            self.refutations_compile_with(&Self::lake_env_lean(), &[]);
        }
    }

    /// Every mutant fails to compile, its first error lies in the named declaration, and a
    /// `decide` mutant fails with Lean's `decide` verdict.
    pub fn assert_mutations_fail_at_the_mutated_statement(&self) {
        if gate_on("mutations_fail_at_the_mutated_statement") {
            self.mutations_fail_with(&Self::lake_env_lean(), &[]);
        }
    }

    pub fn original_compiles_with(&self, command: &[String], env: &[(String, String)]) {
        let r = compile(command, env, self.mutant_file, &self.original());
        assert!(r.ok(), "{} does not compile (code {:?})\n{}", self.source, r.code, r.out);
    }

    pub fn refutations_compile_with(&self, command: &[String], env: &[(String, String)]) {
        let original = self.original();
        assert_eq!(original.matches(self.namespace_end).count(), 1);
        let block: Vec<&str> = self.refutations.iter().map(|(_, text)| *text).collect();
        let text = original.replacen(self.namespace_end, &format!("{}\n{}", block.join("\n"), self.namespace_end), 1);
        let r = compile(command, env, self.mutant_file, &text);
        assert!(r.ok(), "the refutations do not compile (code {:?})\n{}", r.code, r.out);
        assert!(!r.out.contains("sorry"), "{}", r.out);
        assert!(!r.out.contains("error"), "{}", r.out);
    }

    /// The module up to the first section header after `old` (the whole module without one).
    fn truncated(original: &str, old: &str) -> String {
        let after = original.find(old).map_or(0, |i| i + old.len());
        match original[after..].find("\n/-! ## ") {
            Some(cut) => original[..after + cut + 1].to_string(),
            None => original.to_string(),
        }
    }

    pub fn mutations_fail_with(&self, command: &[String], env: &[(String, String)]) {
        let original = self.original();
        for (label, old, ..) in self.mutations {
            assert_eq!(original.matches(old).count(), 1, "{label}");
        }
        let texts: Vec<String> = self
            .mutations
            .iter()
            .map(|(_, old, new, ..)| {
                let base = if self.truncate { Self::truncated(&original, old) } else { original.clone() };
                base.replacen(old, new, 1)
            })
            .collect();
        let results = par_map(&texts, WORKERS, |text| compile(command, env, self.mutant_file, text));
        let mut faults = Vec::new();
        for (((label, _, _, decl, kind), text), result) in self.mutations.iter().zip(&texts).zip(&results) {
            if result.ok() {
                faults.push(format!("{label} still compiles"));
                continue;
            }
            let Some((line_no, line)) = first_error(&result.out) else {
                faults.push(format!("{label}: no located error\n{}", result.out));
                continue;
            };
            let landed = declaration_at(text, line_no, self.decl_keywords);
            if landed.as_deref() != Some(*decl) {
                faults.push(format!("{label}: first error in {landed:?}, expected {decl}: {line}"));
            }
            if *kind == "decide" && !line.contains("`decide` proved that the proposition") {
                faults.push(format!("{label}: the first error is not a decide verdict: {line}"));
            }
        }
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declarations_are_found_backwards_from_the_line() {
        let text = "def a := 1\n  theorem indented : True := trivial\ntheorem b (x : Nat) :\n    x = x := rfl\n@[reducible] def c := a\ndefinitely not\nexample : True :=\n  trivial\n";
        let kws = ["theorem", "def", "example", "@[reducible] def"];
        assert_eq!(declaration_at(text, 1, &kws).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 2, &kws).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 4, &kws).as_deref(), Some("b"));
        assert_eq!(declaration_at(text, 6, &kws).as_deref(), Some("c"));
        assert_eq!(declaration_at(text, 8, &kws).as_deref(), Some(":"));
        assert_eq!(declaration_at(text, 99, &kws).as_deref(), Some(":"));
        assert_eq!(declaration_at("-- nothing\n", 1, &kws), None);
    }

    #[test]
    fn error_locations_are_read() {
        let out = "C:\\tmp\\XMutant.lean:12:4: error: unsolved goals\nXMutant.lean:3:0: warning: declaration uses `sorry`\nXMutant.lean:20:1: error: x\n";
        assert_eq!(first_error(out), Some((12, "C:\\tmp\\XMutant.lean:12:4: error: unsolved goals".to_string())));
        assert_eq!(located(out, "XMutant.lean", "error"), [12, 20]);
        assert_eq!(located(out, "XMutant.lean", "warning: declaration uses `sorry`"), [3]);
        assert_eq!(first_error("no error here: 1:2"), None);
    }

    #[test]
    fn words_and_parallel_map() {
        assert!(has_word("exact foo.bar x", "foo.bar") && !has_word("exact foo.bars x", "foo.bar"));
        assert!(has_word("by sorry", "sorry") && !has_word("not_sorry", "sorry"));
        assert_eq!(par_map(&[1, 2, 3, 4, 5], 4, |x| x * x), [1, 4, 9, 16, 25]);
        assert_eq!(par_map(&[] as &[i32], 4, |x| *x), Vec::<i32>::new());
    }

    #[test]
    fn truncation_keeps_the_section_of_the_anchor() {
        let text = "a\n/-! ## One -/\nanchor\nb\n/-! ## Two -/\nc\n";
        assert_eq!(Suite::truncated(text, "anchor"), "a\n/-! ## One -/\nanchor\nb\n");
        assert_eq!(Suite::truncated("anchor\nb\n", "anchor"), "anchor\nb\n");
    }
}
