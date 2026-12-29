//! Harness for the Lean statement-mutation tests.
//!
//! A mutation test reads one Lean source, applies a one-place text edit that makes
//! a definition or a theorem statement false, and compiles the result with `lean`
//! from the repository root. The original must compile (the control: without it a
//! broken build would reject every mutant) and each mutant must fail. A failed
//! compile shows only that the mutant does not compile; it does not show which
//! statement was refuted unless the test says so separately.
//!
//! The compiling tests run only when `OMEGA_TEST_LEAN_MUTATIONS=1`; otherwise
//! they print why they were skipped and pass. Mutants are written to a fresh
//! temporary directory and removed afterwards; the repository source is only read.
//!
//! One check needs no Lean and always runs: every mutation anchor must occur
//! exactly once in the source, so a stale table is noticed without a toolchain.

use codex_check_common::repo_root;
use std::io::Read;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Once;
use std::time::{Duration, Instant};

use crate::textscan::normalize_newlines;

pub const GATE: &str = "OMEGA_TEST_LEAN_MUTATIONS";
pub const SKIP_REASON: &str = "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations";

/// One-place mutation: label, the text to replace, its replacement.
pub type Mutation = (&'static str, &'static str, &'static str);

/// True when the gate is on. When off, prints the skip reason for `test`.
pub fn gate_on(test: &str) -> bool {
    if std::env::var(GATE).as_deref() == Ok("1") {
        true
    } else {
        eprintln!("skipped {test}: {SKIP_REASON}");
        false
    }
}

/// Result of one `lean` run.
pub struct Compiled {
    /// Exit code; `None` when the process ended without one.
    pub code: Option<i32>,
    /// Standard output followed by standard error.
    pub out: String,
}

impl Compiled {
    pub fn ok(&self) -> bool {
        self.code == Some(0)
    }
}

#[derive(Clone, Copy)]
pub struct Harness {
    /// Lean source, relative to the repository root.
    pub source: &'static str,
    /// File name given to every compiled copy.
    pub mutant_file: &'static str,
    /// Set `LEAN_PATH` to `.lake/build/lib/lean` (for modules with imports).
    pub lean_path: bool,
    /// Stop a compile after `OMEGA_MUTATION_TIMEOUT` seconds (default 600) and
    /// fail the test as inconclusive.
    pub timeout: bool,
    /// Text appended to every compiled copy, original and mutants alike.
    pub suffix: &'static str,
    /// `lake build <target>` once before the first compile.
    pub prebuild: Option<&'static str>,
}

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);
static PREBUILD: Once = Once::new();

impl Harness {
    pub const fn new(source: &'static str, mutant_file: &'static str) -> Harness {
        Harness { source, mutant_file, lean_path: true, timeout: false, suffix: "", prebuild: None }
    }

    /// The source text with newlines normalised to `\n`.
    pub fn original(&self) -> String {
        let path = codex_check_common::repo_path(self.source);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        normalize_newlines(&text)
    }

    fn timeout_secs() -> u64 {
        std::env::var("OMEGA_MUTATION_TIMEOUT").ok().and_then(|v| v.parse().ok()).unwrap_or(600)
    }

    /// Compile `text` (plus the suffix) as a temporary file with `lean`.
    pub fn compile(&self, text: &str) -> Compiled {
        if let Some(target) = self.prebuild {
            PREBUILD.call_once(|| {
                let status = Command::new("lake")
                    .args(["build", target])
                    .current_dir(repo_root())
                    .stdout(Stdio::null())
                    .status()
                    .unwrap_or_else(|e| panic!("cannot run lake: {e}"));
                assert!(status.success(), "lake build {target} failed");
            });
        }
        let dir = TempDir::new("omega-mutant");
        let path = dir.0.join(self.mutant_file);
        std::fs::write(&path, format!("{text}{}", self.suffix)).expect("write mutant");
        let mut cmd = Command::new("lean");
        cmd.arg(&path).current_dir(repo_root());
        if self.lean_path {
            cmd.env("LEAN_PATH", repo_root().join(".lake/build/lib/lean"));
        }
        let limit = self.timeout.then(|| Duration::from_secs(Self::timeout_secs()));
        run_captured(cmd, limit)
    }

    /// Anchors that do not occur exactly once in the source, as messages.
    pub fn anchor_faults(&self, mutations: &[Mutation]) -> Vec<String> {
        let original = self.original();
        mutations
            .iter()
            .filter_map(|(label, old, _)| {
                let n = original.matches(old).count();
                (n != 1).then(|| format!("{label}: anchor occurs {n} times in {}", self.source))
            })
            .collect()
    }

    /// Always-on check: labels are distinct, every edit changes the text, and
    /// every anchor occurs exactly once in the source.
    pub fn assert_table_well_formed(&self, mutations: &[Mutation]) {
        let mut faults = self.anchor_faults(mutations);
        for (i, (label, old, new)) in mutations.iter().enumerate() {
            if old == new {
                faults.push(format!("{label}: the replacement equals the anchor"));
            }
            if mutations[..i].iter().any(|m| m.0 == *label) {
                faults.push(format!("{label}: label used twice"));
            }
        }
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }

    /// The unmutated source compiles.
    pub fn assert_original_compiles(&self) {
        if !gate_on("original_compiles") {
            return;
        }
        let r = self.compile(&self.original());
        assert!(r.ok(), "{} does not compile (code {:?})\n{}", self.source, r.code, r.out);
    }

    /// Every mutant fails to compile. All mutants are tried before reporting.
    pub fn assert_mutations_fail(&self, mutations: &[Mutation]) {
        if !gate_on("mutations_fail_to_compile") {
            return;
        }
        let original = self.original();
        let mut faults = Vec::new();
        for (label, old, new) in mutations {
            let n = original.matches(old).count();
            if n != 1 {
                faults.push(format!("{label}: anchor occurs {n} times"));
                continue;
            }
            if self.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles"));
            }
        }
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }

    /// As [`Harness::assert_mutations_fail`], compiling up to four mutants at a
    /// time. All anchors are checked before any compile.
    pub fn assert_mutations_fail_parallel(&self, mutations: &[Mutation]) {
        if !gate_on("mutations_fail_to_compile") {
            return;
        }
        let original = self.original();
        for (label, old, _) in mutations {
            assert_eq!(original.matches(old).count(), 1, "{label}");
        }
        let cpus = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        let workers = cpus.clamp(1, 4);
        let next = AtomicUsize::new(0);
        let results: Vec<std::sync::Mutex<Option<bool>>> =
            mutations.iter().map(|_| std::sync::Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some((_, old, new)) = mutations.get(i) else { break };
                    let ok = self.compile(&original.replacen(old, new, 1)).ok();
                    *results[i].lock().unwrap() = Some(ok);
                });
            }
        });
        let faults: Vec<String> = mutations
            .iter()
            .zip(&results)
            .filter(|(_, r)| *r.lock().unwrap() != Some(false))
            .map(|((label, _, _), _)| format!("{label} still compiles"))
            .collect();
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }
}

/// A fresh directory under the system temporary directory, removed on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(prefix: &str) -> TempDir {
        let n = TEMP_COUNTER.fetch_add(1, Ordering::SeqCst);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{n}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("create temporary directory");
        TempDir(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Run a command, capturing stdout then stderr. With a limit, a run that does not
/// finish is killed and the caller's test fails as inconclusive: a timeout is
/// never counted as a killed mutant.
pub fn run_captured(mut cmd: Command, limit: Option<Duration>) -> Compiled {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().unwrap_or_else(|e| panic!("cannot run {:?}: {e}", cmd.get_program()));
    let mut stdout = child.stdout.take().expect("stdout pipe");
    let mut stderr = child.stderr.take().expect("stderr pipe");
    let read_out = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout.read_to_end(&mut buf);
        buf
    });
    let read_err = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr.read_to_end(&mut buf);
        buf
    });
    let status = match limit {
        None => child.wait().expect("wait for child"),
        Some(limit) => {
            let started = Instant::now();
            loop {
                if let Some(status) = child.try_wait().expect("wait for child") {
                    break status;
                }
                if started.elapsed() >= limit {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("INCONCLUSIVE: Lean did not finish within {} s", limit.as_secs());
                }
                std::thread::sleep(Duration::from_millis(50));
            }
        }
    };
    let mut out = String::from_utf8_lossy(&read_out.join().unwrap_or_default()).into_owned();
    out.push_str(&String::from_utf8_lossy(&read_err.join().unwrap_or_default()));
    Compiled { code: status.code(), out }
}

/// Name of the last `theorem`, `def`, `structure` or `abbrev` that starts a line
/// at or before `line` (1-based) of `text`.
pub fn declaration_at(text: &str, line: usize) -> Option<String> {
    let mut name = None;
    for (i, row) in text.split('\n').enumerate() {
        if i + 1 > line {
            break;
        }
        for kw in ["theorem", "def", "structure", "abbrev"] {
            if let Some(rest) = row.strip_prefix(kw) {
                let trimmed = rest.trim_start();
                if trimmed.len() < rest.len() {
                    if let Some(word) = trimmed.split_whitespace().next() {
                        name = Some(word.to_string());
                    }
                }
            }
        }
    }
    name
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declaration_lookup() {
        let text = "def a := 1\n  theorem indented : True := trivial\ntheorem b (x : Nat) :\n    x = x := rfl\nabbrev c := a\ndefinitely not\n";
        assert_eq!(declaration_at(text, 1).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 2).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 4).as_deref(), Some("b"));
        assert_eq!(declaration_at(text, 6).as_deref(), Some("c"));
        assert_eq!(declaration_at("-- nothing\n", 1), None);
    }

    #[test]
    fn captured_run_reports_code_and_output() {
        let mut cmd = Command::new("cargo");
        cmd.arg("--version");
        let r = run_captured(cmd, Some(Duration::from_secs(120)));
        assert!(r.ok());
        assert!(r.out.starts_with("cargo"));
    }

    #[test]
    fn temporary_directory_is_removed() {
        let path = {
            let d = TempDir::new("omega-g09-test");
            std::fs::write(d.0.join("x"), "y").unwrap();
            d.0.clone()
        };
        assert!(!path.exists());
    }
}
