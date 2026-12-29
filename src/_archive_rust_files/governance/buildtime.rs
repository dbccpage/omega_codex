//! Build-script support behind [`verify_crate_contracts!`](crate::verify_crate_contracts).
//!
//! A build script verifies the Rust sources of its own package, prints
//! `cargo:rerun-if-changed` for every source, existing companion and the two
//! governance files, and then acts on the mode in `TFQM_GOVERNANCE`:
//!
//! | Mode | Violations |
//! |---|---|
//! | `off` | ignored |
//! | `warn` (default, also when unset) | one `cargo:warning` each; the build continues |
//! | `new` | abort when a file outside the baseline fails; otherwise warn |
//! | `enforce` (CI) | abort with the full report |
//!
//! The default is `warn` because a new file can only earn its score after its
//! tests have run, which needs a successful build. CI runs `enforce` on every
//! pull request, so nothing below the floor merges.
//!
//! Cost: one directory walk of the package and one SHA-256 per source and companion.

use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};

use super::policy::{Baseline, CompanionResolution, Policy, PolicyError, BASELINE_PATH, MODE_ENV, POLICY_PATH};
use super::repo::{self, RepoError};
use super::{verify_paths, BaselineStatus, Report};

/// What a build does with violations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Skip verification.
    Off,
    /// Report violations as cargo warnings.
    Warn,
    /// Abort for failing files outside the baseline; warn for the rest.
    New,
    /// Abort on any violation.
    Enforce,
}

impl Mode {
    /// Read the value of `TFQM_GOVERNANCE`; unset or empty means `warn`.
    pub fn parse(value: Option<&str>) -> Result<Mode, String> {
        match value.map(str::trim) {
            None | Some("") | Some("warn") => Ok(Mode::Warn),
            Some("off") => Ok(Mode::Off),
            Some("new") => Ok(Mode::New),
            Some("enforce") => Ok(Mode::Enforce),
            Some(other) => Err(format!("{MODE_ENV}={other:?} is not one of off, warn, new, enforce")),
        }
    }
}

/// Why a package could not be verified at all.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildError {
    /// No `governance/policy.json` above the package (for example a packaged crate).
    NoPolicy(String),
    /// The policy or baseline is invalid.
    Policy(PolicyError),
    /// The sources could not be read.
    Repo(RepoError),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::NoPolicy(start) => write!(f, "no {POLICY_PATH} found above {start}"),
            BuildError::Policy(e) => write!(f, "governance data: {e}"),
            BuildError::Repo(e) => write!(f, "governance sources: {e}"),
        }
    }
}

impl std::error::Error for BuildError {}

/// The verification of one package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageCheck {
    /// Repository root.
    pub root: PathBuf,
    /// Report over the package's Rust sources.
    pub report: Report,
    /// Files whose change must rerun the build script.
    pub rerun: Vec<PathBuf>,
}

/// Verify the Rust sources of the package at `manifest_dir`.
pub fn check_package(manifest_dir: &Path) -> Result<PackageCheck, BuildError> {
    check_package_including(manifest_dir, &[])
}

fn check_package_including(manifest_dir: &Path, extra_sources: &[PathBuf]) -> Result<PackageCheck, BuildError> {
    let root = repo::find_root(manifest_dir).ok_or_else(|| BuildError::NoPolicy(manifest_dir.display().to_string()))?;
    let policy = Policy::load(&root.join(POLICY_PATH)).map_err(BuildError::Policy)?;
    let baseline = Baseline::load(&root.join(BASELINE_PATH)).map_err(BuildError::Policy)?;
    let mut sources = repo::package_sources(manifest_dir).map_err(BuildError::Repo)?;
    sources.extend(manifest_target_sources(manifest_dir));
    sources.extend_from_slice(extra_sources);
    sources.sort();
    sources.dedup();
    let rel: Vec<String> = sources.iter().filter_map(|p| repo::rel_posix(&root, p)).collect();
    let report = verify_paths(&policy, &baseline, &root, &rel);
    let mut rerun = vec![root.join(POLICY_PATH), root.join(BASELINE_PATH)];
    let manifest = manifest_dir.join("Cargo.toml");
    if manifest.is_file() {
        rerun.push(manifest);
    }
    rerun.extend(watched_dirs(&sources, manifest_dir));
    rerun.extend(sources);
    for file in &report.files {
        push_watched_companions(&policy, &root, file, &mut rerun);
    }
    rerun.sort();
    rerun.dedup();
    Ok(PackageCheck { root, report, rerun })
}

fn push_if_watched(root: &Path, rel: String, failed: bool, rerun: &mut Vec<PathBuf>) {
    let abs = root.join(rel);
    if abs.is_file() || failed {
        rerun.push(abs);
    }
}

fn push_watched_companions(policy: &Policy, root: &Path, file: &super::FileReport, rerun: &mut Vec<PathBuf>) {
    let failed = file.failed();
    if let Some(canonical) = policy.canonical_rust_record_path(&file.path) {
        push_if_watched(root, canonical, failed, rerun);
    }
    match policy.resolve_companion(&file.path, |p| root.join(p).is_file()) {
        CompanionResolution::Resolved(comp) => {
            push_if_watched(root, comp, failed, rerun);
            push_if_watched(root, policy.companion_path(&file.path, |p| root.join(p).is_file()), failed, rerun);
        }
        CompanionResolution::Conflict { canonical, legacy } => {
            push_if_watched(root, canonical, failed, rerun);
            push_if_watched(root, legacy, failed, rerun);
        }
    }
}

/// Extract explicit `path = "..."` targets from `[lib]`, `[[bin]]`, `[[test]]`,
/// `[[example]]`, and `[[bench]]` tables in `manifest_dir/Cargo.toml`.
fn manifest_target_sources(manifest_dir: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    let mut in_target_table = false;
    for line in text.lines() {
        let code = strip_toml_comment(line).trim();
        if code.is_empty() {
            continue;
        }
        if code.starts_with('[') && code.ends_with(']') {
            let name = code.trim_matches(|c| c == '[' || c == ']').trim();
            in_target_table = matches!(name, "lib" | "bin" | "test" | "example" | "bench");
            continue;
        }
        if !in_target_table {
            continue;
        }
        if let Some(path) = target_path_from_line(code, manifest_dir) {
            found.push(path);
        }
    }
    found.sort();
    found.dedup();
    found
}

fn target_path_from_line(code: &str, manifest_dir: &Path) -> Option<PathBuf> {
    let (lhs, rhs) = code.split_once('=')?;
    if lhs.trim() != "path" {
        return None;
    }
    let rel = unquote_toml_string(rhs.trim())?;
    let path = join_lexical(manifest_dir, &rel.replace('\\', "/"))?;
    (path.extension().is_some_and(|e| e == "rs") && path.is_file()).then_some(path)
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_double && ch == '\\' {
            escaped = true;
            continue;
        }
        if ch == '"' && !in_single {
            in_double = !in_double;
        } else if ch == '\'' && !in_double {
            in_single = !in_single;
        } else if ch == '#' && !in_double && !in_single {
            return line.get(..idx).unwrap_or(line);
        }
    }
    line
}

fn unquote_toml_string(raw: &str) -> Option<String> {
    raw.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .or_else(|| raw.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
        .map(str::to_owned)
}

fn join_lexical(base: &Path, rel: &str) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for comp in base.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir if !out.pop() => return None,
            Component::ParentDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    for seg in rel.split('/') {
        match seg {
            "" | "." => {}
            ".." if !out.pop() => return None,
            ".." => {}
            other => out.push(other),
        }
    }
    Some(out)
}

/// Directories holding sources, so that adding a file reruns the build script.
/// Cargo scans a watched directory recursively, so a directory with a `target`
/// subdirectory (the workspace root) or outside `manifest_dir` is not watched.
fn watched_dirs(sources: &[PathBuf], manifest_dir: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = sources
        .iter()
        .filter_map(|s| s.parent())
        .filter(|d| d.starts_with(manifest_dir) && !d.join("target").is_dir())
        .map(Path::to_path_buf)
        .collect();
    dirs.sort();
    dirs.dedup();
    dirs
}

/// What the build does after a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    /// Nothing to report.
    Silent,
    /// Print these lines as cargo warnings.
    Warn(Vec<String>),
    /// Abort the build with this report.
    Abort(String),
}

/// Apply the mode to a report.
pub fn decide(mode: Mode, report: &Report) -> Decision {
    if mode == Mode::Off || report.is_clean() {
        return Decision::Silent;
    }
    let new_failure = report.failures().any(|f| f.baseline == BaselineStatus::Absent);
    if mode == Mode::Enforce || (mode == Mode::New && new_failure) {
        return Decision::Abort(format!("contract governance ({MODE_ENV}={}):\n{report}", mode_name(mode)));
    }
    let mut lines = vec![format!("contract governance: {} (see governance/README.md; {MODE_ENV}=enforce makes this fatal)", report.summary())];
    lines.extend(report.failures().flat_map(|f| f.violations().iter().map(ToString::to_string)));
    Decision::Warn(lines)
}

fn mode_name(mode: Mode) -> &'static str {
    match mode {
        Mode::Off => "off",
        Mode::Warn => "warn",
        Mode::New => "new",
        Mode::Enforce => "enforce",
    }
}

/// The body of the build hook, writing cargo directives to `out`. `Err` carries
/// the report that must abort the build.
pub fn run_with(manifest_dir: &Path, package: &str, mode_value: Option<&str>, out: &mut dyn Write) -> io::Result<Result<(), String>> {
    run_with_sources(manifest_dir, package, mode_value, out, &[])
}

fn run_with_sources(manifest_dir: &Path, package: &str, mode_value: Option<&str>, out: &mut dyn Write, extra_sources: &[PathBuf]) -> io::Result<Result<(), String>> {
    writeln!(out, "cargo:rerun-if-env-changed={MODE_ENV}")?;
    let mode = match Mode::parse(mode_value) {
        Ok(mode) => mode,
        Err(message) => return Ok(Err(message)),
    };
    if mode == Mode::Off {
        return Ok(Ok(()));
    }
    match check_package_including(manifest_dir, extra_sources) {
        Ok(check) => emit(&check, mode, package, out),
        Err(error) if mode == Mode::Warn => {
            writeln!(out, "cargo:warning=contract governance skipped for {package}: {error}")?;
            Ok(Ok(()))
        }
        Err(error) => Ok(Err(format!("contract governance cannot verify {package}: {error}"))),
    }
}

/// Print the rerun directives and the warnings of a completed check.
fn emit(check: &PackageCheck, mode: Mode, package: &str, out: &mut dyn Write) -> io::Result<Result<(), String>> {
    for path in &check.rerun {
        writeln!(out, "cargo:rerun-if-changed={}", path.display())?;
    }
    match decide(mode, &check.report) {
        Decision::Silent => Ok(Ok(())),
        Decision::Warn(lines) => {
            for line in lines {
                writeln!(out, "cargo:warning={package}: {line}")?;
            }
            Ok(Ok(()))
        }
        Decision::Abort(report) => Ok(Err(report)),
    }
}

/// Entry point used by the macro: reads `TFQM_GOVERNANCE`, prints to stdout and
/// panics, failing the build, when the mode requires it. The panic is the
/// intended fail-closed behaviour of a build script, not an error path.
#[allow(clippy::panic)]
pub fn run(manifest_dir: &str, package: &str) {
    run_including(Path::new(manifest_dir), package, &[]);
}

/// Run the same contract checks for a package and its explicitly registered external Rust sources.
/// Supply the package and its external sources in the same canonical path form.
#[allow(clippy::panic)]
pub fn run_including(manifest_dir: &Path, package: &str, extra_sources: &[PathBuf]) {
    let mode = std::env::var(MODE_ENV).ok();
    let stdout = io::stdout();
    let mut lock = stdout.lock();
    match run_with_sources(manifest_dir, package, mode.as_deref(), &mut lock, extra_sources) {
        Ok(Ok(())) => {}
        Ok(Err(report)) => panic!("{report}"),
        Err(error) => panic!("contract governance could not write cargo directives: {error}"),
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::panic)]
mod tests {
    use super::*;
    use crate::policy::BaselineEntry;
    use crate::tests::Repo;
    use std::fs;

    fn output(repo: &Repo, pkg: &str, mode: Option<&str>) -> (String, Result<(), String>) {
        let mut out = Vec::new();
        let result = run_with(&repo.root.join(pkg), "pkg", mode, &mut out).unwrap();
        (String::from_utf8(out).unwrap(), result)
    }

    #[test]
    fn modes_parse() {
        assert_eq!(Mode::parse(None), Ok(Mode::Warn));
        assert_eq!(Mode::parse(Some("")), Ok(Mode::Warn));
        assert_eq!(Mode::parse(Some(" enforce ")), Ok(Mode::Enforce));
        assert_eq!(Mode::parse(Some("new")), Ok(Mode::New));
        assert_eq!(Mode::parse(Some("off")), Ok(Mode::Off));
        assert!(Mode::parse(Some("strict")).unwrap_err().contains("off, warn, new, enforce"));
    }

    #[test]
    fn external_test_is_checked_without_claiming_sibling_packages_tests() {
        let repo = Repo::new("bt-external-test");
        repo.scored("code/rust/p/lib.rs", b"pub fn f() {}\n", "L4", "B");
        repo.scored("code/rust/tests/owned.rs", b"pub fn owned() {}\n", "L4", "B");
        repo.write("code/rust/tests/other.rs", b"pub fn other() {}\n");
        let owned = repo.root.join("code/rust/tests/owned.rs");
        let package = repo.root.join("code/rust/p");
        let check = check_package_including(&package, std::slice::from_ref(&owned)).unwrap();
        assert!(check.report.is_clean());
        assert!(check.rerun.contains(&owned));
        assert!(!check.rerun.contains(&repo.root.join("code/rust/tests/other.rs")));

        repo.write("code/rust/tests/owned.rs", b"pub fn changed() {}\n");
        let mut out = Vec::new();
        assert!(run_with_sources(&package, "p", Some("enforce"), &mut out, &[owned]).unwrap().is_err());
    }

    #[test]
    fn clean_package_emits_reruns_only() {
        let repo = Repo::new("bt-clean");
        repo.scored("code/rust/p/src/lib.rs", b"pub fn f() {}\n", "L4", "B");
        repo.write("code/rust/p/Cargo.toml", b"[package]\n");
        repo.write("code/rust/p/build.rs", b"fn main() {}\n");
        let (text, result) = output(&repo, "code/rust/p", Some("enforce"));
        assert_eq!(result, Ok(()));
        assert!(text.starts_with("cargo:rerun-if-env-changed=TFQM_GOVERNANCE\n"), "{text}");
        assert!(text.contains("governance"), "{text}");
        assert!(text.contains("lib.contract.score.yaml"), "{text}");
        assert!(text.contains("build.rs"), "{text}");
        assert!(!text.contains("cargo:warning"), "{text}");
        let watched = |text: &str, dir: &Path| text.lines().filter_map(|l| l.strip_prefix("cargo:rerun-if-changed=")).any(|p| Path::new(p) == dir);
        assert!(watched(&text, &repo.root.join("code/rust/p/src")), "source directory watched: {text}");
        assert!(watched(&text, &repo.root.join("code/rust/p")), "package directory watched: {text}");
        fs::create_dir_all(repo.root.join("code/rust/p/target")).unwrap();
        let (text, _) = output(&repo, "code/rust/p", Some("enforce"));
        assert!(!watched(&text, &repo.root.join("code/rust/p")), "a dir with target/ is not watched: {text}");
    }

    #[test]
    fn new_uncontracted_file_warns_by_default_and_aborts_when_enforced() {
        let repo = Repo::new("bt-new");
        repo.write("code/rust/p/Cargo.toml", b"[package]\n");
        repo.write("code/rust/p/src/lib.rs", b"pub fn f() {}\n");
        let (text, result) = output(&repo, "code/rust/p", None);
        assert_eq!(result, Ok(()));
        assert!(text.contains("cargo:warning=pkg: contract governance: checked 1: 0 pass, 0 grandfathered, 0 boilerplate, 1 failed"), "{text}");
        assert!(text.contains("cargo:warning=pkg: code/rust/p/src/lib.rs: [MISSING_COMPANION]"), "{text}");
        assert!(text.contains("lib.contract.score.yaml"), "the missing companion is watched: {text}");
        let (_, result) = output(&repo, "code/rust/p", Some("enforce"));
        let report = result.unwrap_err();
        assert!(report.contains("FAIL code/rust/p/src/lib.rs (new or not grandfathered)"), "{report}");
        let (_, result) = output(&repo, "code/rust/p", Some("new"));
        assert!(result.is_err());
        let (text, result) = output(&repo, "code/rust/p", Some("off"));
        assert_eq!((text.as_str(), result), ("cargo:rerun-if-env-changed=TFQM_GOVERNANCE\n", Ok(())));
        let (_, result) = output(&repo, "code/rust/p", Some("bogus"));
        assert!(result.unwrap_err().contains("bogus"));
    }

    #[test]
    fn new_mode_only_warns_for_changed_grandfathered_files() {
        let repo = Repo::new("bt-changed");
        repo.write("code/rust/p/Cargo.toml", b"[package]\n");
        repo.write("code/rust/p/src/lib.rs", b"pub fn f() {}\n");
        let mut baseline = Baseline::default();
        baseline.entries.insert("code/rust/p/src/lib.rs".into(), BaselineEntry { sha256: "e".repeat(64), deficit: "MISSING_COMPANION".into(), reason: None });
        fs::write(repo.root.join(BASELINE_PATH), baseline.to_json_text()).unwrap();
        let (text, result) = output(&repo, "code/rust/p", Some("new"));
        assert_eq!(result, Ok(()));
        assert!(text.contains("cargo:warning"), "{text}");
        assert!(output(&repo, "code/rust/p", Some("enforce")).1.is_err());
    }

    #[test]
    fn missing_or_broken_policy() {
        let dir = crate::repo::tests::scratch("bt-nopolicy");
        let mut out = Vec::new();
        assert_eq!(run_with(&dir, "pkg", None, &mut out).unwrap(), Ok(()));
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("cargo:warning=contract governance skipped for pkg: no governance/policy.json found above"), "{text}");
        let mut out = Vec::new();
        assert!(run_with(&dir, "pkg", Some("enforce"), &mut out).unwrap().unwrap_err().contains("cannot verify pkg"));
        assert!(matches!(check_package(&dir), Err(BuildError::NoPolicy(_))));
        fs::remove_dir_all(&dir).unwrap();
        let repo = Repo::new("bt-badpolicy");
        fs::write(repo.root.join(BASELINE_PATH), b"{").unwrap();
        let e = check_package(&repo.root).unwrap_err();
        assert!(matches!(e, BuildError::Policy(PolicyError::Json(_))));
        assert!(e.to_string().starts_with("governance data:"));
        fs::write(repo.root.join(BASELINE_PATH), Baseline::default().to_json_text()).unwrap();
        let e = check_package(&repo.root.join("absent")).unwrap_err();
        assert!(matches!(e, BuildError::Repo(_)), "{e}");
        assert!(e.to_string().starts_with("governance sources:"));
        fs::write(repo.root.join(POLICY_PATH), b"[]").unwrap();
        assert!(matches!(check_package(&repo.root), Err(BuildError::Policy(PolicyError::Field { .. }))));
    }

    #[test]
    fn new_mode_aborts_when_any_failure_is_new() {
        let repo = Repo::new("bt-mixed");
        let old = repo.write("code/old.rs", b"fn old() {}\n");
        repo.write("code/old.rs", b"fn old() { /* changed */ }\n");
        repo.write("code/new.rs", b"fn new() {}\n");
        let mut baseline = Baseline::default();
        baseline.entries.insert("code/old.rs".into(), BaselineEntry { sha256: old, deficit: "MISSING_COMPANION".into(), reason: None });
        let report = verify_paths(&repo.policy, &baseline, &repo.root, &["code/old.rs".to_owned(), "code/new.rs".to_owned()]);
        assert_eq!(report.failures().count(), 2);
        assert!(matches!(decide(Mode::New, &report), Decision::Abort(_)), "one new failure among others aborts");
        let only_changed = verify_paths(&repo.policy, &baseline, &repo.root, &["code/old.rs".to_owned()]);
        assert!(matches!(decide(Mode::New, &only_changed), Decision::Warn(_)));
    }

    #[test]
    fn decide_respects_mode() {
        assert_eq!(decide(Mode::Enforce, &Report::default()), Decision::Silent);
        let repo = Repo::new("bt-decide");
        repo.write("code/x.rs", b"fn x() {}\n");
        let report = verify_paths(&repo.policy, &Baseline::default(), &repo.root, &["code/x.rs".to_owned()]);
        assert_eq!(decide(Mode::Off, &report), Decision::Silent);
        assert!(matches!(decide(Mode::Warn, &report), Decision::Warn(lines) if lines.len() == 2));
        assert!(matches!(decide(Mode::New, &report), Decision::Abort(text) if text.contains("TFQM_GOVERNANCE=new")));
        assert!(matches!(decide(Mode::Enforce, &report), Decision::Abort(text) if text.contains("TFQM_GOVERNANCE=enforce")));
    }

    #[test]
    fn manifest_external_tests_and_canonical_companions_are_checked_and_rewatched() {
        let repo = Repo::new("bt-manifest-ext");
        repo.scored("code/rust/src/p/src/lib.rs", b"pub fn p() {}\n", "L4", "B");
        let ext_sha = repo.write("code/rust/tests/ext.rs", b"#[test] fn ext() {}\n");
        let ext_doc = crate::descriptor::tests::companion(
            "code/rust/tests/ext.rs",
            &ext_sha,
            crate::descriptor::tests::score("code/rust/tests/ext.rs", &ext_sha, "L4", [Some("B"); 5], Some("B"), Some("L4B"), true),
        );
        repo.write("governance/rust/records/tests/ext.rs/record.contract.score.yaml", ext_doc.as_bytes());
        repo.write("code/rust/tests/unrelated.rs", b"#[test] fn unrelated() {}\n");
        repo.write(
            "code/rust/src/p/Cargo.toml",
            b"[package]\nname = \"p\"\nversion = \"0.1.0\"\n[[test]]\nname = \"ext\"\npath = \"../../tests/ext.rs\"\n",
        );

        let check = check_package(&repo.root.join("code/rust/src/p")).unwrap();
        assert!(check.report.is_clean(), "{}", check.report);
        assert!(check.rerun.contains(&repo.root.join("code/rust/src/p/Cargo.toml")));
        assert!(check.rerun.contains(&repo.root.join("code/rust/tests/ext.rs")));
        assert!(check.rerun.contains(&repo.root.join("governance/rust/records/tests/ext.rs/record.contract.score.yaml")));
        assert!(!check.rerun.contains(&repo.root.join("code/rust/tests/unrelated.rs")));

        // Metadata-only change to ext.rs canonical companion triggers enforcement failure.
        let mut stale_val: serde_json::Value = serde_json::from_str(&ext_doc).unwrap();
        stale_val["contract"]["artifact"]["sha256"] = serde_json::json!("f".repeat(64));
        repo.write(
            "governance/rust/records/tests/ext.rs/record.contract.score.yaml",
            stale_val.to_string().as_bytes(),
        );
        let (_, result) = output(&repo, "code/rust/src/p", Some("enforce"));
        assert!(result.is_err());
    }
}
