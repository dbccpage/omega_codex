//! The census of tracked files and the budget gate.
//! AuthorityEffect: None.

use crate::count::{code_lines, Language};
use crate::manifest::{Manifest, LIVE};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

pub const MANIFEST_PATH: &str = "omega_engine_operations/use_cases/cicd/language_census_manifest.json";

/// Code lines and files for one (class, language) cell.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Cell {
    pub lines: u64,
    pub files: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Census {
    pub cells: BTreeMap<(String, Language), Cell>,
}

impl Census {
    pub fn add(&mut self, class: &str, language: Language, lines: u64) {
        let cell = self.cells.entry((class.to_string(), language)).or_default();
        cell.lines += lines;
        cell.files += 1;
    }

    pub fn get(&self, class: &str, language: Language) -> Cell {
        self.cells.get(&(class.to_string(), language)).copied().unwrap_or_default()
    }

    pub fn total(&self, language: Language) -> Cell {
        self.cells
            .iter()
            .filter(|((_, l), _)| *l == language)
            .fold(Cell::default(), |a, (_, c)| Cell { lines: a.lines + c.lines, files: a.files + c.files })
    }

    pub fn classes(&self) -> Vec<String> {
        let mut out: Vec<String> = self.cells.keys().map(|(c, _)| c.clone()).collect();
        out.sort();
        out.dedup();
        if let Some(i) = out.iter().position(|c| c == LIVE) {
            let live = out.remove(i);
            out.insert(0, live);
        }
        out
    }
}

/// `rust / python` to three decimals, by integer arithmetic (rounded down).
pub fn ratio_text(rust: u64, python: u64) -> String {
    if python == 0 {
        return "undefined (no Python)".into();
    }
    let milli = (u128::from(rust) * 1000) / u128::from(python);
    format!("{}.{:03}", milli / 1000, milli % 1000)
}

fn git(root: &Path, args: &[&str]) -> Result<std::process::Output, String> {
    Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))
}

/// Every tracked `.py` and `.rs` file.
pub fn tracked_sources(root: &Path) -> Result<Vec<String>, String> {
    let out = git(root, &["ls-files", "-z", "--", "*.py", "*.rs"])?;
    if !out.status.success() {
        return Err(format!("git ls-files failed: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    let mut files: Vec<String> = out
        .stdout
        .split(|b| *b == 0)
        .filter(|s| !s.is_empty())
        .map(|s| String::from_utf8_lossy(s).into_owned())
        .collect();
    files.sort();
    Ok(files)
}

/// Count the working tree's tracked sources under `manifest`.
pub fn take(root: &Path, manifest: &Manifest) -> Result<Census, String> {
    let mut census = Census::default();
    for path in tracked_sources(root)? {
        let Some(language) = Language::of_path(&path) else { continue };
        let full = root.join(&path);
        // A tracked file deleted in the working tree is not counted.
        let Ok(bytes) = std::fs::read(&full) else { continue };
        let text = String::from_utf8_lossy(&bytes);
        census.add(manifest.classify(&path), language, code_lines(language, &text));
    }
    Ok(census)
}

/// The manifest at `base`, or `None` when the base has no manifest yet.
pub fn manifest_at(root: &Path, base: &str, rel: &str) -> Result<Option<Manifest>, String> {
    let verify = git(root, &["rev-parse", "--verify", "--quiet", &format!("{base}^{{commit}}")])?;
    if !verify.status.success() {
        return Err(format!("base {base:?} is not a commit"));
    }
    let shown = git(root, &["show", &format!("{base}:{rel}")])?;
    if !shown.status.success() {
        return Ok(None);
    }
    Manifest::parse(&String::from_utf8_lossy(&shown.stdout))
        .map(Some)
        .map_err(|e| format!("manifest at {base}: {e}"))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finding {
    OverBudget { live: u64, max: u64 },
    BudgetRaised { base: u64, head: u64 },
    ExclusionWidened { added: Vec<String> },
}

impl std::fmt::Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OverBudget { live, max } => write!(
                f,
                "live Python is {live} code lines, over python_live_max {max}: port or delete Python, do not add it"
            ),
            Self::BudgetRaised { base, head } => write!(
                f,
                "python_live_max raised from {base} to {head}; the budget only shrinks"
            ),
            Self::ExclusionWidened { added } => write!(
                f,
                "exclusion rules changed beyond removal ({}); widening the exclusions is Jeremy's decision",
                added.join(", ")
            ),
        }
    }
}

/// The budget verdict. Removing a rule (or a field of none) is allowed; any rule at
/// head that is not, in the same order, a rule of the base is a widening.
pub fn check(census: &Census, head: &Manifest, base: Option<&Manifest>) -> Vec<Finding> {
    let mut findings = Vec::new();
    let live = census.get(LIVE, Language::Python).lines;
    if live > head.budget.python_live_max {
        findings.push(Finding::OverBudget { live, max: head.budget.python_live_max });
    }
    if let Some(base) = base {
        if head.budget.python_live_max > base.budget.python_live_max {
            findings.push(Finding::BudgetRaised {
                base: base.budget.python_live_max,
                head: head.budget.python_live_max,
            });
        }
        let mut added = Vec::new();
        let mut cursor = 0usize;
        for rule in &head.rules {
            match base.rules[cursor..].iter().position(|b| b == rule) {
                Some(offset) => cursor += offset + 1,
                None => added.push(format!("{} ({})", rule.class, rule.reason)),
            }
        }
        if !added.is_empty() {
            findings.push(Finding::ExclusionWidened { added });
        }
    }
    findings
}

pub fn render(census: &Census, manifest: &Manifest) -> String {
    let mut out = String::new();
    out.push_str(&format!("{:<12} {:>12} {:>8} {:>12} {:>8}\n", "class", "python", "files", "rust", "files"));
    for class in census.classes() {
        let p = census.get(&class, Language::Python);
        let r = census.get(&class, Language::Rust);
        out.push_str(&format!("{:<12} {:>12} {:>8} {:>12} {:>8}\n", class, p.lines, p.files, r.lines, r.files));
    }
    let (p, r) = (census.total(Language::Python), census.total(Language::Rust));
    out.push_str(&format!("{:<12} {:>12} {:>8} {:>12} {:>8}\n", "all", p.lines, p.files, r.lines, r.files));
    let lp = census.get(LIVE, Language::Python).lines;
    let lr = census.get(LIVE, Language::Rust).lines;
    let target = manifest.target().map(|(a, b)| format!("{a}:{b}")).unwrap_or_default();
    out.push_str(&format!(
        "live rust:python = {} (target {target}); all tracked = {}\n",
        ratio_text(lr, lp),
        ratio_text(r.lines, p.lines)
    ));
    if let Ok((a, b)) = manifest.target() {
        // Live Python at which the target holds with today's live Rust: rust * b / a.
        let at_target = u128::from(lr) * u128::from(b) / u128::from(a);
        out.push_str(&format!("live Python at target with today's Rust: {at_target}\n"));
    }
    out.push_str(&format!(
        "python_live_max = {} (slack {})\n",
        manifest.budget.python_live_max,
        i128::from(manifest.budget.python_live_max) - i128::from(lp)
    ));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::manifest::{Budget, Rule, SCHEMA};

    fn rule(class: &str, prefix: &str) -> Rule {
        Rule {
            class: class.into(),
            path_prefixes: vec![prefix.into()],
            dir_segments: vec![],
            dir_segment_prefixes: vec![],
            file_prefixes: vec![],
            file_suffixes: vec![],
            file_names: vec![],
            reason: class.into(),
        }
    }

    fn manifest(rules: Vec<Rule>, max: u64) -> Manifest {
        Manifest {
            schema: SCHEMA.into(),
            authority_effect: "None".into(),
            decision: "d".into(),
            target_ratio: "4:1".into(),
            rules,
            budget: Budget { python_live_max: max },
        }
    }

    fn census(live_py: u64) -> Census {
        let mut c = Census::default();
        c.add(LIVE, Language::Python, live_py);
        c.add(LIVE, Language::Rust, 4 * live_py);
        c
    }

    #[test]
    fn within_budget_and_unchanged_rules_pass() {
        let m = manifest(vec![rule("mirror", ".claude/")], 100);
        assert!(check(&census(100), &m, Some(&m)).is_empty());
    }

    #[test]
    fn over_budget_fails() {
        let m = manifest(vec![], 99);
        assert_eq!(check(&census(100), &m, None), vec![Finding::OverBudget { live: 100, max: 99 }]);
    }

    #[test]
    fn raised_budget_fails_even_when_within_it() {
        let base = manifest(vec![], 100);
        let head = manifest(vec![], 101);
        assert_eq!(
            check(&census(50), &head, Some(&base)),
            vec![Finding::BudgetRaised { base: 100, head: 101 }]
        );
    }

    #[test]
    fn removing_a_rule_passes_and_adding_or_editing_one_fails() {
        let base = manifest(vec![rule("mirror", ".claude/"), rule("test", "tests/")], 100);
        let fewer = manifest(vec![rule("test", "tests/")], 100);
        assert!(check(&census(10), &fewer, Some(&base)).is_empty());
        let more = manifest(vec![rule("mirror", ".claude/"), rule("test", "tests/"), rule("frozen", "x/")], 100);
        assert!(matches!(check(&census(10), &more, Some(&base))[..], [Finding::ExclusionWidened { .. }]));
        let edited = manifest(vec![rule("mirror", ".codex/"), rule("test", "tests/")], 100);
        assert!(matches!(check(&census(10), &edited, Some(&base))[..], [Finding::ExclusionWidened { .. }]));
        let reordered = manifest(vec![rule("test", "tests/"), rule("mirror", ".claude/")], 100);
        assert!(matches!(check(&census(10), &reordered, Some(&base))[..], [Finding::ExclusionWidened { .. }]));
    }

    #[test]
    fn ratio_text_is_exact_and_rounded_down() {
        assert_eq!(ratio_text(783_380, 724_329), "1.081");
        assert_eq!(ratio_text(4, 1), "4.000");
        assert_eq!(ratio_text(2, 3), "0.666");
        assert_eq!(ratio_text(1, 0), "undefined (no Python)");
    }
}
