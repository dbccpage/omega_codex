//! Structural resolver for the Lean leg of a file contract (EC-16).
//!
//! A contract names Lean obligations as `Module.Path::theorem`. This module
//! checks, over caller-supplied bytes only, that each name resolves to a
//! `theorem` declaration in a module that a lakefile `lean_lib` builds: the
//! module is a declared root or is reached from one by `import`. It never runs
//! Lean and never reads a filesystem.
//!
//! What a pass means, and only that: the name resolves. A resolved name is not
//! a proof. Whether `lake build` succeeded, which axioms the theorem uses and
//! whether its statement says what the contract means are EC-16b's evidence
//! manifest and a reviewer's, not this module's. It therefore never sets a Lean
//! status: every resolution it reports is `STRUCTURAL` only.
//! AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// The one obligation status a contract may state. Proof, correspondence and
/// replay status live in the evidence manifest (EC-16b), never in the contract.
pub const CONTRACT_OBLIGATION_STATUS: &str = "OPEN";

/// One Lean source file, by its path relative to the Lean package root.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanSource {
    pub path: String,
    pub bytes: Vec<u8>,
}

/// The Lean package the obligations must resolve in: its lakefile and every
/// module the caller supplies. Inventory completeness is the caller's claim.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanInventory {
    /// `lakefile.lean` or `lakefile.toml`, chosen by `lakefile_path`'s suffix.
    pub lakefile_path: String,
    pub lakefile: Vec<u8>,
    pub modules: Vec<LeanSource>,
}

/// One obligation row of a contract.
#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct ObligationRow {
    pub id: String,
    pub statement: String,
    /// `Module.Path::theorem`, or `None` until a proof names it.
    pub lean: Option<String>,
    pub status: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum LeanObligationCode {
    /// The name is not `Module.Path::theorem` with Lean identifier parts.
    MalformedName,
    /// Two rows share an id, or `lean_obligations` repeats a name.
    DuplicateObligation,
    /// `lean_obligations` and the rows' `lean` names are different sets.
    ObligationListMismatch,
    /// A row states a status other than `OPEN`.
    ObligationStatusUnbacked,
    /// Names exist but no Lean inventory was supplied to resolve them.
    LeanInventoryMissing,
    /// The lakefile declares no `lean_lib`, or could not be read.
    LakefileInvalid,
    /// The module file is not in the inventory.
    ModuleMissing,
    /// The module is not a `lean_lib` root and no root imports it.
    ModuleNotBuilt,
    /// The module has no `theorem` declaration of that name.
    TheoremMissing,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct LeanObligationFinding {
    pub code: LeanObligationCode,
    pub obligation: String,
    pub detail: String,
}

/// A name that resolved. `status` is always `STRUCTURAL`; `lean_status` is
/// always `NOT_SET` (EC-16b binds the build result).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ResolvedObligation {
    pub name: String,
    pub module_path: String,
    pub status: &'static str,
    pub lean_status: &'static str,
}

#[derive(Debug, Default, Serialize)]
pub struct LeanObligationReport {
    pub resolved: Vec<ResolvedObligation>,
    pub findings: BTreeSet<LeanObligationFinding>,
}

impl LeanObligationReport {
    fn finding(&mut self, code: LeanObligationCode, obligation: &str, detail: impl Into<String>) {
        self.findings.insert(LeanObligationFinding {
            code,
            obligation: obligation.to_owned(),
            detail: detail.into(),
        });
    }
}

fn identifier(part: &str) -> bool {
    let mut chars = part.chars();
    chars
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?')
}

/// Split `A.B::name` into the module `A.B` and the theorem `name`.
pub fn parse_obligation_name(name: &str) -> Option<(&str, &str)> {
    let (module, theorem) = name.split_once("::")?;
    let dotted = |s: &str| !s.is_empty() && s.split('.').all(identifier);
    (dotted(module) && dotted(theorem) && !theorem.contains("::")).then_some((module, theorem))
}

/// Lean text with line and (nested) block comments and string literals blanked,
/// so a declaration inside a comment or a string is never counted.
pub fn strip_comments(text: &str) -> String {
    let bytes: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let (mut i, mut depth) = (0usize, 0usize);
    let mut in_string = false;
    while i < bytes.len() {
        let c = bytes[i];
        let next = bytes.get(i + 1).copied();
        if depth > 0 {
            if c == '/' && next == Some('-') {
                depth += 1;
                i += 2;
            } else if c == '-' && next == Some('/') {
                depth -= 1;
                i += 2;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_string {
            if c == '\\' {
                i += 2;
                continue;
            }
            if c == '"' {
                in_string = false;
            }
            if c == '\n' {
                out.push('\n');
            }
            i += 1;
            continue;
        }
        match (c, next) {
            ('/', Some('-')) => {
                depth = 1;
                i += 2;
            }
            ('-', Some('-')) => {
                while i < bytes.len() && bytes[i] != '\n' {
                    i += 1;
                }
            }
            ('"', _) => {
                in_string = true;
                out.push(' ');
                i += 1;
            }
            _ => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/// Fully qualified names of the public `theorem` declarations in a module.
/// `namespace N` / `end N` prefix names; `private theorem` is not exported.
pub fn declared_theorems(text: &str) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut scopes: Vec<String> = Vec::new();
    for line in strip_comments(text).lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        match words.as_slice() {
            ["namespace", name, ..] => scopes.push((*name).to_owned()),
            ["section", ..] => scopes.push(String::new()),
            ["end", ..] => {
                scopes.pop();
            }
            _ => {}
        }
        let mut rest = words.as_slice();
        while let [first, tail @ ..] = rest {
            if matches!(*first, "protected" | "noncomputable" | "nonrec") || first.starts_with("@[")
            {
                rest = tail;
            } else {
                break;
            }
        }
        if let ["theorem", name, ..] = rest {
            let name = name.trim_end_matches(':');
            let prefix: Vec<&str> = scopes
                .iter()
                .filter(|s| !s.is_empty())
                .map(String::as_str)
                .collect();
            let full = if prefix.is_empty() || name.starts_with("_root_.") {
                name.trim_start_matches("_root_.").to_owned()
            } else {
                format!("{}.{name}", prefix.join("."))
            };
            names.insert(full);
        }
    }
    names
}

/// The `import` targets at the head of a module.
pub fn imports(text: &str) -> Vec<String> {
    strip_comments(text)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("import "))
        .flat_map(|rest| rest.split_whitespace().map(str::to_owned).collect::<Vec<_>>())
        .collect()
}

fn unquote(s: &str) -> &str {
    s.trim()
        .trim_matches(|c| c == '"' || c == '«' || c == '»' || c == '`')
}

/// Root modules of every `lean_lib` in a lakefile (`roots` when declared,
/// otherwise the library name).
pub fn lean_lib_roots(lakefile_path: &str, text: &str) -> BTreeSet<String> {
    let mut roots = BTreeSet::new();
    if lakefile_path.ends_with(".toml") {
        let mut in_lib = false;
        let (mut name, mut declared): (Option<String>, Vec<String>) = (None, Vec::new());
        let mut flush = |name: &mut Option<String>, declared: &mut Vec<String>| {
            if declared.is_empty() {
                roots.extend(name.take());
            } else {
                roots.extend(declared.drain(..));
                name.take();
            }
        };
        for line in text.lines().map(str::trim) {
            if line.starts_with('[') {
                if in_lib {
                    flush(&mut name, &mut declared);
                }
                in_lib = line == "[[lean_lib]]";
                continue;
            }
            if !in_lib {
                continue;
            }
            if let Some((key, value)) = line.split_once('=') {
                match key.trim() {
                    "name" => name = Some(unquote(value).to_owned()),
                    "roots" => declared = value
                        .trim()
                        .trim_start_matches('[')
                        .trim_end_matches(']')
                        .split(',')
                        .map(unquote)
                        .filter(|s| !s.is_empty())
                        .map(str::to_owned)
                        .collect(),
                    _ => {}
                }
            }
        }
        if in_lib {
            flush(&mut name, &mut declared);
        }
    } else {
        let stripped = strip_comments(text);
        let mut words = stripped.split_whitespace().peekable();
        while let Some(word) = words.next() {
            if word == "lean_lib" {
                if let Some(name) = words.next() {
                    roots.insert(unquote(name.trim_end_matches(" where")).to_owned());
                }
            }
        }
        // `roots := #[`A, `B]` overrides the name; collect any such list too.
        for line in stripped.lines() {
            if let Some((_, list)) = line.split_once("roots :=") {
                for item in list
                    .trim()
                    .trim_start_matches("#[")
                    .trim_end_matches(']')
                    .split(',')
                {
                    let item = unquote(item);
                    if !item.is_empty() {
                        roots.insert(item.to_owned());
                    }
                }
            }
        }
    }
    roots
}

fn module_file(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}

/// Check one contract's obligation rows and `lean_obligations` names.
pub fn resolve_obligations(
    lean_obligations: &[String],
    rows: &[ObligationRow],
    inventory: Option<&LeanInventory>,
) -> LeanObligationReport {
    use LeanObligationCode as Code;
    let mut report = LeanObligationReport::default();
    let mut ids = BTreeSet::new();
    let mut row_names = BTreeSet::new();
    for row in rows {
        if row.id.trim().is_empty() || !ids.insert(row.id.as_str()) {
            report.finding(Code::DuplicateObligation, &row.id, "obligation id empty or repeated");
        }
        if row.status != CONTRACT_OBLIGATION_STATUS {
            report.finding(
                Code::ObligationStatusUnbacked,
                &row.id,
                format!(
                    "status {:?}: a contract states OPEN only; proof status is set by the evidence manifest",
                    row.status
                ),
            );
        }
        if let Some(name) = &row.lean {
            row_names.insert(name.as_str());
        }
    }
    let mut listed = BTreeSet::new();
    for name in lean_obligations {
        if !listed.insert(name.as_str()) {
            report.finding(Code::DuplicateObligation, name, "listed twice");
        }
    }
    if !rows.is_empty() && listed != row_names {
        report.finding(
            Code::ObligationListMismatch,
            "",
            format!("lean_obligations {listed:?} != named rows {row_names:?}"),
        );
    }
    let names: BTreeSet<&str> = listed.union(&row_names).copied().collect();
    if names.is_empty() {
        return report;
    }
    let Some(inventory) = inventory else {
        for name in names {
            report.finding(Code::LeanInventoryMissing, name, "no Lean inventory supplied");
        }
        return report;
    };
    let lakefile = String::from_utf8_lossy(&inventory.lakefile);
    let roots = lean_lib_roots(&inventory.lakefile_path, &lakefile);
    if roots.is_empty() {
        report.finding(Code::LakefileInvalid, &inventory.lakefile_path, "no lean_lib declared");
        return report;
    }
    let files: BTreeMap<&str, String> = inventory
        .modules
        .iter()
        .map(|m| (m.path.as_str(), String::from_utf8_lossy(&m.bytes).into_owned()))
        .collect();
    let mut built: BTreeSet<String> = BTreeSet::new();
    let mut frontier: Vec<String> = roots.iter().cloned().collect();
    while let Some(module) = frontier.pop() {
        if !built.insert(module.clone()) {
            continue;
        }
        if let Some(text) = files.get(module_file(&module).as_str()) {
            frontier.extend(imports(text));
        }
    }
    for name in names {
        let Some((module, theorem)) = parse_obligation_name(name) else {
            report.finding(Code::MalformedName, name, "expected Module.Path::theorem");
            continue;
        };
        let path = module_file(module);
        let Some(text) = files.get(path.as_str()) else {
            report.finding(Code::ModuleMissing, name, path);
            continue;
        };
        if !built.contains(module) {
            report.finding(
                Code::ModuleNotBuilt,
                name,
                format!("{module} is not a lean_lib root of {:?} and no root imports it", roots),
            );
            continue;
        }
        if !declared_theorems(text).contains(theorem) {
            report.finding(Code::TheoremMissing, name, format!("no theorem {theorem} in {path}"));
            continue;
        }
        report.resolved.push(ResolvedObligation {
            name: name.to_owned(),
            module_path: path,
            status: "STRUCTURAL",
            lean_status: "NOT_SET",
        });
    }
    report
}
