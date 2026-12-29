//! Audit of the WDP derivation papers under `dag/derivations/` for structure, claim
//! hygiene, DAG binding, Lean declarations, oracle module and test files. Port of the
//! former `scripts/audit_wdp_derivation_papers.py`.
//!
//! For each paper this checks, and nothing more:
//! 1. The four section headers `## §1.` to `## §4.` are present, verbatim.
//! 2. No claim-hygiene forbidden term occurs (whole words, any case).
//! 3. The YAML frontmatter has `id`, `code`, `lean_module`, `lean_theorems`.
//! 4. `id`, `code`, `lean_module` agree with `dag/derivation_dag.json`
//!    (`lean_module: "NONE"` and `lean_theorems: []` when the DAG node has no Lean module).
//! 5. The Lean module file exists under `lean4/`, each declared theorem name occurs in it
//!    (as a declaration or as a whole word), and a name that is a `theorem`/`lemma`
//!    declaration there is registered on the DAG node.
//! 6. The oracle file exists and is not a generic core fallback where one is disallowed.
//! 7. The four test-tier files exist in the expected place, and the unit-tier file
//!    mentions the oracle's module path.
//!
//! The text of a Lean theorem is not read beyond its name; no Lean is run.
//!
//! Frontmatter vocabulary. The papers were written against the Python kernels
//! (`python_oracle: "code/python/src/..."`, tiers under `code/python/tests/<tier>/`).
//! This port also accepts the Rust kernels: the oracle key `rust_oracle` (preferred when
//! both are present) with a path under `code/rust/src/`, and tier files under
//! `code/rust/tests/<tier>/` or `code/rust/tests/port/`. For a Rust oracle the unit file
//! must mention its module path with `::` separators (or, for a nested module, the parent
//! path), the counterpart of the dotted Python path. Tier files may also be the tests of a
//! check crate, `code/rust/src/checks/<crate>/tests/`.
//!
//! A gap is not an error. A paper whose Python oracle computed nothing and was never ported
//! declares `rust_oracle: "NONE_YET"` together with a non-empty `rust_oracle_gap: "..."`
//! saying why. The audit skips the oracle-file and unit-reference checks for that paper, lists
//! it under "Oracle gaps (no Rust check yet)" and counts it; the paper is not verified by an
//! oracle. `NONE_YET` without a reason is an error.

use crate::jsonw::J;
use crate::jsonx::{self, chars, find_all, find_first, lit_at, py_repr_str, skip_ws, text_of, word_at};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

pub const TARGET_DIRS: [&str; 3] = ["01_pregenesis", "03_finite_obstruction", "06_wdp"];

/// In this order: the first phrase that matches at a position is the one reported.
pub const FORBIDDEN_PHRASES: [&str; 29] = [
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "guarantee",
    "guaranteed",
    "guaranteeing",
    "mathematically verifies",
    "mathematically verify",
    "mathematically verified",
    "mathematical verification",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "flawlessly",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "metaphysical",
    "ontology",
    "philosophy",
    "philosophical",
];

pub const REQUIRED_SECTIONS: [&str; 4] = [
    "## §1. Mathematical Statement",
    "## §2. Formal Proof Correspondence",
    "## §3. Computational Complexity / Mechanics",
    "## §4. Falsification Criteria / Negative Controls",
];

pub const ALLOWED_WDP_CORE_MODULES: [&str; 2] = ["WitnessedDifference.Core", "WitnessedDifference.Difference"];

pub const DISALLOWED_PO_CORE_NODES: [&str; 7] =
    ["TFQ-0679", "TFQ-0680", "TFQ-0681", "TFQ-0682", "TFQ-0683", "TFQ-0684", "TFQ-0685"];

/// Generic core modules of the WDP kernel (Python original and its Rust port).
pub const WDP_CORE_ORACLES: [&str; 2] = ["code/python/src/wdp/core.py", "code/rust/wdp/core_types.rs"];
/// Generic core modules of the PO kernel (Python original and its Rust port).
pub const PO_CORE_ORACLES: [&str; 2] = ["code/python/src/po/core.py", "code/rust/po/core_types.rs"];

/// Read a text file as Python's `read_text` does: `\r\n` and lone `\r` become `\n`.
pub fn read_text(path: &Path) -> std::io::Result<String> {
    // Prevent path traversal attacks by rejecting paths containing '..'.
    if path.components().any(|c| c == std::path::Component::ParentDir) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Invalid input: {}", path.display()),
        ));
    }
    Ok(std::fs::read_to_string(path)?.replace("\r\n", "\n").replace('\r', "\n"))
}

/// Forbidden terms in `content`, in order of occurrence, as written there.
pub fn forbidden_terms(content: &str) -> Vec<String> {
    let t = chars(content);
    find_all(&t, |t, i| FORBIDDEN_PHRASES.iter().find_map(|p| word_at(t, i, p, true)))
        .into_iter()
        .map(|(a, b)| text_of(&t[a..b]))
        .collect()
}

/// `<key>\s*"([^"]+)"`, first match anywhere in `fm` (as `re.search`; so `id:` is also
/// found inside `uuid:` when no earlier `id:` matches).
fn key_quoted(fm: &[char], key: &str) -> Option<String> {
    find_first(fm, |t, i| {
        let j = skip_ws(t, lit_at(t, i, key, false)?);
        let open = lit_at(t, j, "\"", false)?;
        let mut k = open;
        while k < t.len() && t[k] != '"' {
            k += 1;
        }
        (k > open && k < t.len()).then_some(k + 1)
    })
    .map(|(a, b)| {
        let s = text_of(&fm[a..b]);
        let first = s.find('"').map(|p| p + 1).unwrap_or(0);
        s[first..s.len() - 1].to_string()
    })
}

/// The first quoted, non-empty string of a line.
fn first_quoted(line: &str) -> Option<String> {
    let t = chars(line);
    (0..t.len()).find_map(|i| {
        if t[i] != '"' {
            return None;
        }
        let end = (i + 1..t.len()).find(|&k| t[k] == '"')?;
        (end > i + 1).then(|| text_of(&t[i + 1..end]))
    })
}

/// The `lean_theorems:` block list of the frontmatter: the first occurrence of
/// `lean_theorems:` followed by a line break and one or more `- "name"` items.
fn theorem_block(fm: &[char]) -> Option<Vec<String>> {
    let item = |t: &[char], i: usize| -> Option<usize> {
        let j = skip_ws(t, lit_at(t, skip_ws(t, i), "-", false)?);
        let open = lit_at(t, j, "\"", false)?;
        let mut k = open;
        while k < t.len() && t[k] != '"' {
            k += 1;
        }
        (k > open && k < t.len()).then_some(k + 1)
    };
    for (_, after) in find_all(fm, |t, i| lit_at(t, i, "lean_theorems:", false)) {
        let ws_end = skip_ws(fm, after);
        if !fm[after..ws_end].contains(&'\n') {
            continue;
        }
        let mut end = match item(fm, ws_end) {
            Some(e) => e,
            None => continue,
        };
        while let Some(e) = item(fm, end) {
            end = e;
        }
        let group = text_of(&fm[ws_end..end]);
        return Some(group.trim().split('\n').filter(|l| !l.trim().is_empty()).filter_map(first_quoted).collect());
    }
    None
}

/// Names declared at a line start: `(protected\s+)?(<keyword>)\s+([a-zA-Z0-9_']+)`.
fn declared_names(lean: &[char], keywords: &[&str]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for i in 0..lean.len() {
        if i > 0 && lean[i - 1] != '\n' {
            continue;
        }
        let mut j = i;
        if let Some(k) = lit_at(lean, j, "protected", false) {
            let w = skip_ws(lean, k);
            if w > k {
                j = w;
            }
        }
        // Without the optional prefix the keyword must start the line.
        for start in [j, i] {
            let kw_end = match keywords.iter().find_map(|kw| lit_at(lean, start, kw, false)) {
                Some(e) => e,
                None => continue,
            };
            let name_start = skip_ws(lean, kw_end);
            if name_start == kw_end {
                continue;
            }
            let mut e = name_start;
            while e < lean.len() && (lean[e].is_ascii_alphanumeric() || lean[e] == '_' || lean[e] == '\'') {
                e += 1;
            }
            if e > name_start {
                out.insert(text_of(&lean[name_start..e]));
                break;
            }
        }
    }
    out
}

fn has_word(text: &[char], word: &str) -> bool {
    !word.is_empty() && find_first(text, |t, i| word_at(t, i, word, false)).is_some()
}

/// The module path parts of an oracle file under `prefix`, without its extension
/// (a trailing `mod` is dropped for Rust).
fn module_parts(oracle_rel: &str, prefix: &str, ext: &str) -> Option<Vec<String>> {
    let rest = oracle_rel.strip_prefix(prefix)?;
    let rest = rest.strip_suffix(ext).unwrap_or(rest);
    let mut parts: Vec<String> = rest.split('/').filter(|p| !p.is_empty()).map(String::from).collect();
    if ext == ".rs" && parts.len() > 1 && parts.last().map(String::as_str) == Some("mod") {
        parts.pop();
    }
    (!parts.is_empty()).then_some(parts)
}

/// Does the unit test file mention the module (or, for a nested module, the package) of
/// the oracle? Python oracles are matched by dotted path, Rust oracles by `::` path, any
/// other file by its stem as a whole word.
pub fn unit_test_references_oracle(unit_rel: &str, oracle_rel: &str, root: &Path) -> bool {
    let unit_text = match read_text(&root.join(unit_rel)) {
        Ok(t) => chars(&t),
        Err(_) => return false,
    };
    if let Some(parts) = module_parts(oracle_rel, "code/python/src/", ".py") {
        if has_word(&unit_text, &parts.join(".")) {
            return true;
        }
        if parts.len() >= 3 || parts[0] == "gauge_selection" {
            return has_word(&unit_text, &parts[..parts.len() - 1].join("."));
        }
        return false;
    }
    if let Some(parts) = module_parts(oracle_rel, "code/rust", ".rs") {
        if has_word(&unit_text, &parts.join("::")) {
            return true;
        }
        let top_generic = parts[0] == "wdp" || parts[0] == "po";
        if parts.len() >= 3 || (parts.len() == 2 && !top_generic) {
            return has_word(&unit_text, &parts[..parts.len() - 1].join("::"));
        }
        return false;
    }
    let name = oracle_rel.rsplit('/').next().unwrap_or(oracle_rel);
    let stem = name.rsplit_once('.').map(|(s, _)| s).filter(|s| !s.is_empty()).unwrap_or(name);
    has_word(&unit_text, stem)
}

fn normalize_thm_name<'a>(thm: &'a str, mod_name: &str) -> &'a str {
    thm.strip_prefix(mod_name).and_then(|r| r.strip_prefix('.')).unwrap_or(thm)
}

fn last_segment(thm: &str) -> &str {
    thm.rsplit('.').next().unwrap_or(thm)
}

/// Audit one paper's markdown text; returns (errors, number of theorem names looked up).
pub fn audit_single_paper_text(
    paper_name: &str,
    content: &str,
    dag_nodes_by_id: &HashMap<String, &J>,
    root: &Path,
    modules_verified: &mut BTreeSet<String>,
) -> (Vec<String>, usize) {
    let mut errors: Vec<String> = Vec::new();
    let mut theorems_verified = 0usize;
    let lean_dir = root.join("lean4");

    // 1. Section headers
    for sec in REQUIRED_SECTIONS {
        if !content.contains(sec) {
            errors.push(format!("{paper_name}: Missing required section header '{sec}'"));
        }
    }

    // 2. Claim hygiene forbidden terms
    for term in forbidden_terms(content) {
        errors.push(format!("{paper_name}: Forbidden Claim Hygiene term '{term}' found"));
    }

    // 3. YAML frontmatter: the text starts with "---\n" and runs to the first "\n---"
    let fm = match content.strip_prefix("---\n").and_then(|rest| rest.find("\n---").map(|e| &rest[..e])) {
        Some(fm) => chars(fm),
        None => {
            errors.push(format!("{paper_name}: Missing YAML frontmatter"));
            return (errors, theorems_verified);
        }
    };
    let (nid, code_val, mod_name) =
        match (key_quoted(&fm, "id:"), key_quoted(&fm, "code:"), key_quoted(&fm, "lean_module:")) {
            (Some(a), Some(b), Some(c)) => (a, b, c),
            _ => {
                errors.push(format!("{paper_name}: Missing 'id', 'code', or 'lean_module' in YAML frontmatter"));
                return (errors, theorems_verified);
            }
        };

    // 4. Cross-check against dag/derivation_dag.json
    let dag_node = match dag_nodes_by_id.get(&nid) {
        Some(n) => *n,
        None => {
            errors.push(format!("{paper_name}: Node id '{nid}' not found in dag/derivation_dag.json"));
            return (errors, theorems_verified);
        }
    };
    let dag_code = jsonx::py_str(dag_node.g("code"));
    if dag_code != code_val {
        errors.push(format!("{paper_name}: code '{code_val}' does not match DAG node {nid} code '{dag_code}'"));
    }
    let dag_lean_mod = dag_node.g("artifacts").g("lean_module");
    let dag_lean_thms: Vec<&str> = dag_node.g("artifacts").g("lean_theorems").str_items();

    let empty_thms = find_first(&fm, |t, i| {
        let j = skip_ws(t, lit_at(t, i, "lean_theorems:", false)?);
        let k = skip_ws(t, lit_at(t, j, "[", false)?);
        lit_at(t, k, "]", false)
    })
    .is_some();
    let thm_list: Vec<String> = if empty_thms {
        Vec::new()
    } else {
        match theorem_block(&fm) {
            Some(l) => l,
            None => {
                errors.push(format!("{paper_name}: Missing or malformed 'lean_theorems' in YAML frontmatter"));
                return (errors, theorems_verified);
            }
        }
    };

    if dag_lean_mod == &J::Null {
        if mod_name != "NONE" || !thm_list.is_empty() {
            let listed: Vec<String> = thm_list.iter().map(|t| py_repr_str(t)).collect();
            errors.push(format!(
                "{paper_name}: DAG node {nid} has lean_module=null, so manuscript must declare \
                 lean_module: \"NONE\" and lean_theorems: [] (got lean_module={}, lean_theorems=[{}])",
                py_repr_str(&mod_name),
                listed.join(", ")
            ));
        }
    } else {
        let dag_mod = jsonx::py_str(dag_lean_mod);
        if mod_name != dag_mod {
            errors.push(format!(
                "{paper_name}: lean_module '{mod_name}' does not match DAG node {nid} lean_module '{dag_mod}'"
            ));
        }
        if thm_list.is_empty() {
            errors.push(format!("{paper_name}: Missing or empty 'lean_theorems' for Lean-backed node {nid}"));
            return (errors, theorems_verified);
        }

        // 5. Lean module file and theorem names
        let rel_lean_path = format!("{}.lean", mod_name.replace('.', "/"));
        let lean_file = lean_dir.join(&rel_lean_path);
        let lean_text = match lean_file.is_file().then(|| read_text(&lean_file)) {
            Some(Ok(t)) => chars(&t),
            _ => {
                errors.push(format!(
                    "{paper_name}: Declared lean_module '{mod_name}' file not found: lean4/{rel_lean_path}"
                ));
                return (errors, theorems_verified);
            }
        };
        modules_verified.insert(mod_name.clone());

        let decls = declared_names(&lean_text, &["theorem", "lemma", "def", "inductive", "structure", "class"]);
        let thm_only_decls = declared_names(&lean_text, &["theorem", "lemma"]);
        let mut dag_norm_thms: BTreeSet<&str> = BTreeSet::new();
        for t in &dag_lean_thms {
            dag_norm_thms.insert(normalize_thm_name(t, &mod_name));
            dag_norm_thms.insert(last_segment(t));
        }

        for thm in &thm_list {
            theorems_verified += 1;
            let short_thm = last_segment(thm);
            let norm_thm = normalize_thm_name(thm, &mod_name);
            if !decls.contains(short_thm) && !has_word(&lean_text, short_thm) {
                errors.push(format!(
                    "{paper_name}: Declared theorem '{thm}' not found in {mod_name} (lean4/{rel_lean_path})"
                ));
            }
            if thm_only_decls.contains(short_thm)
                && !dag_norm_thms.is_empty()
                && !dag_norm_thms.contains(norm_thm)
                && !dag_norm_thms.contains(short_thm)
            {
                errors.push(format!(
                    "{paper_name}: Declared theorem '{thm}' is not registered on DAG node {nid} \
                     in dag/derivation_dag.json"
                ));
            }
        }
    }

    // 6. Oracle existence and domain-specificity (or a declared gap)
    let declared_gap = key_quoted(&fm, "rust_oracle:").as_deref() == Some(ORACLE_GAP);
    if declared_gap && oracle_gap_reason(content).is_none() {
        errors.push(format!(
            "{paper_name}: rust_oracle \"{ORACLE_GAP}\" needs a non-empty rust_oracle_gap reason"
        ));
    }
    let oracle = if declared_gap { None } else { key_quoted(&fm, "rust_oracle:") }
        .map(|p| ("rust_oracle", p))
        .or_else(|| key_quoted(&fm, "python_oracle:").map(|p| ("python_oracle", p)));
    let mut oracle_rel = String::new();
    match oracle {
        None if declared_gap => {}
        None => errors.push(format!("{paper_name}: Missing 'rust_oracle' (or 'python_oracle') in YAML frontmatter")),
        Some((key, rel)) => {
            if !root.join(&rel).is_file() {
                errors.push(format!("{paper_name}: Declared {key} '{rel}' file not found on disk"));
            }
            if WDP_CORE_ORACLES.contains(&rel.as_str()) && !ALLOWED_WDP_CORE_MODULES.contains(&mod_name.as_str()) {
                errors.push(format!(
                    "{paper_name}: Generic fallback {key} '{rel}' is not permitted for lean_module '{mod_name}'"
                ));
            }
            if PO_CORE_ORACLES.contains(&rel.as_str()) && DISALLOWED_PO_CORE_NODES.contains(&nid.as_str()) {
                errors.push(format!(
                    "{paper_name}: Generic fallback {key} '{rel}' is not permitted for node '{nid}' ({mod_name})"
                ));
            }
            oracle_rel = rel;
        }
    }

    // 7. Four test tiers: location, existence, and unit-to-oracle reference
    for tier in ["unit", "integration", "e2e", "mutation"] {
        let tier_rel = match key_quoted(&fm, &format!("{tier}:")) {
            Some(t) => t,
            None => {
                errors.push(format!("{paper_name}: Missing test_tiers.{tier} in YAML frontmatter"));
                continue;
            }
        };
        let prefixes =
            [format!("code/python/tests/{tier}/"), format!("code/rust/tests/{tier}/"), "code/rust/tests/port".to_string()];
        if !prefixes.iter().any(|p| tier_rel.starts_with(p)) && !is_check_crate_test(&tier_rel)
            && !tier_rel.starts_with("code/rust/tests/spine")
            && !tier_rel.starts_with("code/rust/tests/presentation") {
            errors.push(format!(
                "{paper_name}: test_tiers.{tier} '{tier_rel}' must reside under '{}', '{}', '{}', 'code/rust/tests/spine', 'code/rust/tests/presentation' or 'code/rust/src/checks/<crate>/tests/'",
                prefixes[0], prefixes[1], prefixes[2]
            ));
        }
        if !root.join(&tier_rel).is_file() {
            errors.push(format!("{paper_name}: Declared test_tiers.{tier} '{tier_rel}' file not found on disk"));
        } else if tier == "unit"
            && !oracle_rel.is_empty()
            && root.join(&oracle_rel).is_file()
            && !unit_test_references_oracle(&tier_rel, &oracle_rel, root)
        {
            errors.push(format!(
                "{paper_name}: test_tiers.unit '{tier_rel}' does not import or reference declared oracle '{oracle_rel}'"
            ));
        }
    }

    (errors, theorems_verified)
}

/// The `rust_oracle` value of a paper that has no Rust check yet.
pub const ORACLE_GAP: &str = "NONE_YET";

/// The reason a paper gives for its oracle gap, when it declares `rust_oracle: "NONE_YET"`
/// with a non-empty `rust_oracle_gap`.
pub fn oracle_gap_reason(content: &str) -> Option<String> {
    let fm = chars(content); // the frontmatter comes first and key_quoted takes the first match
    if key_quoted(&fm, "rust_oracle:").as_deref() != Some(ORACLE_GAP) {
        return None;
    }
    key_quoted(&fm, "rust_oracle_gap:").filter(|r| !r.trim().is_empty())
}

/// A test file of a check crate: `code/rust/src/checks/<crate>/tests/<file>.rs`.
fn is_check_crate_test(rel: &str) -> bool {
    let Some(rest) = rel.strip_prefix("code/rust/checks") else { return false };
    let parts: Vec<&str> = rest.split('/').collect();
    parts.len() == 3 && !parts[0].is_empty() && parts[1] == "tests" && parts[2].ends_with(".rs")
}

/// The DAG nodes keyed by id.
pub fn nodes_by_id(dag: &J) -> HashMap<String, &J> {
    dag.g("nodes").items().iter().filter_map(|n| n.g("id").as_str().map(|id| (id.to_string(), n))).collect()
}

/// Audit every `*.md` paper of the three target directories. Returns (exit status, report text).
pub fn audit_papers(root: &Path) -> (i32, String) {
    let mut out = String::new();
    let dag = match jsonx::parse_file(&root.join("dag").join("derivation_dag.json")) {
        Ok(d) => d,
        Err(e) => return (1, format!("AUDIT FAILED: cannot read the DAG: {e}\n")),
    };
    let by_id = nodes_by_id(&dag);

    let mut files: Vec<std::path::PathBuf> = Vec::new();
    for d in TARGET_DIRS {
        let dir = root.join("dag").join("derivations").join(d);
        let mut here: Vec<std::path::PathBuf> = match std::fs::read_dir(&dir) {
            Ok(rd) => rd
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.is_file() && p.extension().is_some_and(|x| x == "md"))
                .collect(),
            Err(_) => Vec::new(),
        };
        here.sort();
        files.extend(here);
    }
    let names: Vec<String> = TARGET_DIRS.iter().map(|d| py_repr_str(d)).collect();
    out.push_str(&format!("Auditing {} derivation papers across [{}]...\n", files.len(), names.join(", ")));

    let mut errors: Vec<String> = Vec::new();
    let mut total = 0usize;
    let mut modules_verified: BTreeSet<String> = BTreeSet::new();
    let mut gaps: Vec<(String, String)> = Vec::new();
    for path in &files {
        let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        match read_text(path) {
            Ok(text) => {
                if let Some(reason) = oracle_gap_reason(&text) {
                    gaps.push((name.clone(), reason));
                }
                let (errs, n) = audit_single_paper_text(&name, &text, &by_id, root, &mut modules_verified);
                errors.extend(errs);
                total += n;
            }
            Err(e) => errors.push(format!("{name}: cannot be read: {e}")),
        }
    }

    if !errors.is_empty() {
        out.push_str(&format!("\nAUDIT FAILED with {} error(s):\n", errors.len()));
        for err in &errors {
            out.push_str(&format!("  [ERROR] {err}\n"));
        }
        return (1, out);
    }
    out.push_str("\nAUDIT PASSED:\n");
    out.push_str(&format!("  - Papers audited: {}\n", files.len()));
    out.push_str(&format!("  - Papers with a Rust oracle: {}\n", files.len() - gaps.len()));
    out.push_str(&format!("  - Oracle gaps (no Rust check yet): {}\n", gaps.len()));
    out.push_str(&format!("  - Verified Lean modules: {}\n", modules_verified.len()));
    out.push_str(&format!("  - Verified Lean theorems: {total}\n"));
    out.push_str(
        "  - All structural sections, DAG bindings, domain-bound oracles, \
         Pillar 3 test_tiers, and Claim Hygiene tokens strictly satisfied, except that the \
         oracle gaps below have no oracle.\n",
    );
    if !gaps.is_empty() {
        out.push_str("\nOracle gaps (no Rust check yet):\n");
        for (name, reason) in &gaps {
            out.push_str(&format!("  [GAP] {name}: {reason}\n"));
        }
    }
    (0, out)
}

pub fn main(_args: &[String]) -> i32 {
    let (code, text) = audit_papers(&codex_check_common::repo_root());
    print!("{text}");
    code
}
