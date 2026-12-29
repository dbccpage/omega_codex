//! Receipt verification: payload digests and source-bound Lean receipts.
//!
//! Port of `code/python/src/wdp/standalone_calculi/receipt_verifiers.py`.
//! Reconstructed from the Python; the JSON escaping is adapted as noted in
//! `pyjson.rs`, and SHA-256 is local (`sha256.rs`).
//!
//! Evidence levels:
//! - `PayloadDigest`: the receipt's payload hashes to its stated SHA-256.
//!   Theorem names in `lean_theorems` are only recorded as declared.
//! - `SourceIntegrity`: the bound `.lean` file and its direct imports match
//!   their stated SHA-256 digests, a text scan finds no `axiom`/`opaque`/
//!   `constant` declaration or proof escape (`sorry`, `admit`,
//!   `native_decide`, `implemented_by`, `extern`), the stated direct imports
//!   are exactly the source's non-toolchain imports, and the receipt's
//!   theorem keys match exactly the source's non-private theorem
//!   declarations by name. No proof is checked; `theorems_verified` is empty.
//! - `LeanChecked`: as above, and a caller-supplied checker (which must run
//!   the pinned Lean build and axiom census) returned the same source digest,
//!   toolchain and per-theorem axiom sets. Only then is `theorems_verified`
//!   filled. This module does not run Lean itself.
//!
//! Differences from the Python: a source that is not valid UTF-8 is refused
//! (`InvalidInput`) where the Python raised; a checker result whose
//! `dependencies` is a non-object is treated as a census mismatch where the
//! Python raised `AttributeError`; payloads containing non-integer numbers
//! fail the digest check (see `pyjson.rs`).

use super::lean_text::{
    declared_theorem_full_names, has_untrusted_construct, import_lines, strip_lean_comments,
};
use super::outcome::{refuse, Outcome, RefusalCode};
use super::pyjson::{dumps_sorted, parse, Json};
use super::sha256::{is_hex64, sha256_hex};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

const ALLOWED_LEAN_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];

/// What a report's acceptance rests on (see the module docs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Evidence {
    PayloadDigest,
    SourceIntegrity,
    LeanChecked,
}

impl Evidence {
    /// The Python string value.
    pub fn as_str(self) -> &'static str {
        match self {
            Evidence::PayloadDigest => "payload_digest",
            Evidence::SourceIntegrity => "source_integrity",
            Evidence::LeanChecked => "lean_checked",
        }
    }
}

/// Verification report. `theorems_verified` is non-empty only for `LeanChecked`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptVerificationReport {
    pub receipt_path: String,
    pub valid: bool,
    pub theorems_verified: Vec<String>,
    pub digest_verified: bool,
    pub authority_effect_none: bool,
    pub declared_theorems: Vec<String>,
    pub evidence: Evidence,
}

/// A Lean checker maps a module name (`lean4/A/B.lean` -> `A.B`) to a freshly
/// produced receipt object (`verified`, `source_sha256`, `toolchain`,
/// `dependencies`), or an error message when the module does not compile or
/// the census fails.
pub type LeanChecker<'a> = &'a dyn Fn(&str) -> Result<Json, String>;

/// SHA-256 of Python's `json.dumps(data, sort_keys=True)` equals `expected_digest`
/// (64 hex digits, either case). `data` must be a non-empty object.
pub fn verify_payload_digest(data: &Json, expected_digest: &str) -> bool {
    match data.as_object() {
        Some(fields) if !fields.is_empty() => {}
        _ => return false,
    }
    if !is_hex64(expected_digest) {
        return false;
    }
    match dumps_sorted(data) {
        Ok(text) => sha256_hex(text.as_bytes()) == expected_digest.to_ascii_lowercase(),
        Err(_) => false,
    }
}

fn is_str_list(v: &Json) -> Option<Vec<String>> {
    v.as_array()?
        .iter()
        .map(|x| x.as_str().map(str::to_string))
        .collect()
}

fn py_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| format!("'{s}'")).collect();
    format!("[{}]", inner.join(", "))
}

fn sorted(set: &BTreeSet<String>) -> Vec<String> {
    set.iter().cloned().collect()
}

fn resolve_lean_source(receipt_path: &Path, source_rel: &str, repo_root: Option<&Path>) -> Option<PathBuf> {
    let rel = Path::new(source_rel);
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(root) = repo_root {
        candidates.push(root.join(rel));
    }
    if rel.is_absolute() {
        candidates.push(rel.to_path_buf());
    }
    let mut parent = receipt_path.parent();
    while let Some(p) = parent {
        candidates.push(p.join(rel));
        parent = p.parent();
    }
    candidates.into_iter().find(|c| c.is_file())
}

/// Name -> distinct axiom names; `None` when malformed.
fn dependency_map(deps: &Json) -> Option<Vec<(String, BTreeSet<String>)>> {
    let mut out = Vec::new();
    for (name, axioms) in deps.as_object()? {
        if name.is_empty() {
            return None;
        }
        let list = is_str_list(axioms)?;
        let set: BTreeSet<String> = list.iter().cloned().collect();
        if set.len() != list.len() {
            return None;
        }
        out.push((name.clone(), set));
    }
    Some(out)
}

fn as_map(v: &[(String, BTreeSet<String>)]) -> BTreeMap<String, BTreeSet<String>> {
    v.iter().cloned().collect()
}

fn module_of_source(source_rel: &str) -> Option<String> {
    let rel = Path::new(source_rel);
    if rel.is_absolute() || rel.extension().and_then(|e| e.to_str()) != Some("lean") {
        return None;
    }
    let stemmed = rel.with_extension("");
    let parts: Vec<String> = stemmed
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    if parts.len() < 2 || parts[0] != "lean4" {
        return None;
    }
    Some(parts[1..].join("."))
}

/// Python `_match_declared_name`: the key itself, or the unique declaration
/// ending in `.key`.
fn match_declared_name(key: &str, declared: &[String]) -> Option<String> {
    if declared.iter().any(|d| d == key) {
        return Some(key.to_string());
    }
    let suffix = format!(".{key}");
    let hits: Vec<&String> = declared.iter().filter(|d| d.ends_with(&suffix)).collect();
    (hits.len() == 1).then(|| hits[0].clone())
}

/// Python `Path.read_text(encoding="utf-8")`: UTF-8 with universal newlines.
fn read_text_universal(path: &Path) -> Option<String> {
    let raw = std::fs::read(path).ok()?;
    let text = String::from_utf8(raw).ok()?;
    Some(text.replace("\r\n", "\n").replace('\r', "\n"))
}

fn verify_source_bound(
    path: &Path,
    content: &Json,
    repo_root: Option<&Path>,
    lean_checker: Option<LeanChecker<'_>>,
) -> Outcome<ReceiptVerificationReport> {
    use RefusalCode::*;
    let shown = path.display().to_string();
    if content.get("verified") != Some(&Json::Bool(true)) {
        return refuse(
            CertificateMismatch,
            format!("Source-bound Lean receipt is not marked verified=true: {shown}"),
        );
    }
    let source_rel = match content.get("source").and_then(Json::as_str) {
        Some(s) if !s.trim().is_empty() => s.to_string(),
        _ => {
            return refuse(
                CertificateMismatch,
                "Source-bound Lean receipt missing non-empty 'source'",
            )
        }
    };
    let source_sha = match content.get("source_sha256").and_then(Json::as_str) {
        Some(s) if is_hex64(s) => s.to_ascii_lowercase(),
        _ => {
            return refuse(
                CertificateMismatch,
                "Source-bound Lean receipt missing 64-hex 'source_sha256'",
            )
        }
    };
    let deps = match content.get("dependencies") {
        Some(d @ Json::Object(f)) if !f.is_empty() => d,
        _ => {
            return refuse(
                CertificateMismatch,
                "Source-bound Lean receipt missing non-empty 'dependencies'",
            )
        }
    };
    let deps_len = deps.as_object().map_or(0, <[_]>::len);
    match content.get("theorems_checked") {
        Some(Json::Int(k)) if *k == deps_len.into() => {}
        _ => {
            return refuse(
                CertificateMismatch,
                "Source-bound Lean receipt 'theorems_checked' does not match dependencies",
            )
        }
    }
    let Some(allowed) = content.get("allowed_axioms").and_then(is_str_list) else {
        return refuse(
            InvalidInput,
            "Source-bound Lean receipt 'allowed_axioms' must be a list of strings",
        );
    };
    if !allowed.iter().all(|a| ALLOWED_LEAN_AXIOMS.contains(&a.as_str())) {
        return refuse(
            ScopeViolation,
            "Source-bound Lean receipt contains disallowed axioms",
        );
    }
    let Some(declared_deps) = dependency_map(deps) else {
        return refuse(
            InvalidInput,
            "Source-bound Lean receipt 'dependencies' must map names to lists of distinct strings",
        );
    };
    for (name, axioms) in &declared_deps {
        if !axioms
            .iter()
            .all(|a| ALLOWED_LEAN_AXIOMS.contains(&a.as_str()) && allowed.contains(a))
        {
            return refuse(
                ScopeViolation,
                format!("Theorem {name} uses disallowed axioms: {}", py_list(&sorted(axioms))),
            );
        }
    }
    let empty = Json::Object(Vec::new());
    let direct_imports_json = content.get("direct_imports").unwrap_or(&empty);
    let direct_imports: Vec<(String, String)> = match direct_imports_json.as_object() {
        Some(fields)
            if fields
                .iter()
                .all(|(_, v)| v.as_str().is_some_and(is_hex64)) =>
        {
            fields
                .iter()
                .map(|(k, v)| (k.clone(), v.as_str().expect("checked").to_ascii_lowercase()))
                .collect()
        }
        _ => {
            return refuse(
                InvalidInput,
                "Source-bound Lean receipt 'direct_imports' must map paths to 64-hex digests",
            )
        }
    };

    let resolved = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let Some(lean_path) = resolve_lean_source(&resolved, &source_rel, repo_root) else {
        return refuse(
            CertificateMismatch,
            format!("Bound Lean source file not found: {source_rel}"),
        );
    };
    let raw = std::fs::read(&lean_path).map_err(|e| {
        super::outcome::Refused::new(InvalidInput, format!("Cannot read {source_rel}: {e}"))
    })?;
    let actual_sha = sha256_hex(&raw);
    if actual_sha != source_sha {
        return refuse(
            CertificateMismatch,
            format!(
                "Lean source SHA-256 mismatch for {source_rel}: expected {source_sha}, got {actual_sha}"
            ),
        );
    }
    for (imp_rel, imp_sha) in &direct_imports {
        let ok = resolve_lean_source(&resolved, imp_rel, repo_root)
            .and_then(|p| std::fs::read(p).ok())
            .is_some_and(|bytes| sha256_hex(&bytes) == *imp_sha);
        if !ok {
            return refuse(
                CertificateMismatch,
                format!("Direct import digest mismatch or missing: {imp_rel}"),
            );
        }
    }

    let Ok(source_text) = String::from_utf8(raw) else {
        return refuse(InvalidInput, format!("Bound Lean source is not UTF-8: {source_rel}"));
    };
    let clean = strip_lean_comments(&source_text);
    if has_untrusted_construct(&clean) {
        return refuse(
            CertificateMismatch,
            format!(
                "Bound Lean source declares an axiom/opaque or uses a proof escape (sorry/admit/native_decide): {source_rel}"
            ),
        );
    }

    let project_imports: BTreeSet<String> = import_lines(&clean)
        .iter()
        .flat_map(|line| line.split_whitespace().map(str::to_string).collect::<Vec<_>>())
        .filter(|name| !["Init", "Std", "Lean"].contains(&name.split('.').next().unwrap_or("")))
        .collect();
    let expected: BTreeSet<String> = project_imports
        .iter()
        .map(|name| format!("lean4/{}.lean", name.replace('.', "/")))
        .collect();
    let got: BTreeSet<String> = direct_imports.iter().map(|(k, _)| k.clone()).collect();
    if got != expected {
        return refuse(
            CertificateMismatch,
            format!(
                "Direct imports mismatch for {source_rel}: expected {}, got {}",
                py_list(&sorted(&expected)),
                py_list(&sorted(&got))
            ),
        );
    }
    for (imp_rel, _) in &direct_imports {
        let text = resolve_lean_source(&resolved, imp_rel, repo_root)
            .and_then(|p| read_text_universal(&p));
        let Some(text) = text else {
            return refuse(InvalidInput, format!("Direct import is not readable UTF-8: {imp_rel}"));
        };
        if has_untrusted_construct(&strip_lean_comments(&text)) {
            return refuse(
                ScopeViolation,
                format!("Direct import declares an axiom/opaque or uses a proof escape: {imp_rel}"),
            );
        }
    }

    let declared = declared_theorem_full_names(&clean, false);
    let mut matched: Vec<String> = Vec::new();
    let mut matched_full: BTreeSet<String> = BTreeSet::new();
    for (key, _) in &declared_deps {
        let full = match match_declared_name(key, &declared) {
            Some(f) if !matched_full.contains(&f) => f,
            _ => {
                return refuse(
                    CertificateMismatch,
                    format!(
                        "Declared theorem '{key}' does not name a distinct theorem declared in bound Lean source {source_rel}"
                    ),
                )
            }
        };
        matched_full.insert(full.clone());
        matched.push(key.clone());
        if full != *key {
            matched.push(full);
        }
    }
    let missing: BTreeSet<String> = declared_theorem_full_names(&clean, true)
        .into_iter()
        .filter(|n| !matched_full.contains(n))
        .collect();
    if !missing.is_empty() {
        return refuse(
            CertificateMismatch,
            format!(
                "Bound Lean source declares theorems missing from the receipt: {} in {source_rel}",
                py_list(&sorted(&missing))
            ),
        );
    }

    let Some(checker) = lean_checker else {
        return Ok(ReceiptVerificationReport {
            receipt_path: shown,
            valid: true,
            theorems_verified: Vec::new(),
            digest_verified: true,
            authority_effect_none: true,
            declared_theorems: matched,
            evidence: Evidence::SourceIntegrity,
        });
    };

    let Some(module) = module_of_source(&source_rel) else {
        return refuse(
            InvalidInput,
            format!("Cannot derive a Lean module name from source {source_rel}"),
        );
    };
    let actual = match checker(&module) {
        Ok(v) => v,
        Err(e) => return refuse(CertificateMismatch, format!("Lean check failed for {module}: {e}")),
    };
    if actual.as_object().is_none() || actual.get("verified") != Some(&Json::Bool(true)) {
        return refuse(
            CertificateMismatch,
            format!("Lean checker did not return a verified receipt for {module}"),
        );
    }
    if actual.get("source_sha256") != Some(&Json::str(actual_sha.clone())) {
        return refuse(
            CertificateMismatch,
            format!("Lean checker compiled different bytes for {module}"),
        );
    }
    if content.contains_key("toolchain") && actual.get("toolchain") != content.get("toolchain") {
        return refuse(CertificateMismatch, format!("Lean toolchain mismatch for {module}"));
    }
    let actual_deps = match actual.get("dependencies") {
        Some(d) if d.is_truthy() => dependency_map(d),
        _ => Some(Vec::new()),
    };
    if actual_deps.map(|d| as_map(&d)) != Some(as_map(&declared_deps)) {
        return refuse(
            CertificateMismatch,
            format!(
                "Lean axiom census for {module} does not match the receipt's theorem names and dependencies"
            ),
        );
    }
    Ok(ReceiptVerificationReport {
        receipt_path: shown,
        valid: true,
        theorems_verified: matched.clone(),
        digest_verified: true,
        authority_effect_none: true,
        declared_theorems: matched,
        evidence: Evidence::LeanChecked,
    })
}

/// Verify a receipt JSON file. Two schemas, both fail-closed:
///
/// 1. Source-bound Lean receipt (has `source_sha256`, or both `source` and
///    `dependencies`): `SourceIntegrity` without a checker, `LeanChecked` with one.
/// 2. Payload receipt: `authority_effect == "None"`, a non-empty `payload`
///    object, and a 64-hex `sha256` of its canonical JSON. `lean_theorems`, if
///    present, must be a list of strings and is only recorded as declared.
///
/// A present `authority_effect` other than the string `"None"` is refused
/// before either schema is tried.
pub fn verify_lean_receipt_json(
    receipt_path: &Path,
    repo_root: Option<&Path>,
    lean_checker: Option<LeanChecker<'_>>,
) -> Outcome<ReceiptVerificationReport> {
    use RefusalCode::*;
    let shown = receipt_path.display().to_string();
    if !receipt_path.is_file() {
        return refuse(InvalidInput, format!("Receipt file not found: {shown}"));
    }
    let text = match std::fs::read(receipt_path).map(String::from_utf8) {
        Ok(Ok(t)) => t,
        _ => return refuse(InvalidInput, format!("Malformed JSON in receipt {shown}: not UTF-8")),
    };
    let content = match parse(&text) {
        Ok(v) => v,
        Err(e) => return refuse(InvalidInput, format!("Malformed JSON in receipt {shown}: {e}")),
    };
    match content.as_object() {
        Some(f) if !f.is_empty() => {}
        _ => {
            return refuse(
                InvalidInput,
                format!("Receipt JSON must be a non-empty object: {shown}"),
            )
        }
    }
    if let Some(auth) = content.get("authority_effect") {
        if auth != &Json::str("None") {
            let shown_auth = match auth {
                Json::Str(s) => s.clone(),
                other => format!("{other:?}"),
            };
            return refuse(ScopeViolation, format!("AuthorityEffect must be None, got '{shown_auth}'"));
        }
    }
    if content.contains_key("source_sha256")
        || (content.contains_key("source") && content.contains_key("dependencies"))
    {
        return verify_source_bound(receipt_path, &content, repo_root, lean_checker);
    }
    if !content.contains_key("authority_effect") {
        return refuse(
            CertificateMismatch,
            format!("Receipt missing required 'authority_effect' field: {shown}"),
        );
    }
    let payload = match content.get("payload") {
        Some(p @ Json::Object(f)) if !f.is_empty() => p,
        _ => {
            return refuse(
                CertificateMismatch,
                format!("Receipt missing required non-empty 'payload' object: {shown}"),
            )
        }
    };
    let digest = match content.get("sha256").and_then(Json::as_str) {
        Some(d) if is_hex64(d) => d,
        _ => {
            return refuse(
                CertificateMismatch,
                format!("Receipt missing required 64-character hex 'sha256' digest: {shown}"),
            )
        }
    };
    if !verify_payload_digest(payload, digest) {
        return refuse(
            CertificateMismatch,
            format!("Receipt payload SHA-256 digest mismatch: {shown}"),
        );
    }
    let declared = match content.get("lean_theorems") {
        None => Vec::new(),
        Some(v) => match is_str_list(v) {
            Some(list) => list,
            None => return refuse(InvalidInput, "Field 'lean_theorems' must be a list of strings"),
        },
    };
    Ok(ReceiptVerificationReport {
        receipt_path: shown,
        valid: true,
        theorems_verified: Vec::new(),
        digest_verified: true,
        authority_effect_none: true,
        declared_theorems: declared,
        evidence: Evidence::PayloadDigest,
    })
}
