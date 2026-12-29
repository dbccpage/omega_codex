//! Validate `dag/derivation_dag.json` against repository artifacts, receipts, and Claim
//! Hygiene rules.
//!
//! Scope: structural graph integrity, source-to-receipt SHA-256 and module-identity binding,
//! surjective theorem and reference coverage, and consistency between the declared
//! `holds_on` identifiers and `supplies_terms` edges. It does not
//! review whether a Lean theorem statement captures an informal claim or whether declared
//! premises are complete.

use crate::evidence_class::evidence_class_problems;
use crate::pyjson::{py_repr, py_repr_list, J};
use crate::source::Source;
use crate::textscan::{forbidden_term, node_id_refs, research_ref_tokens};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::process::Command;

pub const ALLOWED_BUCKETS: [&str; 3] = ["DERIVED", "OWED", "IMAGINED"];
pub const ALLOWED_EDGE_KINDS: [&str; 4] = ["derives", "supplies_terms", "motivates_bridge", "extends_to"];
pub const FORBIDDEN_AXIOMS: [&str; 2] = ["Classical.choice", "sorryAx"];

/// What a successful validation reports. `to_json` gives the keys the Python summary had,
/// in its order.
#[derive(Clone, Debug, PartialEq)]
pub struct Summary {
    pub valid: bool,
    pub schema_version: J,
    pub total_nodes: usize,
    /// DERIVED, OWED, IMAGINED.
    pub bucket_counts: BTreeMap<String, usize>,
    pub total_edges: usize,
    pub supplies_terms_edges: usize,
    pub lean_modules_verified: usize,
    pub total_lean_theorems: i64,
    pub checks_executed: usize,
    pub checks_with_skipped_tests: BTreeMap<String, usize>,
    pub checks_executed_without_skips: usize,
}

impl Summary {
    pub fn to_json(&self) -> J {
        let n = |x: usize| J::int(x as i64);
        J::obj(vec![
            ("valid", J::Bool(self.valid)),
            ("schema_version", self.schema_version.clone()),
            ("total_nodes", n(self.total_nodes)),
            (
                "bucket_counts",
                J::Obj(ALLOWED_BUCKETS.iter().map(|b| (b.to_string(), n(self.bucket_counts[*b]))).collect()),
            ),
            ("total_edges", n(self.total_edges)),
            ("supplies_terms_edges", n(self.supplies_terms_edges)),
            ("lean_modules_verified", n(self.lean_modules_verified)),
            ("total_lean_theorems", J::int(self.total_lean_theorems)),
            ("rust_checks_executed", n(self.checks_executed)),
            (
                "rust_checks_with_skipped_tests",
                J::Obj(self.checks_with_skipped_tests.iter().map(|(k, v)| (k.clone(), n(*v))).collect()),
            ),
            ("rust_checks_executed_without_skips", n(self.checks_executed_without_skips)),
        ])
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// Execute every check a node lists and require exit code 0.
    pub run_checks: bool,
    /// With `run_checks`: fail when a check exits 0 but reports skipped or ignored tests.
    pub fail_on_skips: bool,
}

pub fn check_claim_hygiene_text(text: &str, context: &str) -> Result<(), String> {
    match forbidden_term(text) {
        Some(term) => Err(format!(
            "Claim Hygiene forbidden term {} in {context}: {}",
            py_repr(&term),
            py_repr(text)
        )),
        None => Ok(()),
    }
}

pub fn check_node_id_references(text: &str, valid_ids: &HashSet<String>, context: &str) -> Result<(), String> {
    for ref_id in node_id_refs(text, &["OWE", "DER", "IMG"], 2, true) {
        if !valid_ids.contains(&ref_id) {
            return Err(format!(
                "Dangling node reference {} in {context} (not found in DAG nodes): {}",
                py_repr(&ref_id),
                py_repr(text)
            ));
        }
    }
    Ok(())
}

fn module_rel(module: &str) -> String {
    codex_check_common::lean_module_source(module)
}

/// Repository Lean sources in the transitive import closure of `module` (module excluded),
/// sorted. Import commands are read with their `public`, `meta` and `all` modifiers.
pub fn lean_import_closure(src: &Source, module: &str) -> Vec<String> {
    sorted(closure_with(module, module_rel, |rel| src.is_file(rel), |rel| src.lean_imports(rel)).into_values())
}

fn closure_with(
    module: &str,
    module_rel: impl Fn(&str) -> String,
    is_file: impl Fn(&str) -> bool,
    imports: impl Fn(&str) -> Vec<String>,
) -> BTreeMap<String, String> {
    let mut seen: HashSet<String> = HashSet::from([module.to_string()]);
    let mut stack = vec![module.to_string()];
    let mut out = BTreeMap::new();
    while let Some(m) = stack.pop() {
        let rel = module_rel(&m);
        if !is_file(&rel) {
            continue;
        }
        if m != module {
            out.insert(m, rel.clone());
        }
        for name in imports(&rel) {
            if seen.insert(name.clone()) {
                stack.push(name);
            }
        }
    }
    out
}

/// [`lean_import_closure`] for a plain root directory.
pub fn lean_import_closure_files(root: &Path, module: &str) -> Vec<String> {
    lean_import_closure(&Source::dir(root), module)
}

fn str_list(v: &J) -> Option<Vec<String>> {
    v.as_arr().map(|a| a.iter().map(|x| x.as_str().map(str::to_string).unwrap_or_else(|| x.repr())).collect())
}

fn unique_nonblank_strings(v: &J) -> bool {
    let Some(items) = v.as_arr() else { return false };
    let mut seen = HashSet::new();
    items.iter().all(|a| matches!(a.as_str(), Some(s) if !s.trim().is_empty() && seen.insert(s)))
}

fn sorted(set: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut v: Vec<String> = set.into_iter().collect();
    v.sort();
    v
}

fn require_str<'a>(v: &'a J, what: &str) -> Result<&'a str, String> {
    v.as_str().ok_or_else(|| format!("{what} must be a string, got {}", v.repr()))
}

/// Parse the DAG text and validate it against the files under `root`.
pub fn validate_dag_text(text: &str, root: &Path) -> Result<Summary, String> {
    validate_dag_data(&J::parse(text)?, &Source::dir(root), Options::default())
}

/// File facts of one validation run (existence, hash, Lean imports), each read once.
struct Memo<'a> {
    src: &'a Source,
    sha: std::cell::RefCell<HashMap<String, Result<String, String>>>,
    exists: std::cell::RefCell<HashMap<String, bool>>,
    imports: std::cell::RefCell<HashMap<String, Vec<String>>>,
}

impl Memo<'_> {
    fn sha256(&self, rel: &str) -> Result<String, String> {
        if let Some(known) = self.sha.borrow().get(rel) {
            return known.clone();
        }
        let fresh = self.src.sha256(rel);
        self.sha.borrow_mut().insert(rel.to_string(), fresh.clone());
        fresh
    }
    fn is_file(&self, rel: &str) -> bool {
        if let Some(known) = self.exists.borrow().get(rel) {
            return *known;
        }
        let fresh = self.src.is_file(rel);
        self.exists.borrow_mut().insert(rel.to_string(), fresh);
        fresh
    }
    fn lean_imports(&self, rel: &str) -> Vec<String> {
        if let Some(known) = self.imports.borrow().get(rel) {
            return known.clone();
        }
        let fresh = self.src.lean_imports(rel);
        self.imports.borrow_mut().insert(rel.to_string(), fresh.clone());
        fresh
    }
}

/// Validate decoded DAG data against the files `src` presents.
pub fn validate_dag_data(data: &J, src: &Source, opts: Options) -> Result<Summary, String> {
    let memo = Memo { src, sha: Default::default(), exists: Default::default(), imports: Default::default() };
    let required_top = [
        "schema_version",
        "title",
        "description",
        "claim_hygiene_scope",
        "buckets",
        "terms_catalog",
        "lean_inventory",
        "nodes",
        "edges",
    ];
    let missing_top = sorted(required_top.iter().filter(|k| !data.has(k)).map(|k| k.to_string()));
    if !missing_top.is_empty() {
        return Err(format!("Missing top-level keys in derivation_dag.json: {}", py_repr_list(&missing_top)));
    }
    let as_text = |v: &J| v.as_str().map(str::to_string).unwrap_or_else(|| v.repr());
    check_claim_hygiene_text(&as_text(data.g("title")), "title")?;
    check_claim_hygiene_text(&as_text(data.g("description")), "description")?;

    let scope = data.g("claim_hygiene_scope");
    for key in ["supports", "does_not_support", "narrowest_defensible_claim", "next_test_needed"] {
        match scope.g(key).as_str() {
            Some(s) if !s.trim().is_empty() => check_claim_hygiene_text(s, &format!("claim_hygiene_scope.{key}"))?,
            _ => return Err(format!("claim_hygiene_scope missing non-empty {}", py_repr(key))),
        }
    }

    let terms_catalog = match data.g("terms_catalog") {
        J::Obj(m) if !m.is_empty() => m,
        _ => {
            return Err(
                "terms_catalog must be a non-empty object mapping admission IDs to provider node IDs".into()
            )
        }
    };
    let catalog: HashMap<&str, &J> = terms_catalog.iter().map(|(k, v)| (k.as_str(), v)).collect();

    // Lean inventory: receipts bound to sources, imports and the import closure
    let mut receipt_theorems: HashMap<String, HashSet<String>> = HashMap::new();
    let mut referenced_theorems: HashMap<String, HashSet<String>> = HashMap::new();
    let mut inventory_by_source: HashMap<String, &J> = HashMap::new();
    let mut inventory_by_receipt: HashMap<String, &J> = HashMap::new();
    let mut total_lean_theorems: i64 = 0;
    let mut seen_modules: HashSet<String> = HashSet::new();
    let inventory = data.g("lean_inventory").items();
    for entry in inventory {
        let module = match entry.g("module").as_str() {
            Some(m) if !m.is_empty() && !seen_modules.contains(m) => m,
            _ => {
                return Err(format!(
                    "Duplicate or empty Lean module in lean_inventory: {}",
                    entry.g("module").repr()
                ))
            }
        };
        let expected_src_rel = module_rel(module);
        if !entry.g("source").as_str().is_some_and(|p| src.path(p) == src.path(&expected_src_rel)) {
            return Err(format!(
                "Lean inventory source path mismatch for module {}: got {}, expected {}",
                py_repr(module),
                entry.g("source").repr(),
                py_repr(&expected_src_rel)
            ));
        }
        let src_rel = entry.g("source").as_str().unwrap();
        let rec_rel = match entry.g("receipt").as_str() {
            Some(r) if !r.is_empty() && !inventory_by_receipt.contains_key(r) => r,
            _ => {
                return Err(format!(
                    "Duplicate or invalid receipt path in lean_inventory: {}",
                    entry.g("receipt").repr()
                ))
            }
        };
        seen_modules.insert(module.to_string());
        if !memo.is_file(src_rel) {
            return Err(format!("Missing Lean source file for {module}: {src_rel}"));
        }
        if !memo.is_file(rec_rel) {
            return Err(format!("Missing Lean receipt file for {module}: {rec_rel}"));
        }
        let receipt = J::parse(&src.read_text(rec_rel)?).map_err(|e| format!("{rec_rel}: {e}"))?;
        if !receipt.g("verified").truthy() {
            return Err(format!("Receipt not marked verified for {module}: {rec_rel}"));
        }
        if !receipt.g("source").as_str().is_some_and(|p| src.path(p) == src.path(src_rel)) {
            let got = receipt.g("source");
            let shown = got.as_str().map(str::to_string).unwrap_or_else(|| got.repr());
            return Err(format!("Receipt source mismatch for {module}: {shown} != {src_rel}"));
        }
        if receipt.g("source_sha256").as_str() != Some(memo.sha256(src_rel)?.as_str()) {
            return Err(format!("Receipt SHA-256 mismatch for {src_rel}"));
        }
        match (entry.get("scoped_project"), receipt.get("scoped_lakefile_sha256")) {
            (None | Some(J::Bool(false)), None) => {}
            (Some(J::Bool(true)), Some(digest)) => {
                let lakefile = Path::new(rec_rel).with_file_name("lakefile.toml").to_string_lossy().replace('\\', "/");
                if digest.as_str() != Some(memo.sha256(&lakefile)?.as_str()) {
                    return Err(format!("Receipt scoped Lake configuration mismatch for {module}"));
                }
            }
            _ => return Err(format!("Receipt scoped Lake configuration mismatch for {module}")),
        }
        static EMPTY: J = J::Obj(Vec::new());
        let direct_imports = match receipt.get("direct_imports") {
            None => &EMPTY,
            Some(d @ J::Obj(_)) => d,
            Some(_) => return Err(format!("Receipt direct_imports must be an object for {module}")),
        };
        for (imp_rel, imp_sha) in direct_imports.members() {
            if !memo.is_file(imp_rel) {
                return Err(format!("Receipt {rec_rel} references missing direct_import: {imp_rel}"));
            }
            if imp_sha.as_str() != Some(memo.sha256(imp_rel)?.as_str()) {
                return Err(format!("Receipt {rec_rel} direct_import SHA-256 mismatch for {imp_rel}"));
            }
        }
        // The receipt binds every repository source in the transitive import closure, not only
        // the direct imports: a definition changed two imports down must invalidate it.
        let closure = match receipt.get("import_closure") {
            Some(c @ J::Obj(_)) => c,
            _ => return Err(format!("Receipt {rec_rel} must record import_closure for {module}")),
        };
        for (imp_rel, _) in direct_imports.members() {
            if !closure.has(imp_rel) {
                return Err(format!("Receipt {rec_rel} import_closure omits direct import {imp_rel}"));
            }
        }
        // The recorded closure must be the closure of the current sources, file for file.
        let overrides = match entry.get("scoped_import_sources") {
            None => &EMPTY,
            Some(paths @ J::Obj(_)) if entry.get("scoped_project") == Some(&J::Bool(true)) => paths,
            _ => return Err(format!("Invalid scoped import sources for {module}")),
        };
        for (name, path) in overrides.members() {
            let source = path.as_str().ok_or("Scoped import source path must be a string")?;
            codex_check_common::validate_scoped_import(name, source)?;
        }
        let resolve = |name: &str| overrides.get(name).and_then(J::as_str)
            .map(str::to_owned).unwrap_or_else(|| module_rel(name));
        let expected_closure = closure_with(module, resolve, |rel| memo.is_file(rel), |rel| memo.lean_imports(rel));
        for (name, path) in overrides.members() {
            if expected_closure.get(name).map(String::as_str) != path.as_str() {
                return Err(format!("Scoped import source {name} is outside the closure of {module}"));
            }
        }
        let expected_set: BTreeSet<&str> = expected_closure.values().map(String::as_str).collect();
        if let Some(omitted) = expected_set.iter().find(|rel| !closure.has(rel)) {
            return Err(format!("Receipt {rec_rel} import_closure omits transitive import {omitted}"));
        }
        let extra = sorted(
            closure.members().iter().filter(|(k, _)| !expected_set.contains(k.as_str())).map(|(k, _)| k.clone()),
        );
        if let Some(first) = extra.first() {
            return Err(format!("Receipt {rec_rel} import_closure lists {first}, which is not imported"));
        }
        for (imp_rel, imp_sha) in closure.members() {
            if !memo.is_file(imp_rel) {
                return Err(format!("Receipt {rec_rel} references missing import_closure source: {imp_rel}"));
            }
            if imp_sha.as_str() != Some(memo.sha256(imp_rel)?.as_str()) {
                return Err(format!("Receipt {rec_rel} import_closure SHA-256 mismatch for {imp_rel}"));
            }
        }
        let allowed_axioms: BTreeSet<String> = str_list(receipt.g("allowed_axioms")).unwrap_or_default().into_iter().collect();
        let bad_allowed: Vec<String> =
            allowed_axioms.iter().filter(|a| FORBIDDEN_AXIOMS.contains(&a.as_str())).cloned().collect();
        if !bad_allowed.is_empty() {
            return Err(format!("Receipt {rec_rel} allows forbidden axioms: {}", py_repr_list(&bad_allowed)));
        }
        let deps = receipt.g("dependencies").members();
        let expected_count = entry.g("theorems_checked");
        if expected_count.as_i64() != Some(deps.len() as i64) || receipt.g("theorems_checked") != expected_count {
            return Err(format!(
                "Theorem count mismatch for {module}: inventory={}, receipt={}",
                expected_count.repr(),
                deps.len()
            ));
        }
        for (thm_name, thm_axioms) in deps {
            let ax_set: BTreeSet<String> = str_list(thm_axioms).unwrap_or_default().into_iter().collect();
            let forbidden: Vec<String> =
                ax_set.iter().filter(|a| FORBIDDEN_AXIOMS.contains(&a.as_str())).cloned().collect();
            if !forbidden.is_empty() {
                return Err(format!(
                    "Theorem {module}.{thm_name} uses forbidden axiom: {}",
                    py_repr_list(&forbidden)
                ));
            }
            let outside: Vec<String> = ax_set.difference(&allowed_axioms).cloned().collect();
            if !outside.is_empty() {
                return Err(format!(
                    "Theorem {module}.{thm_name} uses axioms {} outside allowed_axioms",
                    py_repr_list(&outside)
                ));
            }
        }
        receipt_theorems.insert(rec_rel.to_string(), deps.iter().map(|(k, _)| k.clone()).collect());
        referenced_theorems.insert(rec_rel.to_string(), HashSet::new());
        inventory_by_source.insert(src_rel.to_string(), entry);
        inventory_by_receipt.insert(rec_rel.to_string(), entry);
        total_lean_theorems += deps.len() as i64;
    }

    // Buckets declaration
    let buckets_decl = data.g("buckets");
    let declared_keys = sorted(buckets_decl.members().iter().map(|(k, _)| k.clone()));
    let allowed_sorted = sorted(ALLOWED_BUCKETS.iter().map(|b| b.to_string()));
    if declared_keys != allowed_sorted {
        return Err(format!(
            "buckets keys must be {}, got {}",
            py_repr_list(&allowed_sorted),
            py_repr_list(&declared_keys)
        ));
    }

    // Nodes
    let nodes = match data.g("nodes") {
        J::Arr(a) if !a.is_empty() => a,
        _ => return Err("nodes must be a non-empty list".into()),
    };
    let mut node_by_id: HashMap<String, &J> = HashMap::new();
    let mut node_order: Vec<String> = Vec::new();
    let mut seen_codes: HashSet<String> = HashSet::new();
    let mut bucket_counts: BTreeMap<String, usize> = ALLOWED_BUCKETS.iter().map(|b| (b.to_string(), 0)).collect();
    let mut all_checks: Vec<String> = Vec::new();
    let mut seen_checks: HashSet<String> = HashSet::new();
    let mut all_ref_tokens: HashSet<String> = HashSet::new();
    let mut defined_admissions: Vec<(String, Vec<String>)> = Vec::new();

    for node in nodes {
        let nid = match node.g("id").as_str() {
            Some(s) if !s.is_empty() => s,
            _ => return Err(format!("Node has invalid id: {}", node.repr())),
        };
        if node_by_id.contains_key(nid) {
            return Err(format!("Duplicate node id: {nid}"));
        }
        let code = node.g("code");
        let code_key = code.as_str().map(str::to_string).unwrap_or_else(|| code.repr());
        if !code.truthy() || seen_codes.contains(&code_key) {
            return Err(format!("Duplicate or empty node code: {}", code.repr()));
        }
        let bucket = match node.g("bucket").as_str() {
            Some(b) if ALLOWED_BUCKETS.contains(&b) => b,
            _ => return Err(format!("Node {nid} has invalid bucket {}", node.g("bucket").repr())),
        };
        let title = node.get("title").map(|t| require_str(t, "title")).transpose()?.unwrap_or("");
        let statement = node.get("statement").map(|t| require_str(t, "statement")).transpose()?.unwrap_or("");
        if title.trim().is_empty() || statement.trim().is_empty() {
            return Err(format!("Node {nid} has empty title or statement"));
        }
        check_claim_hygiene_text(title, &format!("node[{nid}].title"))?;
        check_claim_hygiene_text(statement, &format!("node[{nid}].statement"))?;

        match node.g("research_map_refs") {
            J::Arr(refs) if !refs.is_empty() => {
                for r in refs {
                    let text = as_text(r);
                    all_ref_tokens.extend(research_ref_tokens(&text));
                    all_ref_tokens.insert(text);
                }
            }
            _ => return Err(format!("Node {nid} must declare non-empty research_map_refs")),
        }

        let adm_list = node.g("holds_on");
        if !adm_list.truthy() || !unique_nonblank_strings(adm_list) {
            return Err(format!(
                "Node {nid} must declare a non-empty list of unique admission IDs in holds_on"
            ));
        }
        let adm_ids = str_list(adm_list).unwrap_or_default();

        match node.get("defines_terms") {
            Some(J::Null) => {}
            defines => {
                let empty = J::Arr(Vec::new());
                let defines = defines.unwrap_or(&empty);
                if !unique_nonblank_strings(defines) {
                    return Err(format!("Node {nid} has malformed defines_terms"));
                }
                if defines.truthy() && bucket == "DERIVED" {
                    return Err(format!(
                        "Only OWED or IMAGINED nodes may declare defines_terms (found on {nid})"
                    ));
                }
                defined_admissions.push((nid.to_string(), str_list(defines).unwrap_or_default()));
            }
        }

        static NO_ARTIFACTS: J = J::Obj(Vec::new());
        let artifacts = match node.get("artifacts") {
            None => &NO_ARTIFACTS,
            Some(a @ J::Obj(_)) => a,
            Some(_) => return Err(format!("Node {nid} artifacts must be an object")),
        };
        let supporting_proofs = match artifacts.get("supporting_lean_proofs") {
            None => &[][..],
            Some(J::Arr(rows)) => rows.as_slice(),
            Some(_) => return Err(format!("Node {nid} supporting_lean_proofs must be an array")),
        };
        if !supporting_proofs.is_empty() && !artifacts.g("lean_file").truthy() {
            return Err(format!("Node {nid} needs a primary Lean proof alongside supporting proofs"));
        }
        for proof in std::iter::once(artifacts).chain(supporting_proofs) {
            let lean_file = proof.g("lean_file");
            let lean_module = proof.g("lean_module");
            let lean_theorems = proof.g("lean_theorems");
            let receipt_json = proof.g("receipt_json");

            let has_any_lean =
                lean_file.truthy() || receipt_json.truthy() || lean_theorems.truthy() || lean_module.truthy();
            if !has_any_lean && !std::ptr::eq(proof, artifacts) {
                return Err(format!("Node {nid} has an empty supporting Lean proof"));
            }
            if has_any_lean {
                let lean_file = match lean_file.as_str() {
                    Some(f) if !f.is_empty() => f,
                    _ => return Err(format!("Node {nid} specifies Lean receipt/theorems without a valid lean_file")),
                };
                if !memo.is_file(lean_file) {
                    return Err(format!("Node {nid} references missing lean_file: {lean_file}"));
                }
                let receipt_rel = match receipt_json.as_str() {
                    Some(r) if !r.is_empty() => r,
                    _ => return Err(format!("Node {nid} specifies lean_file without receipt_json")),
                };
                if !memo.is_file(receipt_rel) {
                    return Err(format!("Node {nid} references missing receipt_json: {receipt_rel}"));
                }
                let Some(inv_src) = inventory_by_source.get(lean_file) else {
                    return Err(format!(
                        "Node {nid} references lean_file {} not registered in lean_inventory",
                        py_repr(lean_file)
                    ));
                };
                let Some(inv_rec) = inventory_by_receipt.get(receipt_rel) else {
                    return Err(format!(
                        "Node {nid} references receipt_json {} not registered in lean_inventory",
                        py_repr(receipt_rel)
                    ));
                };
                if inv_src.g("receipt").as_str() != Some(receipt_rel) || inv_rec.g("source").as_str() != Some(lean_file) {
                    return Err(format!(
                        "Node {nid} Lean source/receipt binding mismatch: lean_file={} (expects receipt {}) vs receipt_json={} (bound to source {})",
                        py_repr(lean_file),
                        inv_src.g("receipt").repr(),
                        py_repr(receipt_rel),
                        inv_rec.g("source").repr()
                    ));
                }
                if !lean_module.truthy() || lean_module.as_str() != inv_src.g("module").as_str() {
                    return Err(format!(
                        "Node {nid} lean_module {} does not match {}",
                        lean_module.repr(),
                        inv_src.g("module").repr()
                    ));
                }
                let known = &receipt_theorems[receipt_rel];
                let theorems = match lean_theorems {
                    J::Arr(t) if !t.is_empty() => str_list(lean_theorems).unwrap_or_default(),
                    _ => return Err(format!("Node {nid} specifies lean_file without non-empty lean_theorems")),
                };
                if theorems.iter().collect::<HashSet<_>>().len() != theorems.len() {
                    return Err(format!("Node {nid} has duplicate theorem names in lean_theorems"));
                }
                for thm in &theorems {
                    if !known.contains(thm) {
                        return Err(format!(
                            "Node {nid} references theorem {} not found in {receipt_rel} ({lean_file})",
                            py_repr(thm)
                        ));
                    }
                    referenced_theorems.get_mut(receipt_rel).unwrap().insert(thm.clone());
                }
            }
        }

        let checks = str_list(artifacts.g("rust_checks")).unwrap_or_default();
        for check_rel in &checks {
            if !(check_rel.starts_with("code/rust") && check_rel.ends_with(".rs")) {
                return Err(format!(
                    "Node {nid} lists a rust_check that is not a Rust source under code/rust: {check_rel}"
                ));
            }
            if check_rel.starts_with("code/rust/cognitive_warfare") && !is_cw_crate_test(check_rel) {
                return Err(format!("Node {nid} must name a top-level inquiry-boundary integration test: {check_rel}"));
            }
            if !memo.is_file(check_rel) {
                return Err(format!("Node {nid} references missing rust_check: {check_rel}"));
            }
            if seen_checks.insert(check_rel.clone()) {
                all_checks.push(check_rel.clone());
            }
        }
        // legacy_audit_scripts: historical Python records under audit/ or the DER-19 package, kept unchanged and
        // never run. Optional; when present each entry must be an existing file at an allowed archive path.
        for rel in str_list(artifacts.g("legacy_audit_scripts")).unwrap_or_default() {
            let archived = rel
                .strip_prefix("dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/")
                .is_some_and(|name| name.ends_with(".py") && !name.contains(['/', '\\']));
            if !(rel.starts_with("audit/") || archived) || !memo.is_file(&rel) {
                return Err(format!("Node {nid} references a legacy_audit_script outside the permitted archive or missing: {rel}"));
            }
        }
        for doc_rel in str_list(artifacts.g("doc_refs")).unwrap_or_default() {
            // The preserved v1 OWE-350 cites the Agda directory before its move.
            // The Agda check was retired on 2026-12-25 and its content reconstructed
            // in Lean; the v1 citations now resolve to the reconstruction ledger and
            // to the Lean module carrying the univalence result. Existence check.
            let current = match (nid, doc_rel.as_str()) {
                ("OWE-350", "agda/README.md") => "dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md",
                ("OWE-350", "agda/ObserverIdentity.agda") => "fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean",
                (_, path) => path,
            };
            if !memo.is_file(current) {
                return Err(format!("Node {nid} references missing doc_ref: {current}"));
            }
        }
        // rust_modules: the Rust sources that carry the node's computation. Optional; when
        // present it is a list of repository paths, each of which must exist.
        match artifacts.get("rust_modules") {
            None => {}
            Some(J::Arr(mods)) => {
                for m in mods {
                    match m.as_str() {
                        Some(rel) if !rel.trim().is_empty() => {
                            if !memo.is_file(rel) {
                                return Err(format!("Node {nid} references missing rust_module: {rel}"));
                            }
                        }
                        _ => return Err(format!("Node {nid} has a rust_modules entry that is not a path: {}", m.repr())),
                    }
                }
            }
            Some(other) => return Err(format!("Node {nid} rust_modules must be a list, got {}", other.repr())),
        }

        if bucket == "DERIVED" {
            let has_lean = artifacts.g("lean_file").truthy() && artifacts.g("lean_theorems").truthy() && artifacts.g("receipt_json").truthy();
            if !(has_lean || !checks.is_empty()) {
                return Err(format!(
                    "DERIVED node {nid} must bind to verified Lean theorems or Rust checks"
                ));
            }
            if !adm_ids.iter().any(|a| a == "S0_lean_core_host") {
                return Err(format!(
                    "DERIVED node {nid} must declare 'S0_lean_core_host' in holds_on"
                ));
            }
        }

        // evidence_class is optional; when present it must be witnessed by the node's artifacts
        let ec_problems = evidence_class_problems(node, src);
        if !ec_problems.is_empty() {
            return Err(ec_problems.join("; "));
        }
        // claim_alignment is optional; when present it must be well formed
        let ca_problems = crate::claim_alignment::problems(node);
        if !ca_problems.is_empty() {
            return Err(ca_problems.join("; "));
        }
        if let Some(note) = node.get("claim_alignment").and_then(|a| a.get("note")).and_then(J::as_str) {
            check_claim_hygiene_text(note, &format!("node[{nid}].claim_alignment.note"))?;
        }

        node_by_id.insert(nid.to_string(), node);
        node_order.push(nid.to_string());
        seen_codes.insert(code_key);
        *bucket_counts.get_mut(bucket).unwrap() += 1;
    }
    let bucket_of = |id: &str| node_by_id[id].g("bucket").as_str().unwrap_or("");
    let defines_of: HashMap<&str, &Vec<String>> = defined_admissions.iter().map(|(k, v)| (k.as_str(), v)).collect();

    // terms_catalog against node definitions
    for (adm_id, provider) in terms_catalog {
        if adm_id.trim().is_empty() {
            return Err(format!("Invalid admission identifier in terms_catalog: {}", py_repr(adm_id)));
        }
        let provider_id = match provider.as_str() {
            Some(p) if node_by_id.contains_key(p) => p,
            _ => {
                return Err(format!(
                    "Admission {} in terms_catalog points to unknown provider node {}",
                    py_repr(adm_id),
                    provider.repr()
                ))
            }
        };
        let provider_bucket = bucket_of(provider_id);
        if provider_bucket == "DERIVED" {
            return Err(format!(
                "Admission {} provider node {} must be in bucket OWED or IMAGINED, got {}",
                py_repr(adm_id),
                py_repr(provider_id),
                py_repr(provider_bucket)
            ));
        }
        if !defines_of.get(provider_id).map(|d| d.contains(adm_id)).unwrap_or(false) {
            return Err(format!(
                "Admission {} mapped to {} in terms_catalog is not listed in {provider_id}.defines_terms",
                py_repr(adm_id),
                py_repr(provider_id)
            ));
        }
    }
    for (nid, defs) in &defined_admissions {
        for adm_id in sorted(defs.iter().cloned()) {
            if catalog.get(adm_id.as_str()).and_then(|p| p.as_str()) != Some(nid.as_str()) {
                return Err(format!(
                    "Node {nid} declares defines_terms entry {} not mapped to {nid} in terms_catalog",
                    py_repr(&adm_id)
                ));
            }
        }
    }

    // A priced obligation continues to supply terms. Its record must point to
    // specific theorems already verified on a DERIVED node. A catalog label
    // alone cannot turn an unresolved price into a conditional bridge.
    for nid in &node_order {
        let node = node_by_id[nid];
        if node.g("status_detail").as_str() != Some("PRICED_PROOF_OBLIGATION") {
            continue;
        }
        let price = node.g("price_evidence");
        let source = price.g("derivation").as_str().and_then(|id| node_by_id.get(id));
        let names = price.g("lean_theorems");
        let bound = source
            .filter(|s| s.g("bucket").as_str() == Some("DERIVED"))
            .map(|s| s.g("artifacts"))
            .filter(|a| a.g("lean_file").truthy() && a.g("receipt_json").truthy())
            .and_then(|a| a.g("lean_theorems").as_arr());
        let has_evidence = bound.zip(names.as_arr()).is_some_and(|(verified, cited)| {
            !cited.is_empty() && unique_nonblank_strings(names)
                && cited.iter().all(|name| verified.contains(name))
        });
        if bucket_of(nid) != "OWED" || !has_evidence {
            return Err(format!(
                "Priced obligation {nid} must be OWED and cite verified Lean theorems from its price derivation"
            ));
        }
    }

    // Required upstream OWED admission providers of every node
    let mut required_providers: HashMap<&str, BTreeSet<String>> = HashMap::new();
    for nid in &node_order {
        let node = node_by_id[nid];
        let bucket = bucket_of(nid);
        let required = required_providers.entry(nid.as_str()).or_default();
        for adm_id in str_list(node.g("holds_on")).unwrap_or_default() {
            let Some(provider_id) = catalog.get(adm_id.as_str()).and_then(|p| p.as_str()) else {
                return Err(format!(
                    "Node {nid} references unresolved admission identifier {} not in terms_catalog",
                    py_repr(&adm_id)
                ));
            };
            let provider_bucket = bucket_of(provider_id);
            if bucket != "IMAGINED" && provider_bucket != "OWED" {
                return Err(format!(
                    "{bucket} node {nid} cannot depend on admission {} from {provider_bucket} node {provider_id}",
                    py_repr(&adm_id)
                ));
            }
            if provider_id != nid && provider_bucket == "OWED" {
                required.insert(provider_id.to_string());
            }
        }
        if node.g("status_detail").as_str() == Some("DERIVED_CONDITIONALLY") {
            let has_bridge = required
                .iter()
                .any(|pid| matches!(node_by_id[pid].g("status_detail").as_str(),
                    Some("OPEN_PROOF_OBLIGATION" | "PRICED_PROOF_OBLIGATION")));
            if !has_bridge {
                return Err(format!(
                    "DERIVED_CONDITIONALLY node {nid} must depend on at least one OWED OPEN_PROOF_OBLIGATION bridge node or a verified priced obligation"
                ));
            }
        }
    }

    // Surjective theorem coverage across all receipts in lean_inventory
    for entry in inventory {
        let rec_rel = entry.g("receipt").as_str().unwrap_or("");
        let module = entry.g("module").as_str().unwrap_or("");
        let unref = sorted(receipt_theorems[rec_rel].difference(&referenced_theorems[rec_rel]).cloned());
        if !unref.is_empty() {
            return Err(format!(
                "Module {module} ({rec_rel}) has {} unreferenced theorem(s) in DAG: {}",
                unref.len(),
                py_repr_list(&unref)
            ));
        }
    }

    // Surjective coverage of N00-N33, OQ-01-OQ-08, RT-01-RT-12
    let mut expected_refs: Vec<String> = (0..34).map(|i| format!("N{i:02}")).collect();
    expected_refs.extend((1..9).map(|i| format!("OQ-{i:02}")));
    expected_refs.extend((1..13).map(|i| format!("RT-{i:02}")));
    let missing_refs = sorted(expected_refs.into_iter().filter(|r| !all_ref_tokens.contains(r)));
    if !missing_refs.is_empty() {
        return Err(format!(
            "DAG nodes are missing required research_map/OQ/RT references: {}",
            py_repr_list(&missing_refs)
        ));
    }

    for bucket in ALLOWED_BUCKETS {
        let declared = buckets_decl.g(bucket).g("count");
        let count = bucket_counts[bucket];
        if declared.as_i64() != Some(count as i64) {
            return Err(format!(
                "Bucket count mismatch for {bucket}: declared={}, actual={count}",
                declared.repr()
            ));
        }
    }

    let valid_node_ids: HashSet<String> = node_order.iter().cloned().collect();
    for nid in &node_order {
        let node = node_by_id[nid];
        check_node_id_references(node.g("title").as_str().unwrap_or(""), &valid_node_ids, &format!("node[{nid}].title"))?;
        check_node_id_references(
            node.g("statement").as_str().unwrap_or(""),
            &valid_node_ids,
            &format!("node[{nid}].statement"),
        )?;
    }

    // Edges, admission edge completeness, and acyclicity
    let edges = match data.g("edges") {
        J::Arr(e) if !e.is_empty() => e,
        _ => return Err("edges must be a non-empty list".into()),
    };
    let mut adj: HashMap<&str, Vec<&str>> = node_order.iter().map(|n| (n.as_str(), Vec::new())).collect();
    let mut indegree: HashMap<&str, usize> = node_order.iter().map(|n| (n.as_str(), 0)).collect();
    let mut seen_edges: HashSet<(&str, &str)> = HashSet::new();
    let mut actual_providers: HashMap<&str, BTreeSet<String>> =
        node_order.iter().map(|n| (n.as_str(), BTreeSet::new())).collect();

    let mut discharged_with_receipt = HashSet::new();
    for (idx, edge) in edges.iter().enumerate() {
        let known = |v: &J| v.as_str().and_then(|s| node_by_id.get_key_value(s)).map(|(k, _)| k.as_str());
        let Some(from) = known(edge.g("from")) else {
            return Err(format!("Edge #{idx} has unknown source node {}", edge.g("from").repr()));
        };
        let Some(to) = known(edge.g("to")) else {
            return Err(format!("Edge #{idx} has unknown target node {}", edge.g("to").repr()));
        };
        let (rf, rt) = (py_repr(from), py_repr(to));
        if from == to {
            return Err(format!("Self-loop on node {rf} is forbidden"));
        }
        if seen_edges.contains(&(from, to)) {
            return Err(format!("Duplicate edge ({rf}, {rt})"));
        }
        let kind = match edge.g("kind").as_str() {
            Some(k) if ALLOWED_EDGE_KINDS.contains(&k) => k,
            _ => return Err(format!("Edge ({rf} -> {rt}) has invalid kind {}", edge.g("kind").repr())),
        };
        let note = edge.get("note").map(|n| require_str(n, "edge note")).transpose()?.unwrap_or("");
        if note.trim().is_empty() {
            return Err(format!("Edge ({rf} -> {rt}) must have a non-empty note"));
        }
        check_claim_hygiene_text(note, &format!("edge[{from}->{to}].note"))?;
        check_node_id_references(note, &valid_node_ids, &format!("edge[{from}->{to}].note"))?;

        let (src_bucket, dst_bucket) = (bucket_of(from), bucket_of(to));
        if src_bucket == "IMAGINED" && dst_bucket != "IMAGINED" {
            return Err(format!(
                "Epistemic ordering violation: {dst_bucket} node {to} cannot depend on IMAGINED node {from}"
            ));
        }
        if dst_bucket == "DERIVED" && src_bucket == "OWED" && kind != "supplies_terms" {
            return Err(format!(
                "Edge from OWED node {from} to DERIVED node {to} must have kind 'supplies_terms'"
            ));
        }
        if kind == "supplies_terms" {
            if src_bucket != "OWED" {
                return Err(format!(
                    "Edge ({rf} -> {rt}) has kind 'supplies_terms' but source {rf} is in bucket {}",
                    py_repr(src_bucket)
                ));
            }
            actual_providers.get_mut(to).unwrap().insert(from.to_string());
        }
        if kind == "extends_to"
            && src_bucket == "DERIVED"
            && node_by_id[from].g("artifacts").g("lean_theorems").truthy()
        {
            discharged_with_receipt.insert(to);
        }
        seen_edges.insert((from, to));
        adj.get_mut(from).unwrap().push(to);
        *indegree.get_mut(to).unwrap() += 1;
    }

    // The historical obligation remains in the graph and names its checked discharge.
    for nid in &node_order {
        if node_by_id[nid.as_str()].g("status_detail").as_str() == Some("DISCHARGED_PROOF_OBLIGATION")
            && (bucket_of(nid) != "OWED" || !discharged_with_receipt.contains(nid.as_str()))
        {
            return Err(format!(
                "Discharged obligation {nid} must be OWED with an incoming extends_to edge from a DERIVED node with verified Lean theorems"
            ));
        }
    }

    // Exact correspondence between required OWED admission providers and supplies_terms edges
    for nid in &node_order {
        let required = &required_providers[nid.as_str()];
        let actual = &actual_providers[nid.as_str()];
        let missing: Vec<String> = required.difference(actual).cloned().collect();
        if !missing.is_empty() {
            return Err(format!(
                "Node {nid} is missing required 'supplies_terms' edge(s) from OWED provider(s): {}",
                py_repr_list(&missing)
            ));
        }
        let extra: Vec<String> = actual.difference(required).cloned().collect();
        if !extra.is_empty() {
            return Err(format!(
                "Node {nid} has 'supplies_terms' edge(s) from {} not matching its declared holds_on",
                py_repr_list(&extra)
            ));
        }
    }

    let mut queue: VecDeque<&str> = node_order.iter().map(String::as_str).filter(|n| indegree[n] == 0).collect();
    let mut visited: HashSet<&str> = HashSet::new();
    while let Some(curr) = queue.pop_front() {
        visited.insert(curr);
        for next in &adj[curr] {
            let d = indegree.get_mut(next).unwrap();
            *d -= 1;
            if *d == 0 {
                queue.push_back(next);
            }
        }
    }
    if visited.len() != node_order.len() {
        let cycle_nodes = sorted(node_order.iter().filter(|n| !visited.contains(n.as_str())).cloned());
        return Err(format!("Cycle detected in derivation DAG involving nodes: {}", py_repr_list(&cycle_nodes)));
    }

    let mut skipped_checks: BTreeMap<String, usize> = BTreeMap::new();
    if opts.run_checks {
        for check_rel in &all_checks {
            let run = run_check(src.root(), check_rel)?;
            if run.exit_code != 0 {
                return Err(format!(
                    "Check {check_rel} failed with exit code {}:\n{}\n{}",
                    run.exit_code, run.stdout, run.stderr
                ));
            }
            // exit 0 is not execution: a test target whose tests are ignored, or gated by an
            // environment variable and reporting SKIPPED, still exits 0
            if run.skipped > 0 {
                skipped_checks.insert(check_rel.clone(), run.skipped);
            }
        }
        if opts.fail_on_skips && !skipped_checks.is_empty() {
            let listed: Vec<String> = skipped_checks.iter().map(|(k, v)| format!("{k} (skipped={v})")).collect();
            return Err(format!("Checks exited 0 with skipped tests: {}", listed.join(", ")));
        }
    }

    Ok(Summary {
        valid: true,
        schema_version: data.g("schema_version").clone(),
        total_nodes: node_order.len(),
        bucket_counts,
        total_edges: edges.len(),
        supplies_terms_edges: actual_providers.values().map(BTreeSet::len).sum(),
        lean_modules_verified: inventory.len(),
        total_lean_theorems,
        checks_executed: if opts.run_checks { all_checks.len() } else { 0 },
        checks_executed_without_skips: if opts.run_checks { all_checks.len() - skipped_checks.len() } else { 0 },
        checks_with_skipped_tests: skipped_checks,
    })
}

/// How a listed check is executed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Runner {
    /// `cargo run --offline -q -p <package> --bin <name>` in `code/rust`.
    Bin { package: String, name: String },
    /// `cargo test --offline -p <package> --test <name> -- --nocapture` in `code/rust`.
    Test { package: String, name: String },
}

/// The integration tests of the inquiry-boundary workspace member.
pub const CW_CRATE_TESTS: &str = "code/rust/cognitive_warfare/tests";

/// The integration tests of the LGGR workspace member.
pub const LGGR_CRATE_TESTS: &str = "code/rust/tests/lggr";

/// Whether `check_rel` is a test file directly under `code/rust/cognitive_warfare/tests/`.
pub fn is_cw_crate_test(check_rel: &str) -> bool {
    check_rel
        .strip_prefix(CW_CRATE_TESTS)
        .and_then(|tail| tail.strip_prefix('/'))
        .is_some_and(|name| name.ends_with(".rs") && !name.contains(['/', '\\']))
}

/// Whether `check_rel` is a test file directly under `code/rust/tests/lggr/`.
pub fn is_lggr_crate_test(check_rel: &str) -> bool {
    check_rel
        .strip_prefix(LGGR_CRATE_TESTS)
        .and_then(|tail| tail.strip_prefix('/'))
        .is_some_and(|name| name.ends_with(".rs") && !name.contains(['/', '\\']))
}

#[derive(serde::Deserialize)]
struct CargoMetadata {
    packages: Vec<CargoPackage>,
}

#[derive(serde::Deserialize)]
struct CargoPackage {
    name: String,
    targets: Vec<CargoTarget>,
}

#[derive(serde::Deserialize)]
struct CargoTarget {
    name: String,
    kind: Vec<String>,
    src_path: std::path::PathBuf,
}

/// Find the Cargo bin or integration test registered for this exact check source.
pub fn resolve_runner(root: &Path, check_rel: &str) -> Option<Runner> {
    try_resolve_runner(root, check_rel).ok().flatten()
}

pub(crate) fn try_resolve_runner(root: &Path, check_rel: &str) -> Result<Option<Runner>, String> {
    if crate::dag_v2::store::validate_safe_rel_path(check_rel).is_err()
        || !check_rel.ends_with(".rs")
        || !(check_rel.starts_with("code/rust/checks/")
            || check_rel.starts_with("code/rust/tests/")
            || is_cw_crate_test(check_rel))
    {
        return Ok(None);
    }
    let Ok(source) = root.join(check_rel).canonicalize() else { return Ok(None) };
    let workspace = root.join("code/rust");
    for manifest in ["Cargo.toml", "tests/tfqm_engine/Cargo.toml"] {
        if manifest != "Cargo.toml" && (!check_rel.starts_with("code/rust/tests/") || !workspace.join(manifest).is_file()) {
            continue;
        }
        let out = Command::new("cargo")
            .args(["metadata", "--offline", "--no-deps", "--format-version", "1", "--manifest-path", manifest])
            .current_dir(&workspace)
            .output()
            .map_err(|e| format!("could not read Cargo metadata for {manifest}: {e}"))?;
        if !out.status.success() {
            return Err(format!("Cargo metadata for {manifest}: {}", String::from_utf8_lossy(&out.stderr)));
        }
        let metadata: CargoMetadata = serde_json::from_slice(&out.stdout)
            .map_err(|e| format!("invalid Cargo metadata for {manifest}: {e}"))?;
        for pkg in metadata.packages {
            for target in pkg.targets {
                if target.src_path.file_name() != source.file_name()
                    || target.src_path.canonicalize().ok().as_ref() != Some(&source)
                {
                    continue;
                }
                if target.kind.iter().any(|kind| kind == "bin") {
                    return Ok(Some(Runner::Bin { package: pkg.name, name: target.name }));
                }
                if target.kind.iter().any(|kind| kind == "test") {
                    return Ok(Some(Runner::Test { package: pkg.name, name: target.name }));
                }
            }
        }
    }
    Ok(None)
}

/// The name of the `[[test]]` target of a Cargo manifest whose `path` is `path`.
pub fn kernel_test_name(manifest: &str, path: &str) -> Option<String> {
    let value = |line: &str, key: &str| -> Option<String> {
        let rest = line.trim().strip_prefix(key)?.trim_start().strip_prefix('=')?.trim();
        rest.strip_prefix('"').and_then(|r| r.strip_suffix('"')).map(str::to_string)
    };
    let (mut in_test, mut name, mut found) = (false, None::<String>, None::<String>);
    let flush = |name: &mut Option<String>, found: &mut Option<String>| -> Option<String> {
        let r = if found.as_deref() == Some(path) { name.clone() } else { None };
        *name = None;
        *found = None;
        r
    };
    for line in manifest.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            if in_test {
                if let Some(n) = flush(&mut name, &mut found) {
                    return Some(n);
                }
            }
            in_test = t == "[[test]]";
            continue;
        }
        if in_test {
            if let Some(v) = value(t, "name") {
                name = Some(v);
            } else if let Some(v) = value(t, "path") {
                found = Some(v);
            }
        }
    }
    if in_test {
        return flush(&mut name, &mut found);
    }
    None
}

pub struct CheckRun {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    /// Ignored tests reported by the test harness plus output lines that start with `SKIPPED`.
    pub skipped: usize,
}

/// Count of tests that did not run: the `N ignored` figures of every `test result:` line and
/// the lines beginning with `SKIPPED` (what an environment-gated test prints).
pub fn parse_skipped(output: &str) -> usize {
    let mut total = 0;
    for line in output.lines() {
        let line = line.trim();
        if line.starts_with("SKIPPED") {
            total += 1;
        }
        if line.starts_with("test result:") {
            for part in line.split(';') {
                if let Some(n) = part.trim().strip_suffix(" ignored") {
                    total += n.trim().parse::<usize>().unwrap_or(0);
                }
            }
        }
    }
    total
}

fn run_check(root: &Path, check_rel: &str) -> Result<CheckRun, String> {
    let Some(runner) = try_resolve_runner(root, check_rel)? else {
        return Err(format!(
            "Check {check_rel} has no registered Rust check target (no interpreter is started for it)"
        ));
    };
    let mut cmd = Command::new("cargo");
    match &runner {
        Runner::Bin { package, name } => cmd.args(["run", "--offline", "-q", "-p", package, "--bin", name]),
        Runner::Test { package, name } => {
            if package == "tfqm_engine_integration_tests" {
                cmd.args([
                    "test",
                    "--offline",
                    "--manifest-path",
                    "tests/tfqm_engine/Cargo.toml",
                    "-p",
                    package,
                    "--test",
                    name,
                    "--",
                    "--nocapture",
                ])
            } else {
                cmd.args(["test", "--offline", "-p", package, "--test", name, "--", "--nocapture"])
            }
        }
    };
    let out = cmd
        .current_dir(root.join("code/rust"))
        .env("OMEGA_CODEX_ROOT", root)
        .output()
        .map_err(|e| format!("Check {check_rel}: cannot start cargo: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let skipped = match runner {
        Runner::Test { .. } => parse_skipped(&format!("{stdout}\n{stderr}")),
        Runner::Bin { .. } => 0,
    };
    Ok(CheckRun { exit_code: out.status.code().unwrap_or(-1), stdout, stderr, skipped })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skipped_counts() {
        let out = "SKIPPED: set X=1\ntest result: ok. 3 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out; finished in 0.1s\n";
        assert_eq!(parse_skipped(out), 3);
        assert_eq!(parse_skipped("test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured"), 0);
    }

    #[test]
    fn runner_of_a_direct_path() {
        let repo = codex_check_common::repo_root();
        assert_eq!(
            resolve_runner(&repo, "code/rust/tests/ready_intake.rs"),
            Some(Runner::Test { package: "tfqm_engine_integration_tests".into(), name: "ready_intake".into() })
        );
        let root = repo.as_path();
        assert_eq!(
            resolve_runner(root, "code/rust/checks/checks_g03/bin/check_cf_negative_mass.rs"),
            Some(Runner::Bin { package: "checks_g03".into(), name: "check_cf_negative_mass".into() })
        );
        assert_eq!(
            resolve_runner(root, "code/rust/checks/checks_g03/tests/test_cf_negative_mass.rs"),
            Some(Runner::Test { package: "checks_g03".into(), name: "test_cf_negative_mass".into() })
        );
        assert_eq!(resolve_runner(root, "audit/x.py"), None);
        assert_eq!(
            resolve_runner(root, "code/rust/cognitive_warfare/tests/bounded_loss.rs"),
            Some(Runner::Test { package: "inquiry-boundary".into(), name: "bounded_loss".into() })
        );
        assert_eq!(resolve_runner(root, "code/rust/src/cognitive_warfare/tests/sub/x.rs"), None);
        assert_eq!(resolve_runner(root, "code/rust/cognitive_warfare/lib.rs"), None);
        assert_eq!(
            resolve_runner(root, "code/rust/tests/lggr/archive_review.rs"),
            Some(Runner::Test { package: "lggr_derivations".into(), name: "archive_review".into() })
        );
        assert_eq!(resolve_runner(root, "code/rust/tests/lggr/sub/x.rs"), None);
        assert_eq!(resolve_runner(root, "code/rust/lggr/lib.rs"), None);
    }

    fn der_52_checks() -> Vec<(String, Runner)> {
        use crate::dag_v2::model::{ArtifactLocator, DagNodeV2};
        let root = codex_check_common::repo_root();
        let bytes = std::fs::read(root.join("dag/v2/nodes/b2/der-52.json")).unwrap();
        let node: DagNodeV2 = serde_json::from_slice(&bytes).unwrap();
        let mut checks = Vec::new();
        for artifact in node.artifacts {
            if let ArtifactLocator::RustCheck { crate_name, target, file, .. } = artifact {
                let (kind, name) = target.split_once(':').unwrap();
                let runner = match kind {
                    "bin" => Runner::Bin { package: crate_name, name: name.into() },
                    "test" => Runner::Test { package: crate_name, name: name.into() },
                    _ => panic!("unexpected DER-52 target {target}"),
                };
                checks.push((file.unwrap(), runner));
            }
        }
        assert_eq!(checks.len(), 4);
        checks
    }

    #[test]
    fn der_52_resolves_registered_sources() {
        let root = codex_check_common::repo_root();
        for (file, expected) in der_52_checks() {
            assert_eq!(try_resolve_runner(&root, &file).unwrap(), Some(expected), "{file}");
        }
        for file in [
            "code/rust/math/information_theory/information/local_observation.rs",
            "code/rust/checks/checks_g03/validate.rs",
            "code/rust/tests/spine/unregistered.rs",
        ] {
            assert_eq!(try_resolve_runner(&root, file).unwrap(), None, "{file}");
        }
    }

    #[test]
    #[ignore = "runs the four native Cargo targets and their scoped Lean checks"]
    fn der_52_dispatches_four_checks() {
        use crate::dag_v2::store::{FsStoreReader, StoreReader};
        let root = codex_check_common::repo_root();
        let reader = FsStoreReader::new(root.clone(), root.join("dag/v2"));
        let mut failed = Vec::new();
        for (file, target) in der_52_checks() {
            let run = reader.run_rust_check(&file).unwrap();
            println!("{target:?} exit={} skipped={}\n{}", run.exit_code, run.skipped, run.stdout);
            let executed = match target {
                Runner::Bin { .. } => true,
                Runner::Test { .. } => run.stdout.lines().any(|line| {
                    line.strip_prefix("test result: ok. ")
                        .and_then(|rest| rest.split_once(" passed;"))
                        .and_then(|(count, _)| count.parse::<usize>().ok())
                        .is_some_and(|count| count > 0)
                }),
            };
            if run.exit_code != 0 || !executed {
                eprintln!("{}", run.stderr);
                failed.push(file);
            }
        }
        assert!(failed.is_empty(), "failed DER-52 checks: {failed:?}");
    }

    #[test]
    fn kernel_test_targets_by_manifest_path() {
        let manifest = "[package]
name = \"k\"

[[test]]
name = \"port_wdp\"
path = \"tests/port/wdp.rs\"

[[test]]
path = \"tests/port/po.rs\"
name = \"port_po\"
";
        assert_eq!(kernel_test_name(manifest, "tests/port/wdp.rs").as_deref(), Some("port_wdp"));
        assert_eq!(kernel_test_name(manifest, "tests/port/po.rs").as_deref(), Some("port_po"));
        assert_eq!(kernel_test_name(manifest, "tests/port/none.rs"), None);
        assert_eq!(resolve_runner(Path::new("/nowhere"), "scripts/check_cf_negative_mass.py"), None);
    }
}
