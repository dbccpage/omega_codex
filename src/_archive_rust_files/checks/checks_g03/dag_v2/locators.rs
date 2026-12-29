//! Federated ArtifactLocator, Lean 4.33.0 receipt + closure, and dual-schema Rust receipt verification.

use crate::dag_v2::hash::{is_hex40, is_hex64, sha256_hex};
use crate::dag_v2::model::{ArtifactLocator, VerifyMode};
use crate::dag_v2::store::{validate_safe_rel_path, StoreReader};
use crate::textscan::lean_imported_names;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const FORBIDDEN_AXIOMS: [&str; 2] = ["Classical.choice", "sorryAx"];
pub const DEFAULT_ALLOWED_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];

#[derive(Default)]
pub struct CheckMemo {
    pub file_sha: BTreeMap<String, Result<String, String>>,
    pub json_cache: BTreeMap<String, Result<Value, String>>,
    pub lean_imports: BTreeMap<String, Vec<String>>,
    scoped_sources: Option<BTreeMap<(String, String), BTreeMap<String, String>>>,
    pub gated_vars: BTreeMap<String, Vec<String>>,
}

impl CheckMemo {
    pub fn sha256_repo(&mut self, reader: &dyn StoreReader, rel: &str) -> Result<String, String> {
        if let Some(cached) = self.file_sha.get(rel) {
            return cached.clone();
        }
        let res = reader
            .read_repo_bytes(rel)
            .map(|b| sha256_hex(&b))
            .map_err(|e| e.to_string());
        self.file_sha.insert(rel.to_string(), res.clone());
        res
    }

    pub fn read_repo_json(&mut self, reader: &dyn StoreReader, rel: &str) -> Result<Value, String> {
        if let Some(cached) = self.json_cache.get(rel) {
            return cached.clone();
        }
        let res = reader
            .read_repo_bytes(rel)
            .map_err(|e| e.to_string())
            .and_then(|b| {
                serde_json::from_slice::<Value>(&b).map_err(|e| format!("{rel}: {e}"))
            });
        self.json_cache.insert(rel.to_string(), res.clone());
        res
    }

    fn scoped_sources_for(&mut self, reader: &dyn StoreReader, module: &str, receipt: &str) -> BTreeMap<String, String> {
        let sources = self.scoped_sources.get_or_insert_with(|| {
            let mut sources = BTreeMap::new();
            let registry = reader.read_repo_bytes("dag/derivations/integration/verification/lean_receipt_modules.json")
                .ok().and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok());
            if let Some(rows) = registry.as_ref().and_then(|table| table.get("modules")).and_then(Value::as_array) {
                for row in rows {
                    if row.get("scoped_project").and_then(Value::as_bool) != Some(true) {
                        continue;
                    }
                    if let (Some(name), Some(path), Some(bindings)) = (
                        row.get("module").and_then(Value::as_str),
                        row.get("receipt").and_then(Value::as_str),
                        row.get("scoped_import_sources").and_then(Value::as_object),
                    ) {
                        let resolved = bindings.iter().filter_map(|(key, value)| Some((key.clone(), value.as_str()?.to_owned()))).collect();
                        sources.insert((name.to_owned(), path.to_owned()), resolved);
                    }
                }
            }
            sources
        });
        sources.get(&(module.to_owned(), receipt.to_owned())).cloned().unwrap_or_default()
    }

    pub fn lean_imports_for(&mut self, reader: &dyn StoreReader, rel: &str) -> Vec<String> {
        if let Some(cached) = self.lean_imports.get(rel) {
            return cached.clone();
        }
        let imports = reader
            .read_repo_bytes(rel)
            .ok()
            .map(|b| lean_imported_names(&String::from_utf8_lossy(&b)))
            .unwrap_or_default();
        self.lean_imports.insert(rel.to_string(), imports.clone());
        imports
    }
}

pub fn verify_locator_hash(
    reader: &dyn StoreReader,
    memo: &mut CheckMemo,
    locator: &ArtifactLocator,
    context: &str,
    require_digest_for_local: bool,
    failures: &mut Vec<String>,
    warnings: &mut Vec<String>,
) {
    if let Some(raw_corr) = locator.correspondence_status() {
        let corr = raw_corr.trim();
        if corr != "MATCHED" {
            let msg = format!(
                "LOCATOR_CORRESPONDENCE_MISMATCH: {context}: locator correspondence_status is '{corr}' (requires MATCHED)"
            );
            if require_digest_for_local {
                failures.push(msg);
            } else {
                warnings.push(msg);
            }
        }
    }
    match locator {
        ArtifactLocator::LocalDisk {
            path,
            line_start,
            line_end,
            content_sha256,
            ..
        } => {
            if let Err(e) = validate_safe_rel_path(path) {
                failures.push(format!("{context}: unsafe local_disk path: {e}"));
                return;
            }
            if !reader.repo_file_exists(path) {
                failures.push(format!("{context}: missing local_disk file '{path}'"));
                return;
            }
            if let (Some(s), Some(e)) = (line_start, line_end) {
                if s > e {
                    failures.push(format!(
                        "{context}: invalid line span {s}..{e} on '{path}'"
                    ));
                    return;
                }
            }
            if line_start.is_some() || line_end.is_some() {
                if let Ok(bytes) = reader.read_repo_bytes(path) {
                    let lines = String::from_utf8_lossy(&bytes).lines().count() as u64;
                    if let Some(e) = line_end {
                        if *e > lines {
                            failures.push(format!(
                                "{context}: line_end {e} exceeds {lines} lines in '{path}'"
                            ));
                        }
                    }
                    if let Some(s) = line_start {
                        if *s > lines {
                            failures.push(format!(
                                "{context}: line_start {s} exceeds {lines} lines in '{path}'"
                            ));
                        }
                    }
                }
            }
            match content_sha256 {
                Some(expected) => {
                    if !is_hex64(expected) {
                        failures.push(format!(
                            "{context}: invalid 64-hex content_sha256 on '{path}'"
                        ));
                    } else if let Ok(actual) = memo.sha256_repo(reader, path) {
                        if &actual != expected {
                            failures.push(format!(
                                "{context}: SHA-256 mismatch on '{path}' (expected {expected}, got {actual})"
                            ));
                        }
                    }
                }
                None if require_digest_for_local => {
                    failures.push(format!(
                        "{context}: local_disk locator '{path}' missing required content_sha256"
                    ));
                }
                None => {
                    warnings.push(format!(
                        "{context}: local_disk locator '{path}' omits optional content_sha256"
                    ));
                }
            }
        }
        ArtifactLocator::GitBlob {
            repo,
            commit_sha,
            path,
            git_blob_sha,
            ..
        } => {
            if repo.trim().is_empty() {
                failures.push(format!("{context}: git_blob empty repo"));
            }
            if let Err(e) = validate_safe_rel_path(path) {
                failures.push(format!("{context}: unsafe git_blob path: {e}"));
            }
            if !is_hex40(commit_sha) {
                failures.push(format!("{context}: git_blob invalid 40-hex commit_sha"));
            } else if let Some(false) = reader.git_object_exists(commit_sha) {
                failures.push(format!(
                    "{context}: git_blob commit_sha {commit_sha} not found in git store"
                ));
            }
            if let Some(blob) = git_blob_sha {
                if !is_hex40(blob) {
                    failures.push(format!("{context}: git_blob invalid 40-hex git_blob_sha"));
                } else if let Some(false) = reader.git_object_exists(blob) {
                    failures.push(format!(
                        "{context}: git_blob object {blob} not found in git store"
                    ));
                }
            }
        }
        ArtifactLocator::LeanDecl {
            module,
            file,
            theorems,
            receipt_path,
            source_sha256,
            ..
        } => {
            if module.trim().is_empty() {
                failures.push(format!("{context}: lean_decl empty module"));
            }
            if let Err(e) = validate_safe_rel_path(file) {
                failures.push(format!("{context}: unsafe lean_decl file path: {e}"));
                return;
            }
            if !reader.repo_file_exists(file) {
                failures.push(format!("{context}: missing lean_decl file '{file}'"));
                return;
            }
            if theorems.is_empty() {
                failures.push(format!("{context}: lean_decl '{module}' has empty theorems[]"));
            }
            if let Some(rp) = receipt_path {
                if let Err(e) = validate_safe_rel_path(rp) {
                    failures.push(format!("{context}: unsafe lean_decl receipt_path: {e}"));
                } else if !reader.repo_file_exists(rp) {
                    failures.push(format!("{context}: missing lean_decl receipt '{rp}'"));
                }
            }
            if let Some(expected) = source_sha256 {
                if !is_hex64(expected) {
                    failures.push(format!("{context}: lean_decl invalid 64-hex source_sha256"));
                } else if let Ok(actual) = memo.sha256_repo(reader, file) {
                    if &actual != expected {
                        failures.push(format!(
                            "{context}: lean_decl source_sha256 mismatch on '{file}'"
                        ));
                    }
                }
            }
        }
        ArtifactLocator::RustCheck {
            crate_name,
            target,
            file,
            receipt_path,
            bound_sha256,
            ..
        } => {
            if crate_name.trim().is_empty() || target.trim().is_empty() {
                failures.push(format!("{context}: rust_check empty crate or target"));
            }
            if let Some(f) = file {
                if let Err(e) = validate_safe_rel_path(f) {
                    failures.push(format!("{context}: unsafe rust_check file path: {e}"));
                } else if !f.starts_with("code/rust") || !f.ends_with(".rs") {
                    failures.push(format!(
                        "{context}: rust_check file '{f}' must live under code/rust/ and end in .rs"
                    ));
                } else if !reader.repo_file_exists(f) {
                    failures.push(format!("{context}: missing rust_check file '{f}'"));
                }
            }
            if let Some(rp) = receipt_path {
                if let Err(e) = validate_safe_rel_path(rp) {
                    failures.push(format!("{context}: unsafe rust_check receipt_path: {e}"));
                } else if !reader.repo_file_exists(rp) {
                    failures.push(format!("{context}: missing rust_check receipt '{rp}'"));
                }
            }
            if let Some(bsha) = bound_sha256 {
                if !is_hex64(bsha) {
                    failures.push(format!("{context}: rust_check invalid 64-hex bound_sha256"));
                } else {
                    let target_path = receipt_path.as_deref().or(file.as_deref());
                    if let Some(tp) = target_path {
                        if reader.repo_file_exists(tp) {
                            if let Ok(actual) = memo.sha256_repo(reader, tp) {
                                if &actual != bsha {
                                    failures.push(format!(
                                        "{context}: rust_check bound_sha256 mismatch on '{tp}'"
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        ArtifactLocator::VectorStore {
            provider,
            store_id,
            file_id,
            embedding_text_sha256,
            ..
        } => {
            if provider.trim().is_empty() || store_id.trim().is_empty() || file_id.trim().is_empty()
            {
                failures.push(format!("{context}: vector_store missing required identifier"));
            }
            if let Some(h) = embedding_text_sha256 {
                if !is_hex64(h) {
                    failures.push(format!(
                        "{context}: vector_store invalid 64-hex embedding_text_sha256"
                    ));
                }
            }
        }
        ArtifactLocator::PostgresPgvector {
            dsn_alias,
            schema,
            table,
            primary_key,
            ..
        } => {
            if dsn_alias.trim().is_empty()
                || schema.trim().is_empty()
                || table.trim().is_empty()
                || primary_key.trim().is_empty()
            {
                failures.push(format!(
                    "{context}: postgres_pgvector missing required identifier"
                ));
            }
        }
        ArtifactLocator::GraphDb {
            engine, node_uri, ..
        } => {
            if engine.trim().is_empty() || node_uri.trim().is_empty() {
                failures.push(format!("{context}: graph_db missing engine or node_uri"));
            }
        }
        ArtifactLocator::ObjectStorage {
            provider,
            bucket,
            storage_key,
            content_sha256,
            ..
        } => {
            if provider.trim().is_empty()
                || bucket.trim().is_empty()
                || storage_key.trim().is_empty()
            {
                failures.push(format!("{context}: object_storage missing identifier"));
            }
            if !is_hex64(content_sha256) {
                failures.push(format!(
                    "{context}: object_storage invalid 64-hex content_sha256"
                ));
            } else {
                let cas_rel = format!("cas/{content_sha256}");
                if reader.v2_file_exists(&cas_rel) {
                    if let Ok(bytes) = reader.read_v2_bytes(&cas_rel) {
                        let actual = sha256_hex(&bytes);
                        if &actual != content_sha256 {
                            failures.push(format!(
                                "{context}: local CAS blob digest mismatch for {cas_rel}"
                            ));
                        }
                    }
                }
            }
        }
        ArtifactLocator::ExternalUri {
            uri,
            identifier,
            cached_cas_sha256,
            triage_disposition,
            ..
        } => {
            if uri.trim().is_empty() || identifier.trim().is_empty() {
                failures.push(format!("{context}: external_uri empty uri or identifier"));
            }
            if let Some(h) = cached_cas_sha256 {
                if !is_hex64(h) {
                    failures.push(format!(
                        "{context}: external_uri invalid 64-hex cached_cas_sha256"
                    ));
                } else {
                    let cas_rel = format!("cas/{h}");
                    if reader.v2_file_exists(&cas_rel) {
                        if let Ok(bytes) = reader.read_v2_bytes(&cas_rel) {
                            if &sha256_hex(&bytes) != h {
                                failures.push(format!(
                                    "{context}: external_uri CAS blob digest mismatch for {cas_rel}"
                                ));
                            }
                        }
                    }
                }
            }
            if let Some(disp) = triage_disposition {
                if disp == "QUARANTINED" && require_digest_for_local {
                    failures.push(format!(
                        "{context}: external_uri has triage_disposition=QUARANTINED"
                    ));
                }
            }
        }
    }
}

fn lean_source_path<'a>(relocations: &'a BTreeMap<String, String>, path: &'a str) -> &'a str {
    relocations.get(path).map(String::as_str).unwrap_or(path)
}

pub fn verify_lean_locator(
    reader: &dyn StoreReader,
    memo: &mut CheckMemo,
    relocations: &BTreeMap<String, String>,
    module: &str,
    file: &str,
    theorems: &[String],
    receipt_path: Option<&str>,
    locator_allowed_axioms: Option<&[String]>,
    source_sha256: Option<&str>,
    context: &str,
    failures: &mut Vec<String>,
) {
    let Some(rec_rel) = receipt_path else {
        failures.push(format!(
            "{context}: lean_decl '{module}' missing required receipt_path"
        ));
        return;
    };
    let receipt = match memo.read_repo_json(reader, rec_rel) {
        Ok(v) => v,
        Err(e) => {
            failures.push(format!("{context}: cannot read Lean receipt '{rec_rel}': {e}"));
            return;
        }
    };
    if receipt.get("verified").and_then(Value::as_bool) != Some(true) {
        failures.push(format!("{context}: Lean receipt '{rec_rel}' is not verified: true"));
    }
    let file = lean_source_path(relocations, file);
    let source = receipt.get("source").and_then(Value::as_str);
    if source.map(|path| lean_source_path(relocations, path)) != Some(file) {
        failures.push(format!(
            "{context}: Lean receipt '{rec_rel}' source mismatch (expected '{file}')"
        ));
    }
    let live_sha = match memo.sha256_repo(reader, file) {
        Ok(s) => s,
        Err(e) => {
            failures.push(format!("{context}: cannot hash Lean file '{file}': {e}"));
            return;
        }
    };
    if receipt.get("source_sha256").and_then(Value::as_str) != Some(live_sha.as_str()) {
        failures.push(format!(
            "{context}: Lean receipt '{rec_rel}' source_sha256 mismatch for '{file}'"
        ));
    }
    if let Some(expected_loc_sha) = source_sha256 {
        if expected_loc_sha != live_sha {
            failures.push(format!(
                "{context}: lean_decl source_sha256 does not match '{file}'"
            ));
        }
    }

    // Scoped lakefile check when present
    if let Some(lake_sha) = receipt.get("scoped_lakefile_sha256").and_then(Value::as_str) {
        let lake_rel = Path::new(rec_rel)
            .with_file_name("lakefile.toml")
            .to_string_lossy()
            .replace('\\', "/");
        match memo.sha256_repo(reader, &lake_rel) {
            Ok(actual) if actual == lake_sha => {}
            Ok(_) => failures.push(format!(
                "{context}: scoped_lakefile_sha256 mismatch for '{lake_rel}'"
            )),
            Err(e) => failures.push(format!(
                "{context}: missing scoped lakefile '{lake_rel}': {e}"
            )),
        }
    }

    // Direct imports & transitive import closure SHA-256 verification
    if let Some(direct) = receipt.get("direct_imports").and_then(Value::as_object) {
        for (imp_rel, imp_sha) in direct {
            match imp_sha.as_str() {
                Some(expected) => match memo.sha256_repo(reader, lean_source_path(relocations, imp_rel)) {
                    Ok(actual) if actual == expected => {}
                    Ok(_) => failures.push(format!(
                        "{context}: Lean receipt '{rec_rel}' direct_import SHA-256 mismatch for '{imp_rel}'"
                    )),
                    Err(_) => failures.push(format!(
                        "{context}: Lean receipt '{rec_rel}' references missing direct_import '{imp_rel}'"
                    )),
                },
                None => failures.push(format!(
                    "{context}: non-string direct_import SHA in '{rec_rel}'"
                )),
            }
        }
    }

    let Some(closure) = receipt.get("import_closure").and_then(Value::as_object) else {
        failures.push(format!(
            "{context}: Lean receipt '{rec_rel}' missing import_closure object"
        ));
        return;
    };

    // Check transitive closure completeness if module maps via lean_module_source or root file
    let scoped_sources = if receipt.get("scoped_lakefile_sha256").is_some() {
        memo.scoped_sources_for(reader, module, rec_rel)
    } else {
        BTreeMap::new()
    };
    for (name, source) in &scoped_sources {
        if let Err(error) = codex_check_common::validate_scoped_import(name, source) {
            failures.push(format!("{context}: {error}"));
        }
    }
    let expected_closure = compute_lean_closure(reader, memo, relocations, &scoped_sources, module, file);
    for (name, source) in &scoped_sources {
        if expected_closure.get(name).map(String::as_str) != Some(lean_source_path(relocations, source)) {
            failures.push(format!("{context}: scoped source {source} is not imported as {name}"));
        }
    }
    let recorded: BTreeSet<_> = closure.keys().map(|key| lean_source_path(relocations, key)).collect();
    if recorded.len() != closure.len() {
        failures.push(format!("{context}: Lean receipt '{rec_rel}' repeats a relocated import"));
    }
    let expected_set: BTreeSet<&str> = expected_closure.values().map(String::as_str).collect();
    for exp_rel in &expected_set {
        if !recorded.contains(exp_rel) {
            failures.push(format!(
                "{context}: Lean receipt '{rec_rel}' import_closure omits transitive import '{exp_rel}'"
            ));
        }
    }
    for k in recorded {
        if !expected_set.contains(k) {
            failures.push(format!(
                "{context}: Lean receipt '{rec_rel}' import_closure lists non-imported '{k}'"
            ));
        }
    }
    for (imp_rel, imp_sha) in closure {
        match imp_sha.as_str() {
            Some(expected) => match memo.sha256_repo(reader, lean_source_path(relocations, imp_rel)) {
                Ok(actual) if actual == expected => {}
                Ok(_) => failures.push(format!(
                    "{context}: Lean receipt '{rec_rel}' import_closure SHA-256 mismatch for '{imp_rel}'"
                )),
                Err(_) => failures.push(format!(
                    "{context}: Lean receipt '{rec_rel}' missing import_closure file '{imp_rel}'"
                )),
            },
            None => failures.push(format!(
                "{context}: non-string import_closure SHA in '{rec_rel}'"
            )),
        }
    }

    // Axiom & theorem dependency checks
    let receipt_allowed: BTreeSet<String> = receipt
        .get("allowed_axioms")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_else(|| DEFAULT_ALLOWED_AXIOMS.iter().map(|s| s.to_string()).collect());

    for ax in &receipt_allowed {
        if FORBIDDEN_AXIOMS.contains(&ax.as_str()) {
            failures.push(format!(
                "{context}: Lean receipt '{rec_rel}' allows forbidden axiom '{ax}'"
            ));
        }
    }
    if let Some(loc_ax) = locator_allowed_axioms {
        for ax in loc_ax {
            if FORBIDDEN_AXIOMS.contains(&ax.as_str()) {
                failures.push(format!(
                    "{context}: lean_decl allows forbidden axiom '{ax}'"
                ));
            }
        }
    }

    let Some(deps) = receipt.get("dependencies").and_then(Value::as_object) else {
        failures.push(format!(
            "{context}: Lean receipt '{rec_rel}' missing dependencies object"
        ));
        return;
    };

    let mut seen_thms = BTreeSet::new();
    for thm in theorems {
        if !seen_thms.insert(thm.as_str()) {
            failures.push(format!("{context}: duplicate theorem '{thm}' in lean_decl"));
            continue;
        }
        let Some(thm_axs) = deps.get(thm).and_then(Value::as_array) else {
            failures.push(format!(
                "{context}: theorem '{module}.{thm}' missing from Lean receipt '{rec_rel}'"
            ));
            continue;
        };
        for ax_val in thm_axs {
            let Some(ax) = ax_val.as_str() else {
                failures.push(format!(
                    "{context}: non-string axiom in '{module}.{thm}'"
                ));
                continue;
            };
            if FORBIDDEN_AXIOMS.contains(&ax) {
                failures.push(format!(
                    "{context}: theorem '{module}.{thm}' uses forbidden axiom '{ax}'"
                ));
            }
            if !receipt_allowed.contains(ax) {
                failures.push(format!(
                    "{context}: theorem '{module}.{thm}' uses axiom '{ax}' outside allowed_axioms"
                ));
            }
        }
    }
}

fn compute_lean_closure(
    reader: &dyn StoreReader,
    memo: &mut CheckMemo,
    relocations: &BTreeMap<String, String>,
    scoped_sources: &BTreeMap<String, String>,
    root_module: &str,
    root_file: &str,
) -> BTreeMap<String, String> {
    let module_file = |name: &str| codex_check_common::lean_module_components(name)
        .map(|parts| format!("{}.lean", parts.join("/")))
        .unwrap_or_else(|| format!("{}.lean", name.replace('.', "/")));
    let module_path = module_file(root_module);
    let package_dir = root_file.strip_suffix(&module_path);
    let mut seen = BTreeSet::from([root_module.to_string()]);
    let mut stack = vec![(root_module.to_string(), Some(root_file.to_string()))];
    let mut out = BTreeMap::new();
    while let Some((m, explicit_rel)) = stack.pop() {
        let rel = explicit_rel.unwrap_or_else(|| {
            if let Some(path) = scoped_sources.get(&m) {
                return path.clone();
            }
            if let Some(dir) = package_dir {
                let local = format!("{dir}{}", module_file(&m));
                if reader.repo_file_exists(&local) {
                    return local;
                }
            }
            codex_check_common::lean_module_source(&m)
        });
        let rel = lean_source_path(relocations, &rel);
        if !reader.repo_file_exists(rel) {
            continue;
        }
        if m != root_module {
            out.insert(m.clone(), rel.to_owned());
        }
        for imp in memo.lean_imports_for(reader, rel) {
            if seen.insert(imp.clone()) {
                stack.push((imp, None));
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub fn verify_rust_locator(
    reader: &dyn StoreReader,
    memo: &mut CheckMemo,
    relocations: &BTreeMap<String, String>,
    crate_name: &str,
    target: &str,
    file: Option<&str>,
    receipt_path: Option<&str>,
    strict_required: bool,
    mode: VerifyMode,
    run_checks: bool,
    fail_on_skips: bool,
    context: &str,
    failures: &mut Vec<String>,
    warnings: &mut Vec<String>,
    stale_count: &mut usize,
    python_v1_count: &mut usize,
) {
    let mut record_issue = |msg: String, is_stale: bool, is_py1: bool| {
        if is_stale {
            *stale_count += 1;
        }
        if is_py1 {
            *python_v1_count += 1;
        }
        if strict_required || mode == VerifyMode::Strict {
            failures.push(msg);
        } else {
            warnings.push(msg);
        }
    };

    if let Some(rp) = receipt_path {
        let current_edition = rp
            .strip_prefix("dag/derivations/integration/verification/evidence/gated_execution_receipts/current/")
            .and_then(|path| path.split_once('/'))
            .and_then(|(edition, _)| edition.strip_prefix('v'))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        let resolve = |path: &str| relocate_rust_path(reader, relocations, path, current_edition);
        let val = match memo.read_repo_json(reader, rp) {
            Ok(v) => v,
            Err(e) => {
                failures.push(format!("{context}: cannot read Rust receipt '{rp}': {e}"));
                return;
            }
        };
        let schema = val.get("schema").and_then(Value::as_str).unwrap_or("");
        if schema == "omega_codex.gated_execution_receipt/1" {
            record_issue(
                format!(
                    "{context}: GATED_RECEIPT_RECORDED_UNDER_PYTHON in '{rp}' (/1 schema rejected for Rust)"
                ),
                false,
                true,
            );
            return;
        }
        if schema == "omega_codex.gated_execution_receipt/2" {
            let exit_ok = val.get("exit_code").and_then(Value::as_i64) == Some(0);
            let result_ok = val.get("result").and_then(Value::as_str) == Some("PASS");
            let tests_run = val.get("tests_run").and_then(Value::as_i64).unwrap_or(0);
            let failures_cnt = val.get("failures").and_then(Value::as_i64).unwrap_or(1);
            let errors_cnt = val.get("errors").and_then(Value::as_i64).unwrap_or(1);
            let skipped_cnt = val.get("skipped").and_then(Value::as_i64).unwrap_or(1);
            if !exit_ok || !result_ok || tests_run <= 0 || failures_cnt != 0 || errors_cnt != 0 || skipped_cnt != 0 {
                record_issue(
                    format!("{context}: gated Rust receipt '{rp}' did not cleanly PASS without skips"),
                    true,
                    false,
                );
                return;
            }
            let Some(bound) = val.get("bound_sha256").and_then(Value::as_object) else {
                record_issue(
                    format!("{context}: gated Rust receipt '{rp}' missing bound_sha256"),
                    true,
                    false,
                );
                return;
            };
            if bound.is_empty() {
                record_issue(
                    format!("{context}: gated Rust receipt '{rp}' has empty bound_sha256"),
                    true,
                    false,
                );
                return;
            }
            let mut bound_resolved = BTreeSet::new();
            for (k, v) in bound {
                let Some(expected) = v.as_str() else {
                    record_issue(
                        format!("{context}: STALE_RUST_RECEIPT non-string digest for '{k}' in '{rp}'"),
                        true,
                        false,
                    );
                    return;
                };
                let resolved = resolve(k);
                match memo.sha256_repo(reader, &resolved) {
                    Ok(actual) if actual == expected => {
                        bound_resolved.insert(k.clone());
                        bound_resolved.insert(resolved);
                    }
                    Ok(_) => {
                        record_issue(
                            format!("{context}: STALE_RUST_RECEIPT SHA mismatch on '{resolved}' in '{rp}'"),
                            true,
                            false,
                        );
                        return;
                    }
                    Err(_) => {
                        record_issue(
                            format!("{context}: STALE_RUST_RECEIPT missing bound file '{resolved}' in '{rp}'"),
                            true,
                            false,
                        );
                        return;
                    }
                }
            }
            if let Some(f) = file {
                let relocated_f = resolve(f);
                if !bound_resolved.contains(f) && !bound_resolved.contains(&relocated_f) {
                    record_issue(
                        format!(
                            "{context}: RUST_RECEIPT_FILE_UNBOUND: receipt '{rp}' bound_sha256 does not bind locator file '{f}'"
                        ),
                        true,
                        false,
                    );
                    return;
                }
            } else if !receipt_matches_crate_target(&val, resolve, crate_name, target) {
                record_issue(
                    format!(
                        "{context}: RUST_RECEIPT_TARGET_MISMATCH: receipt '{rp}' check/command does not match crate '{crate_name}' target '{target}'"
                    ),
                    true,
                    false,
                );
                return;
            }
            return;
        }
        if schema.ends_with("_rust_verification/1") {
            let exit_ok = val.get("exit_status").and_then(Value::as_i64) == Some(0);
            let failed = val.pointer("/tests/failed").and_then(Value::as_i64).unwrap_or(1);
            let ignored = val.pointer("/tests/ignored").and_then(Value::as_i64).unwrap_or(1);
            let passed_empty = val
                .pointer("/tests/passed")
                .and_then(Value::as_array)
                .map_or(true, Vec::is_empty);
            if !exit_ok || failed != 0 || ignored != 0 || passed_empty {
                record_issue(
                    format!("{context}: Rust verification receipt '{rp}' has failing/ignored/empty tests"),
                    true,
                    false,
                );
                return;
            }
            let Some(file_map) = val.get("file_sha256").and_then(Value::as_object) else {
                record_issue(
                    format!("{context}: Rust verification receipt '{rp}' missing file_sha256"),
                    true,
                    false,
                );
                return;
            };
            if file_map.is_empty() {
                record_issue(
                    format!("{context}: Rust verification receipt '{rp}' has empty file_sha256"),
                    true,
                    false,
                );
                return;
            }
            let mut bound_resolved = BTreeSet::new();
            for (k, v) in file_map {
                let Some(expected) = v.as_str() else {
                    record_issue(
                        format!("{context}: STALE_RUST_RECEIPT non-string digest for '{k}' in '{rp}'"),
                        true,
                        false,
                    );
                    return;
                };
                let resolved = resolve(k);
                match memo.sha256_repo(reader, &resolved) {
                    Ok(actual) if actual == expected => {
                        bound_resolved.insert(k.clone());
                        bound_resolved.insert(resolved);
                    }
                    Ok(_) => {
                        record_issue(
                            format!("{context}: STALE_RUST_RECEIPT SHA mismatch on '{resolved}' in '{rp}'"),
                            true,
                            false,
                        );
                        return;
                    }
                    Err(_) => {
                        record_issue(
                            format!("{context}: STALE_RUST_RECEIPT missing file '{resolved}' in '{rp}'"),
                            true,
                            false,
                        );
                        return;
                    }
                }
            }
            if let Some(f) = file {
                let relocated_f = resolve(f);
                if !bound_resolved.contains(f) && !bound_resolved.contains(&relocated_f) {
                    record_issue(
                        format!(
                            "{context}: RUST_RECEIPT_FILE_UNBOUND: receipt '{rp}' file_sha256 does not bind locator file '{f}'"
                        ),
                        true,
                        false,
                    );
                    return;
                }
            } else if !receipt_matches_crate_target(&val, resolve, crate_name, target) {
                record_issue(
                    format!(
                        "{context}: RUST_RECEIPT_TARGET_MISMATCH: receipt '{rp}' check/command does not match crate '{crate_name}' target '{target}'"
                    ),
                    true,
                    false,
                );
                return;
            }
            return;
        }
        failures.push(format!(
            "{context}: unrecognized Rust receipt schema '{schema}' in '{rp}'"
        ));
        return;
    }

    // receipt_path is None
    let Some(f) = file else {
        record_issue(
            format!(
                "{context}: MISSING_RUST_RECEIPT: rust_check '{crate_name}:{target}' omits both file and receipt_path"
            ),
            false,
            false,
        );
        return;
    };

    if run_checks {
        match reader.run_rust_check(f) {
            Ok(run) => {
                if run.exit_code != 0 {
                    failures.push(format!(
                        "{context}: cargo check '{f}' failed with exit code {}",
                        run.exit_code
                    ));
                } else if fail_on_skips && run.skipped > 0 {
                    failures.push(format!(
                        "{context}: cargo check '{f}' reported {} skipped tests",
                        run.skipped
                    ));
                }
            }
            Err(e) => failures.push(format!("{context}: cannot run '{f}': {e}")),
        }
        return;
    }

    if strict_required || mode == VerifyMode::Strict {
        failures.push(format!(
            "{context}: MISSING_RUST_RECEIPT: rust_check '{f}' lacks receipt_path (and --run-checks was not passed)"
        ));
        return;
    }

    // MigratedBaseline on non-APPROVED node/doc: probe legacy gated execution receipts for telemetry warnings
    if let Ok(bytes) = reader.read_repo_bytes(f) {
        let text = String::from_utf8_lossy(&bytes);
        if text.contains("OMEGA_TEST_") {
            let stem = Path::new(f)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let candidates = [
                format!("dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v2/{stem}.json"),
                format!("dag/derivations/integration/verification/evidence/gated_execution_receipts/current/{stem}.json"),
                format!("dag/derivations/integration/verification/evidence/gated_execution_receipts/{stem}.json"),
            ];
            if let Some(found_rp) = candidates.iter().find(|c| reader.repo_file_exists(c)) {
                verify_rust_locator(
                    reader,
                    memo,
                    relocations,
                    crate_name,
                    target,
                    Some(f),
                    Some(found_rp),
                    false,
                    mode,
                    false,
                    false,
                    context,
                    failures,
                    warnings,
                    stale_count,
                    python_v1_count,
                );
                return;
            }
        }
    }
    warnings.push(format!(
        "{context}: MISSING_RUST_RECEIPT: legacy rust_check '{f}' lacks receipt_path"
    ));
}

fn receipt_matches_crate_target(
    val: &Value,
    resolve: impl Fn(&str) -> String,
    crate_name: &str,
    target: &str,
) -> bool {
    let (target_kind, target_name) = match target.split_once(':') {
        Some((k, n)) => (k, n),
        None => ("", target),
    };
    if target_name.is_empty() {
        return false;
    }

    let resolved_check = val
        .get("check")
        .and_then(Value::as_str)
        .map(resolve);
    let check_stem = resolved_check
        .as_deref()
        .and_then(|s| Path::new(s).file_stem())
        .and_then(|s| s.to_str());

    let cmd: Vec<&str> = val
        .get("command")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();

    let cmd_has_pair = |flag: &str, expected: &str| -> bool {
        cmd.windows(2).any(|w| w[0] == flag && w[1] == expected)
    };

    let target_matches = check_stem == Some(target_name)
        || match target_kind {
            "test" => cmd_has_pair("--test", target_name),
            "bin" => cmd_has_pair("--bin", target_name),
            _ => {
                cmd_has_pair("--test", target_name)
                    || cmd_has_pair("--bin", target_name)
                    || cmd.contains(&target_name)
            }
        };

    let crate_matches = cmd_has_pair("-p", crate_name)
        || cmd_has_pair("--package", crate_name)
        || cmd
            .iter()
            .any(|arg| arg.contains(&format!("{crate_name}/Cargo.toml")))
        || resolved_check
            .as_deref()
            .is_some_and(|c| c.contains(&format!("/{crate_name}/")));

    target_matches && crate_matches
}

fn relocate_rust_path(
    reader: &dyn StoreReader,
    relocations: &BTreeMap<String, String>,
    recorded: &str,
    current_edition: bool,
) -> String {
    // A versioned current receipt binds the canonical path, even when it is missing.
    let check = recorded.strip_prefix("code/rust/checks/");
    if current_edition && check.is_some() {
        return recorded.to_owned();
    }
    if let Some(mapped) = relocations.get(recorded) {
        return mapped.clone();
    }
    if let Some(rest) = check {
        if !reader.repo_file_exists(recorded) {
            return format!("code/rust/src/checks/{rest}");
        }
    }
    recorded.to_owned()
}
