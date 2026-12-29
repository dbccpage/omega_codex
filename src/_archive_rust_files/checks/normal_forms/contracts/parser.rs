//! The earlier single-file contract parser and the v0 to v1 migration.
//!
//! Ports `normal_forms/nf_contract_parser.py`. That file predates the split
//! into `contract_model.py`, `validate_v0.py`, `validate_v1.py` and
//! `catalog.py`, and differs from them in three places, which are kept here:
//!
//! - the finding label falls back to `identity.id` even when it is empty or
//!   not a string (`str(None)` gives `"None"`);
//! - v0 `schema_ref` resolution tries the reference, then its file name beside
//!   the contract, then `../contracts_nf_standards/<name>` (never
//!   `_golden_nfs/`), using `exists()`; v1 only tries the direct path;
//! - `validate_contract` loads the standard when the one passed is empty.
//!
//! Its `check_catalog` globs only the top level. The argparse `main` is left out.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::model::{document_label, json_counterpart, load_json, path_name, quadrilateral_of, Finding, FindingSink};
use super::paths;
use super::pyvalue::{py_str, py_strip, PyDict, PyValue};
use super::validate_v0::validate_v0_with;
use super::validate_v1::{is_v1_version, validate_v1_with};
use super::ContractError;

/// Which Python file's rules a validator follows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flavor {
    /// `validate_v0.py` / `validate_v1.py` with `contract_model.py`.
    Current,
    /// `nf_contract_parser.py`.
    Legacy,
}

impl Flavor {
    pub(crate) fn label(self, doc: &PyValue, path: Option<&Path>, fallback: &str) -> String {
        match self {
            Flavor::Current => document_label(doc, path, fallback),
            Flavor::Legacy => {
                if let Some(p) = path {
                    return path_name(p);
                }
                match doc.as_dict().and_then(|d| d.get("identity")).and_then(PyValue::as_dict) {
                    Some(identity) => match identity.get("id") {
                        Some(id) => py_str(id),
                        None => fallback.to_string(),
                    },
                    None => fallback.to_string(),
                }
            }
        }
    }
}

fn exists(p: &Path) -> bool {
    p.exists()
}

/// The legacy v0 `schema_ref` check.
pub(crate) fn legacy_schema_ref_v0(doc: &PyDict, path: Option<&Path>, sink: &mut FindingSink) {
    let Some(sref) = doc.get("schema_ref") else {
        return;
    };
    let text = match sref {
        PyValue::Str(s) if !py_strip(s).is_empty() => s,
        _ => {
            sink.fail("invalid_schema_ref", "schema_ref must be a non-empty string path");
            return;
        }
    };
    let Some(p) = path else {
        return;
    };
    let parent = p.parent().unwrap_or_else(|| Path::new(""));
    let mapped = json_counterpart(text);
    let name = path_name(Path::new(&mapped));
    let mut candidates: Vec<PathBuf> = vec![parent.join(&mapped), parent.join(&name)];
    if let Some(grand) = parent.parent() {
        candidates.push(grand.join("contracts_nf_standards").join(&name));
    }
    if !candidates.iter().any(|c| exists(c)) {
        sink.fail("invalid_schema_ref", format!("schema_ref '{text}' does not exist on disk"));
    }
}

/// The legacy v1 `schema_ref` check (direct path only, and only with a path).
pub(crate) fn legacy_schema_ref_v1(doc: &PyDict, path: Option<&Path>, sink: &mut FindingSink) {
    let (Some(sref), Some(p)) = (doc.get("schema_ref"), path) else {
        return;
    };
    match sref {
        PyValue::Str(s) if !py_strip(s).is_empty() => {
            let parent = p.parent().unwrap_or_else(|| Path::new(""));
            if !exists(&parent.join(json_counterpart(s))) {
                sink.fail("invalid_schema_ref", format!("schema_ref '{s}' does not exist on disk"));
            }
        }
        _ => sink.fail("invalid_schema_ref", "schema_ref must be a non-empty string path"),
    }
}

/// `nf_contract_parser.validate_contract_v0`.
pub fn validate_contract_v0(
    doc: &PyValue,
    standard: &PyDict,
    path: Option<&Path>,
    index_data: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_v0_with(doc, standard, path, index_data, Flavor::Legacy)
}

/// `nf_contract_parser.validate_contract_v1` (`schema_v1` is unused, as in Python).
pub fn validate_contract_v1(
    doc: &PyValue,
    _schema_v1: Option<&PyValue>,
    path: Option<&Path>,
    standard: Option<&PyDict>,
    index_data: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_v1_with(doc, path, standard, index_data, Flavor::Legacy)
}

/// `nf_contract_parser.validate_contract`: dispatch by `schema_version`.
pub fn validate_contract(
    doc: &PyValue,
    standard: Option<&PyDict>,
    schema_v1: Option<&PyValue>,
    path: Option<&Path>,
    index_data: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    let Some(d) = doc.as_dict() else {
        let label = path.map(path_name).unwrap_or_else(|| "contract".to_string());
        return Ok(vec![Finding::new(label, "document", "the file does not hold a mapping")]);
    };
    let loaded;
    let standard = match standard {
        Some(s) if !s.is_empty() => s,
        _ => {
            loaded = super::catalog::default_standard()?;
            &loaded
        }
    };
    if is_v1_version(d.get_or_none("schema_version")) {
        return validate_contract_v1(doc, schema_v1, path, Some(standard), index_data);
    }
    validate_contract_v0(doc, standard, path, index_data)
}

/// `nf_contract_parser.check_document`.
pub fn check_document(
    path: &Path,
    doc: &PyValue,
    standard: &PyDict,
    index_data: Option<&PyValue>,
    schema_v1: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_contract(doc, Some(standard), schema_v1, Some(path), index_data)
}

/// `nf_contract_parser.check_catalog`: top-level `nf.*.json` only.
pub fn check_catalog(
    catalog: Option<&Path>,
    standard_path: Option<&Path>,
    index_path: Option<&Path>,
) -> Result<Vec<Finding>, ContractError> {
    let catalog = catalog.map(Path::to_path_buf).unwrap_or_else(paths::contracts_dir);
    let standard_path = standard_path.map(Path::to_path_buf).unwrap_or_else(paths::standard_path);
    let index_path = index_path.map(Path::to_path_buf).unwrap_or_else(paths::index_path);
    let standard = match load_json(&standard_path) {
        Ok(PyValue::Dict(d)) => d,
        Ok(_) => {
            return Ok(vec![Finding::new(
                path_name(&standard_path),
                "standard",
                "the standard file is not a mapping",
            )])
        }
        Err(ContractError::Json { message, .. }) => {
            return Ok(vec![Finding::new(path_name(&standard_path), "json_error", message)])
        }
        Err(e) => return Err(e),
    };
    let index_data = if index_path.is_file() { load_json(&index_path).ok() } else { None };
    let mut found: Vec<PathBuf> = std::fs::read_dir(&catalog)
        .map(|rd| {
            rd.filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| {
                    let n = path_name(p);
                    n.starts_with("nf.") && n.ends_with(".json")
                })
                .collect()
        })
        .unwrap_or_default();
    found.sort();
    let mut findings = Vec::new();
    if found.is_empty() {
        findings.push(Finding::new(path_name(&catalog), "catalog", "no nf.*.json contracts were found"));
    }
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    for path in &found {
        let document = match load_json(path) {
            Ok(d) => d,
            Err(ContractError::Json { message, .. }) => {
                let first = message.lines().next().unwrap_or_default().to_string();
                findings.push(Finding::new(path_name(path), "json_error", first));
                continue;
            }
            Err(e) => return Err(e),
        };
        findings.extend(check_document(path, &document, &standard, index_data.as_ref(), None)?);
        let cid = document
            .as_dict()
            .and_then(|d| d.get("identity"))
            .and_then(PyValue::as_dict)
            .and_then(|i| i.get("id"))
            .and_then(PyValue::as_str);
        if let Some(cid) = cid {
            match seen.get(cid) {
                Some(prev) => findings.push(Finding::new(
                    path_name(path),
                    "duplicate_id",
                    format!("{cid} is also declared by {prev}"),
                )),
                None => {
                    seen.insert(cid.to_string(), path_name(path));
                }
            }
        }
    }
    Ok(findings)
}

/// Python `dict(v)` for a decoded value: a mapping is copied; a list must
/// hold two-item sequences. Keys other than strings cannot be held by
/// [`PyDict`] and are refused with a type error.
fn py_dict(v: &PyValue) -> Result<PyDict, ContractError> {
    match v {
        PyValue::Dict(d) => Ok(d.clone()),
        PyValue::List(items) => {
            let mut out = PyDict::new();
            for (n, item) in items.iter().enumerate() {
                let pair = match item {
                    PyValue::List(_) | PyValue::Str(_) => item.py_iter()?,
                    PyValue::Dict(d) => d.keys().map(PyValue::from).collect(),
                    _ => {
                        return Err(ContractError::Type(format!(
                            "cannot convert dictionary update sequence element #{n} to a sequence"
                        )))
                    }
                };
                if pair.len() != 2 {
                    return Err(ContractError::Value(format!(
                        "dictionary update sequence element #{n} has length {}; 2 is required",
                        pair.len()
                    )));
                }
                match &pair[0] {
                    PyValue::Str(k) => out.insert(k.clone(), pair[1].clone()),
                    other if !other.hashable() => return Err(super::pyvalue::unhashable(other)),
                    other => {
                        return Err(ContractError::Type(format!(
                            "non-string key of type '{}' is not supported",
                            other.type_name()
                        )))
                    }
                }
            }
            Ok(out)
        }
        PyValue::Str(s) if s.is_empty() => Ok(PyDict::new()),
        PyValue::Str(_) => Err(ContractError::Value(
            "dictionary update sequence element #0 has length 1; 2 is required".into(),
        )),
        other => Err(ContractError::Type(format!("'{}' object is not iterable", other.type_name()))),
    }
}

fn get_or<'a>(d: &'a PyDict, key: &str, default: &'a PyValue) -> &'a PyValue {
    d.get(key).unwrap_or(default)
}

fn str_list(items: &[&str]) -> PyValue {
    PyValue::List(items.iter().map(|s| PyValue::from(*s)).collect())
}

/// `migrate_v0_to_v1(doc)`: rewrite a v0 contract as a flat v1 contract.
pub fn migrate_v0_to_v1(doc: &PyValue) -> Result<PyDict, ContractError> {
    let Some(doc) = doc.as_dict() else {
        return Err(ContractError::Value("doc must be a dictionary".into()));
    };
    let empty = PyValue::Dict(PyDict::new());
    let empty_list = PyValue::List(Vec::new());
    let quad = quadrilateral_of(doc).cloned().unwrap_or_default();
    let is_true = quad.get("qualifies_as_true_normal_form").is_some_and(PyValue::truthy);

    let mut v1 = PyDict::new();
    v1.insert("schema_version", PyValue::from("smplx.nf.contract.v1"));
    v1.insert("contract_kind", get_or(doc, "contract_kind", &PyValue::from("normal_form_contract")).clone());

    let mut ident = py_dict(get_or(doc, "identity", &empty))?;
    ident.setdefault("theory_status", PyValue::from(if is_true { "established" } else { "proposed" }));
    let status = ident.get("status").cloned().unwrap_or_else(|| PyValue::from("draft"));
    ident.setdefault("contract_status", status);
    ident.setdefault("verification_status", PyValue::from("absent"));
    v1.insert("identity", PyValue::Dict(ident));

    let mut classif = py_dict(get_or(doc, "classification", &empty))?;
    classif.setdefault("hierarchy_level", PyValue::from(if is_true { "normal_form" } else { "form" }));
    let default_skeleton = str_list(&["relational_schema"]);
    let subject = get_or(doc, "purpose", &empty)
        .attr_get_or("protected_skeleton", &default_skeleton)?
        .clone();
    classif.setdefault("subject_kind", subject);
    classif.setdefault("data_posture", PyValue::from("at_rest"));
    classif.setdefault("mathematical_posture", PyValue::from("operational"));
    v1.insert("classification", PyValue::Dict(classif));

    let mut purpose = py_dict(get_or(doc, "purpose", &empty))?;
    purpose.setdefault("excludes_anomaly", get_or(&quad, "anomaly_exclusion", &PyValue::from("")).clone());
    purpose.setdefault("preserves_invariant", PyValue::from(""));
    purpose.setdefault("protected_skeleton", str_list(&["relational_schema"]));
    purpose.setdefault("erased_structure", PyValue::List(Vec::new()));
    purpose.setdefault("non_claims", str_list(&["does not imply external authorization"]));
    v1.insert("purpose", PyValue::Dict(purpose));

    for key in ["declarations_required", "evidence_required", "validation_criteria"] {
        v1.insert(key, PyValue::List(get_or(doc, key, &empty_list).py_iter()?));
    }
    v1.insert("terminal_routes", PyValue::List(get_or(doc, "terminal_routes", &empty_list).py_iter()?));
    let route_map = doc.get_or_none("terminal_route_map");
    let route_map = if route_map.truthy() { route_map } else { get_or(doc, "canonical_terminal_map", &empty) };
    v1.insert("terminal_route_map", PyValue::Dict(py_dict(route_map)?));

    let mut cert = py_dict(get_or(doc, "certification", &empty))?;
    cert.setdefault("certificate_required", PyValue::Bool(false));
    cert.setdefault("certificate_kind", PyValue::None);
    cert.setdefault("obstruction_class_required", PyValue::Bool(false));
    cert.setdefault("loss_ledger_required", PyValue::Bool(false));
    cert.setdefault("loss_ledger_trigger_id", PyValue::None);
    cert.setdefault("verifier_required", PyValue::Bool(false));
    v1.insert("certification", PyValue::Dict(cert));

    let mut auth = py_dict(get_or(doc, "authorization", &empty))?;
    auth.setdefault("authorized_by", PyValue::None);
    auth.insert("certified_implies_authorized", PyValue::Bool(false));
    v1.insert("authorization", PyValue::Dict(auth));

    let mut exts = py_dict(get_or(doc, "extensions", &empty))?;
    if let Some(def) = doc.get("definition") {
        exts.insert("definition", def.clone());
    }
    if let Some(q) = doc.get("quadrilateral") {
        let holder = exts.get("definition").cloned().unwrap_or_else(|| empty.clone());
        if !holder.py_contains(&PyValue::from("quadrilateral"))? {
            exts.insert("quadrilateral", q.clone());
        }
    }
    if !exts.is_empty() {
        v1.insert("extensions", PyValue::Dict(exts));
    }
    Ok(v1)
}
