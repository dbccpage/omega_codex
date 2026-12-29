//! Load a normal-form catalog and dispatch v0 or v1 validation.
//!
//! Ports the loading, listing and validation parts of `normal_forms/catalog.py`
//! (the argparse `main` is left out). Contract files are the JSON copies
//! `nf.*.json`; a JSON decode failure takes the place of the Python
//! `yaml_error` finding and is reported with code `json_error`.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::model::{load_json, path_name, Finding};
use super::paths;
use super::pyvalue::{PyDict, PyValue};
use super::validate_v0::validate_contract_v0;
use super::validate_v1::{is_v1_version, validate_contract_v1};
use super::ContractError;

/// Loads the standard (`_golden_nfs/standard.json`) when it exists, else `{}`.
pub fn default_standard() -> Result<PyDict, ContractError> {
    let p = paths::standard_path();
    if !p.is_file() {
        return Ok(PyDict::new());
    }
    match load_json(&p)? {
        PyValue::Dict(d) => Ok(d),
        other => Err(ContractError::Type(format!(
            "the standard is a '{}', not a mapping",
            other.type_name()
        ))),
    }
}

/// `validate_contract(doc, standard=None, schema_v1=None, path=None, index_data=None)`.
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
        Some(s) => s,
        None => {
            loaded = default_standard()?;
            &loaded
        }
    };
    if is_v1_version(d.get_or_none("schema_version")) {
        return validate_contract_v1(doc, schema_v1, path, Some(standard), index_data);
    }
    validate_contract_v0(doc, standard, path, index_data)
}

/// `check_document(path, doc, standard, index_data=None, schema_v1=None)`.
pub fn check_document(
    path: &Path,
    doc: &PyValue,
    standard: &PyDict,
    index_data: Option<&PyValue>,
    schema_v1: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_contract(doc, Some(standard), schema_v1, Some(path), index_data)
}

fn glob_nf_json(dir: &Path) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    entries
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| {
            let name = path_name(p);
            name.starts_with("nf.") && name.ends_with(".json")
        })
        .collect()
}

/// `_contract_paths(catalog)`: sorted `nf.*.json` in the catalog and its `bqnf/`.
pub fn contract_paths(catalog: &Path) -> Vec<PathBuf> {
    let mut found = glob_nf_json(catalog);
    let bqnf = catalog.join("bqnf");
    if bqnf.is_dir() {
        found.extend(glob_nf_json(&bqnf));
    }
    found.sort();
    found.dedup();
    found
}

/// The JSON path of a contract named by its key (`nf.classical.3nf`), in the
/// default catalog, or `bqnf/` when the top level does not hold it.
pub fn contract_path(name: &str) -> PathBuf {
    let file = format!("{name}.json");
    let top = paths::contracts_dir().join(&file);
    if top.is_file() {
        return top;
    }
    let nested = paths::contracts_dir().join("bqnf").join(&file);
    if nested.is_file() {
        nested
    } else {
        top
    }
}

/// Loads one contract by its key from the default catalog.
pub fn load_contract(name: &str) -> Result<PyValue, ContractError> {
    let p = contract_path(name);
    if !p.is_file() {
        return Err(ContractError::FileNotFound(format!("Cannot resolve contract JSON for {name}")));
    }
    load_json(&p)
}

/// Loads one contract file from a path.
pub fn load_contract_path(path: &Path) -> Result<PyValue, ContractError> {
    load_json(path)
}

/// The keys (file stems) of every contract in the default catalog, sorted by path.
pub fn list_contracts() -> Vec<String> {
    contract_paths(&paths::contracts_dir())
        .iter()
        .map(|p| super::model::path_stem(p))
        .collect()
}

/// `check_catalog(catalog=None, standard_path=None, index_path=None)`.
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

    let mut findings = Vec::new();
    let found = contract_paths(&catalog);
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
        let contract_id = document
            .as_dict()
            .and_then(|d| d.get("identity"))
            .and_then(PyValue::as_dict)
            .and_then(|i| i.get("id"))
            .and_then(PyValue::as_str);
        if let Some(cid) = contract_id {
            match seen.get(cid) {
                Some(previous) => findings.push(Finding::new(
                    path_name(path),
                    "duplicate_id",
                    format!("{cid} is also declared by {previous}"),
                )),
                None => {
                    seen.insert(cid.to_string(), path_name(path));
                }
            }
        }
    }
    Ok(findings)
}
