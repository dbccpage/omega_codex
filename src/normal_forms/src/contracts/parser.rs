//! Contract document parser and evaluators ported from
//! `python/normal_forms/{nf_contract_parser,nf_evaluator,evaluator,
//! relational_eval,contract_model,contract_paths,migrate_contract,
//! schema_sql,schema_totality,db_context,validate_v0,validate_v1}.py`
//! and `python/normal_forms/domain/{contracts,contract_validation,
//! nf_domain_index,examples}.py`.
//!
//! AuthorityEffect: None.

use crate::contracts::{validate_contract, ContractViolation, NormalFormContract};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Parses one contract JSON document from text. Parse failures and validation
/// failures are typed violations, never panics.
pub fn parse_contract_json(
    text: &str,
    source: &str,
) -> Result<NormalFormContract, Vec<ContractViolation>> {
    let contract: NormalFormContract = match serde_json::from_str(text) {
        Ok(c) => c,
        Err(e) => {
            return Err(vec![ContractViolation::ParseError {
                path: source.to_string(),
                message: e.to_string(),
            }])
        }
    };
    validate_contract(&contract)?;
    Ok(contract)
}

/// v0 validator entry point (`validate_v0.py`).
pub fn validate_v0(contract: &NormalFormContract) -> Vec<ContractViolation> {
    let mut out = match validate_contract(contract) {
        Ok(()) => Vec::new(),
        Err(v) => v,
    };
    if contract.schema_version != "smplx.nf.contract.v0" {
        out.push(ContractViolation::InvalidSchemaVersion {
            contract_id: contract.identity.id.clone(),
            schema_version: contract.schema_version.clone(),
        });
    }
    out
}

/// v1 validator entry point (`validate_v1.py`).
pub fn validate_v1(contract: &NormalFormContract) -> Vec<ContractViolation> {
    let mut out = match validate_contract(contract) {
        Ok(()) => Vec::new(),
        Err(v) => v,
    };
    if contract.schema_version != "smplx.nf.contract.v1" {
        out.push(ContractViolation::InvalidSchemaVersion {
            contract_id: contract.identity.id.clone(),
            schema_version: contract.schema_version.clone(),
        });
    }
    out
}

/// Migration v0 -> v1 (`migrate_contract.py`): only the schema version field
/// changes; identity and authority fields are carried unchanged. A document
/// that is not v0 refuses migration.
pub fn migrate_v0_to_v1(
    contract: &NormalFormContract,
) -> Result<NormalFormContract, ContractViolation> {
    if contract.schema_version != "smplx.nf.contract.v0" {
        return Err(ContractViolation::InvalidSchemaVersion {
            contract_id: contract.identity.id.clone(),
            schema_version: contract.schema_version.clone(),
        });
    }
    let mut migrated = contract.clone();
    migrated.schema_version = "smplx.nf.contract.v1".to_string();
    Ok(migrated)
}

/// Contract path resolution (`contract_paths.py`): candidate JSON documents
/// under a directory, sorted for deterministic audit order.
pub fn contract_paths_in(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Ok(entries) = std::fs::read_dir(dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) == Some("json") {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// Catalog inventory (`catalog.py` / `catalog_inventory.py`): counts distinct
/// contract identifiers in a set of parsed documents and reports duplicates.
pub fn catalog_inventory(contracts: &[NormalFormContract]) -> (usize, Vec<String>) {
    let mut seen = BTreeSet::new();
    let mut duplicates = BTreeSet::new();
    for c in contracts {
        if !seen.insert(c.identity.id.clone()) {
            duplicates.insert(c.identity.id.clone());
        }
    }
    (seen.len(), duplicates.into_iter().collect())
}

/// Schema totality (`schema_totality.py`): a field list is total for a set of
/// documents when every document carries every field.
pub fn schema_totality(documents: &[serde_json::Value], fields: &[&str]) -> Vec<String> {
    let mut missing = BTreeSet::new();
    for doc in documents {
        let Some(obj) = doc.as_object() else {
            missing.insert("<non-object document>".to_string());
            continue;
        };
        for field in fields {
            if !obj.contains_key(*field) {
                missing.insert((*field).to_string());
            }
        }
    }
    missing.into_iter().collect()
}

/// SQL rendering (`schema_sql.py`): identifiers are admitted only when they
/// match the stem token rule; anything else refuses rendering.
pub fn render_create_table_sql(
    table: &str,
    columns: &[(&str, &str)],
) -> Result<String, ContractViolation> {
    fn ok_ident(s: &str) -> bool {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    }
    if !ok_ident(table)
        || columns
            .iter()
            .any(|(n, t)| !ok_ident(n) || t.is_empty() || t.contains(';'))
    {
        return Err(ContractViolation::InvalidStem {
            id: table.to_string(),
        });
    }
    let cols: Vec<String> = columns.iter().map(|(n, t)| format!("{n} {t}")).collect();
    Ok(format!("CREATE TABLE {table} ({});", cols.join(", ")))
}

/// Relational evaluation (`relational_eval.py` / `evaluator.py`): counts row
/// pairs violating a functional dependency given as determinant column
/// indices plus a dependent column index over string rows.
pub fn count_fd_violations(rows: &[Vec<String>], determinant: &[usize], dependent: usize) -> usize {
    let mut violations = 0usize;
    for i in 0..rows.len() {
        for j in (i + 1)..rows.len() {
            let same_det = determinant
                .iter()
                .all(|&c| rows[i].get(c) == rows[j].get(c));
            if same_det && rows[i].get(dependent) != rows[j].get(dependent) {
                violations += 1;
            }
        }
    }
    violations
}

/// Domain index (`nf_domain_index.py`): groups contract identifiers by the
/// domain segment of their stem.
pub fn domain_index(contract_ids: &[String]) -> std::collections::BTreeMap<String, Vec<String>> {
    let mut out: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    for id in contract_ids {
        let mut parts = id.split('.');
        let _ = parts.next();
        if let Some(domain) = parts.next() {
            out.entry(domain.to_string()).or_default().push(id.clone());
        }
    }
    for values in out.values_mut() {
        values.sort();
    }
    out
}
