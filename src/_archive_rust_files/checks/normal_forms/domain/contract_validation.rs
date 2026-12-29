//! Declarative normal-form contract validation.
//!
//! Ports `normal_forms/domain/contract_validation.py`: structural and
//! semantic checks of one contract mapping against the `smplx.nf.contract`
//! v0/v1 invariants. Input is a decoded JSON object (the contracts are read
//! from the JSON copies under [`crate::contracts_json_dir`]). Where Python
//! would raise `TypeError` testing an unhashable list or mapping for set
//! membership, this returns a `TypeError` [`DomainError`].

use serde_json::{Map, Value};

use super::error::{DomainError, DomainResult};
use super::pyfmt::{repr_value, str_value};

/// One structural or semantic defect in a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractDefect {
    /// Dotted field path.
    pub field: String,
    /// What is wrong.
    pub message: String,
}

fn defect(field: impl Into<String>, message: impl Into<String>) -> ContractDefect {
    ContractDefect { field: field.into(), message: message.into() }
}

/// Top-level sections every contract must carry.
pub const REQUIRED_TOP_LEVEL_SECTIONS: [&str; 11] = [
    "schema_version",
    "contract_kind",
    "identity",
    "classification",
    "purpose",
    "declarations_required",
    "evidence_required",
    "validation_criteria",
    "terminal_routes",
    "certification",
    "authorization",
];

/// Allowed `identity.status` values.
pub const VALID_STATUSES: [&str; 3] = ["active", "draft", "deprecated"];

/// Allowed `identity.family` values.
pub const VALID_FAMILIES: [&str; 27] = [
    "classical", "change", "physics", "epistemic", "evidence", "derivation", "coda", "representation", "fsp",
    "cochain", "cohomology", "recursion", "logic", "runtime", "motion", "relativistic", "query", "transport",
    "experimental", "compilation", "genesis", "bridge", "shape", "topology", "authority", "security", "code",
];

/// Allowed `classification.hierarchy_level` values.
pub const VALID_HIERARCHIES: [&str; 8] = [
    "genesis_form",
    "bridge_form",
    "form",
    "normal_form",
    "certified_normal_form",
    "authorized_normal_form",
    "transformation_contract",
    "authority_contract",
];

/// Allowed `classification.data_posture` values.
pub const VALID_DATA_POSTURES: [&str; 3] = ["at_rest", "in_motion", "in_transformation"];

/// Allowed `classification.mathematical_posture` values.
pub const VALID_MATH_POSTURES: [&str; 3] = ["operational", "formal_algebraic", "verified_mechanized"];

/// Allowed `contract_kind` values.
pub const VALID_CONTRACT_KINDS: [&str; 7] = [
    "normal_form_contract",
    "form_contract",
    "genesis_contract",
    "bridge_contract",
    "transformation_contract",
    "authority_contract",
    "evidence_contract",
];

/// Terminal routes that need no mapping entry.
pub const STANDARD_TERMINAL_ROUTES: [&str; 16] = [
    "Preserve",
    "Repair",
    "Invalidate",
    "Recompute",
    "Serialize",
    "Lift",
    "Escalate",
    "Unsupported",
    "ClosureFailure",
    "BudgetUnknown",
    "ConservativeInvalidate",
    "Quarantine",
    "Decompose",
    "Refuse",
    "Reject",
    "Abstain",
];

/// `value in frozenset_of_str`, raising for unhashable values as Python does.
fn in_set(value: Option<&Value>, set: &[&str]) -> DomainResult<bool> {
    match value {
        Some(Value::String(s)) => Ok(set.contains(&s.as_str())),
        Some(Value::Array(_)) => Err(DomainError::type_error("unhashable type: 'list'")),
        Some(Value::Object(_)) => Err(DomainError::type_error("unhashable type: 'dict'")),
        _ => Ok(false),
    }
}

fn repr_get(m: &Map<String, Value>, key: &str) -> String {
    m.get(key).map(repr_value).unwrap_or_else(|| "None".to_string())
}

fn nonempty_list(v: Option<&Value>) -> bool {
    matches!(v, Some(Value::Array(a)) if !a.is_empty())
}

fn validate_identity(ident: Option<&Value>) -> DomainResult<Vec<ContractDefect>> {
    let Some(Value::Object(ident)) = ident else {
        return Ok(vec![defect("identity", "identity section must be a mapping")]);
    };
    let mut out = Vec::new();
    for req in ["id", "name", "short_name", "version", "status", "family"] {
        if !ident.contains_key(req) {
            out.push(defect(format!("identity.{req}"), format!("Missing identity field: '{req}'")));
        }
    }
    if !in_set(ident.get("status"), &VALID_STATUSES)? {
        out.push(defect("identity.status", format!("Invalid status: {}", repr_get(ident, "status"))));
    }
    if !in_set(ident.get("family"), &VALID_FAMILIES)? {
        out.push(defect("identity.family", format!("Invalid family: {}", repr_get(ident, "family"))));
    }
    Ok(out)
}

fn validate_classification(classif: Option<&Value>) -> DomainResult<Vec<ContractDefect>> {
    let Some(Value::Object(c)) = classif else {
        return Ok(vec![defect("classification", "classification section must be a mapping")]);
    };
    let mut out = Vec::new();
    if !in_set(c.get("hierarchy_level"), &VALID_HIERARCHIES)? {
        out.push(defect(
            "classification.hierarchy_level",
            format!("Invalid hierarchy: {}", repr_get(c, "hierarchy_level")),
        ));
    }
    if !nonempty_list(c.get("subject_kind")) {
        out.push(defect("classification.subject_kind", "subject_kind must be a non-empty sequence"));
    }
    if !in_set(c.get("data_posture"), &VALID_DATA_POSTURES)? {
        out.push(defect(
            "classification.data_posture",
            format!("Invalid data_posture: {}", repr_get(c, "data_posture")),
        ));
    }
    if !in_set(c.get("mathematical_posture"), &VALID_MATH_POSTURES)? {
        out.push(defect(
            "classification.mathematical_posture",
            format!("Invalid math posture: {}", repr_get(c, "mathematical_posture")),
        ));
    }
    Ok(out)
}

fn validate_purpose(purpose: Option<&Value>) -> Vec<ContractDefect> {
    let Some(Value::Object(p)) = purpose else {
        return vec![defect("purpose", "purpose section must be a mapping")];
    };
    let mut out = Vec::new();
    for field in ["excludes_anomaly", "preserves_invariant", "protected_skeleton", "erased_structure", "non_claims"] {
        if !p.contains_key(field) {
            out.push(defect(format!("purpose.{field}"), format!("Missing purpose field: '{field}'")));
        }
    }
    if !nonempty_list(p.get("non_claims")) {
        out.push(defect("purpose.non_claims", "non_claims must be a non-empty sequence of explicit boundaries"));
    }
    out
}

fn validate_routes_map(data: &Map<String, Value>) -> DomainResult<Vec<ContractDefect>> {
    let mut out = Vec::new();
    for sec in ["declarations_required", "validation_criteria", "terminal_routes"] {
        if !nonempty_list(data.get(sec)) {
            out.push(defect(sec, format!("{sec} must be a non-empty list")));
        }
    }
    if !matches!(data.get("evidence_required"), Some(Value::Array(_))) {
        out.push(defect("evidence_required", "evidence_required must be a list"));
    }
    let mut combined: Map<String, Value> = Map::new();
    for key in ["terminal_route_map", "canonical_terminal_map"] {
        if let Some(Value::Object(m)) = data.get(key) {
            for (k, v) in m {
                combined.insert(k.clone(), v.clone());
            }
        }
    }
    if let Some(Value::Array(routes)) = data.get("terminal_routes") {
        if !combined.is_empty() {
            for route in routes {
                let mapped = match route {
                    Value::String(s) => combined.contains_key(s) || STANDARD_TERMINAL_ROUTES.contains(&s.as_str()),
                    Value::Array(_) => return Err(DomainError::type_error("unhashable type: 'list'")),
                    Value::Object(_) => return Err(DomainError::type_error("unhashable type: 'dict'")),
                    _ => false,
                };
                if !mapped {
                    out.push(defect(
                        "terminal_route_map",
                        format!("Terminal route '{}' has no mapping entry in terminal_route_map", str_value(route)),
                    ));
                }
            }
        }
    }
    Ok(out)
}

fn validate_certification_auth(data: &Map<String, Value>) -> Vec<ContractDefect> {
    let mut out = Vec::new();
    match data.get("certification") {
        Some(Value::Object(cert)) => {
            if !matches!(cert.get("certificate_required"), Some(Value::Bool(_))) {
                out.push(defect("certification.certificate_required", "certificate_required must be a boolean"));
            }
            if !matches!(cert.get("verifier_required"), Some(Value::Bool(_))) {
                out.push(defect("certification.verifier_required", "verifier_required must be a boolean"));
            }
        }
        _ => out.push(defect("certification", "certification section must be a mapping")),
    }
    match data.get("authorization") {
        Some(Value::Object(auth)) => {
            if !matches!(auth.get("authorized_by"), None | Some(Value::Null)) {
                out.push(defect(
                    "authorization.authorized_by",
                    format!(
                        "authorized_by must be null (AuthorityEffect: None), got {}",
                        repr_get(auth, "authorized_by")
                    ),
                ));
            }
            if auth.get("certified_implies_authorized") != Some(&Value::Bool(false)) {
                out.push(defect(
                    "authorization.certified_implies_authorized",
                    "certified_implies_authorized must be explicitly false",
                ));
            }
        }
        _ => out.push(defect("authorization", "authorization section must be a mapping")),
    }
    out
}

/// Validate one contract mapping against the `smplx.nf.contract.v0` invariants.
///
/// A missing top-level section short-circuits: only those defects are returned.
pub fn validate_contract_dict(data: &Value, _filename_stem: Option<&str>) -> DomainResult<Vec<ContractDefect>> {
    let data = data.as_object().ok_or_else(|| DomainError::type_error("contract must be a mapping"))?;
    let top: Vec<ContractDefect> = REQUIRED_TOP_LEVEL_SECTIONS
        .iter()
        .filter(|s| !data.contains_key(**s))
        .map(|s| defect(*s, format!("Missing required top-level section: '{s}'")))
        .collect();
    if !top.is_empty() {
        return Ok(top);
    }
    let mut out = Vec::new();
    let sv = data.get("schema_version").and_then(Value::as_str);
    if !matches!(sv, Some("smplx.nf.contract.v0" | "smplx.nf.contract.v1")) {
        out.push(defect("schema_version", format!("Unsupported schema_version: {}", repr_get(data, "schema_version"))));
    }
    if !in_set(data.get("contract_kind"), &VALID_CONTRACT_KINDS)? {
        out.push(defect("contract_kind", format!("Unsupported contract_kind: {}", repr_get(data, "contract_kind"))));
    }
    out.extend(validate_identity(data.get("identity"))?);
    out.extend(validate_classification(data.get("classification"))?);
    out.extend(validate_purpose(data.get("purpose")));
    out.extend(validate_routes_map(data)?);
    out.extend(validate_certification_auth(data));
    Ok(out)
}
