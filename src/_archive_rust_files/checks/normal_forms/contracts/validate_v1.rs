//! Validator for `smplx.nf.contract.v1` flat contracts.
//!
//! Ports `normal_forms/validate_v1.py`. Python exceptions (iterating a
//! non-iterable `terminal_routes`, an unhashable route) become `Err`.
//!
//! AuthorityEffect: None.

use std::path::Path;

use super::model::{
    as_text, canonical_default_set, check_index_status, check_schema_ref, check_verified_claim,
    path_stem, reject_unknown_fields, route_image, Finding, FindingSink,
};
use super::pyvalue::{py_is, py_set, py_str, PyDict, PyValue};
use super::ContractError;
use super::parser::Flavor;

/// `_REQUIRED_SECTIONS`.
pub const REQUIRED_SECTIONS: [&str; 11] = [
    "schema_version",
    "contract_kind",
    "identity",
    "classification",
    "purpose",
    "declarations_required",
    "validation_criteria",
    "terminal_routes",
    "terminal_route_map",
    "certification",
    "authorization",
];

/// `_IDENTITY_FIELDS`.
pub const IDENTITY_FIELDS: [&str; 8] = [
    "id",
    "name",
    "short_name",
    "version",
    "family",
    "theory_status",
    "contract_status",
    "verification_status",
];

/// `_PURPOSE_FIELDS`.
pub const PURPOSE_FIELDS: [&str; 4] =
    ["excludes_anomaly", "preserves_invariant", "protected_skeleton", "non_claims"];

/// The two accepted v1 schema versions.
pub const V1_VERSIONS: [&str; 2] = ["smplx.nf.contract.v1", "smplx.nf.contract_schema.v1"];

/// True when `schema_version` names a v1 contract.
pub fn is_v1_version(version: &PyValue) -> bool {
    V1_VERSIONS.iter().any(|v| super::pyvalue::py_eq(version, &PyValue::from(*v)))
}

/// `validate_contract_v1(doc, schema_v1=None, path=None, standard=None, index_data=None)`.
///
/// `schema_v1` is accepted and ignored, as in Python (`del schema_v1`).
pub fn validate_contract_v1(
    doc: &PyValue,
    _schema_v1: Option<&PyValue>,
    path: Option<&Path>,
    standard: Option<&PyDict>,
    index_data: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_v1_with(doc, path, standard, index_data, Flavor::Current)
}

pub(crate) fn validate_v1_with(
    doc: &PyValue,
    path: Option<&Path>,
    standard: Option<&PyDict>,
    index_data: Option<&PyValue>,
    flavor: Flavor,
) -> Result<Vec<Finding>, ContractError> {
    let mut sink = FindingSink::new(flavor.label(doc, path, "contract_v1"));
    let Some(doc) = doc.as_dict() else {
        sink.fail("document", "the file does not hold a mapping");
        return Ok(sink.into_findings());
    };

    let version = doc.get_or_none("schema_version");
    if !is_v1_version(version) {
        sink.fail("schema_version", format!("expected smplx.nf.contract.v1, got {}", py_str(version)));
    }
    for section in REQUIRED_SECTIONS {
        if !doc.contains_key(section) {
            sink.fail(section, format!("missing required v1 top-level section: '{section}'"));
        }
    }
    reject_unknown_fields(doc, &mut sink);
    match flavor {
        Flavor::Current => check_schema_ref(doc, path, &mut sink, true),
        Flavor::Legacy => super::parser::legacy_schema_ref_v1(doc, path, &mut sink),
    }

    let empty = PyDict::new();
    let identity = match doc.get("identity").and_then(PyValue::as_dict) {
        Some(i) => i,
        None => {
            sink.fail("identity", "identity section must be a mapping");
            &empty
        }
    };
    for field in IDENTITY_FIELDS {
        if as_text(identity.get_or_none(field)).is_empty() {
            sink.fail("identity", format!("identity.{field} is missing"));
        }
    }
    if let (Some(p), PyValue::Str(cid)) = (path, identity.get_or_none("id")) {
        let stem = path_stem(p);
        if *cid != stem {
            sink.fail("id_filename_mismatch", format!("{cid} does not match {stem}"));
        }
    }
    check_index_status(identity, index_data, &mut sink)?;
    check_verified_claim(doc, identity, &mut sink);

    let purpose = match doc.get("purpose").and_then(PyValue::as_dict) {
        Some(p) => p,
        None => {
            sink.fail("purpose", "purpose section must be a mapping");
            &empty
        }
    };
    for field in PURPOSE_FIELDS {
        if !purpose.get_or_none(field).truthy() {
            sink.fail("purpose", format!("purpose.{field} is missing or empty"));
        }
    }

    let no_routes = PyValue::List(Vec::new());
    let routes = doc.get("terminal_routes").unwrap_or(&no_routes);
    if !routes.truthy() {
        sink.fail("terminals", "terminal_routes needs at least one route");
    }
    let canonical = match standard {
        Some(s) if !s.is_empty() && s.contains_key("canonical_terminals") => {
            py_set(s.get_or_none("canonical_terminals"))?
        }
        _ => canonical_default_set(),
    };
    for route in routes.py_iter()? {
        if route_image(doc, &route, &canonical)?.is_none() {
            sink.fail("unmapped_terminal", format!("{} has no canonical terminal", py_str(&route)));
        }
    }

    let authorized_ok = doc
        .get("authorization")
        .and_then(PyValue::as_dict)
        .is_some_and(|a| py_is(a.get_or_none("certified_implies_authorized"), &PyValue::Bool(false)));
    if !authorized_ok {
        sink.fail("authorization", "certified_implies_authorized must be false");
    }
    Ok(sink.into_findings())
}
