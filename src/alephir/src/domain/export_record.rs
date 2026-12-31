//! export-ir-v2 record contract (pure): the Rust half of the schema contract
//! shared with `omega_engine/alephir/aleph_ir/domain/export_ir_v2.py`
//! (ALEPHIR_REFACTOR_002 F05). Both read the same cases file,
//! `omega_engine/alephir/tests/fixtures/export_ir_v2/schema_contract_cases.json`.
//!
//! AuthorityEffect: None.

use serde_json::{Map, Value};

pub const RECORD_SCHEMA: &str = "export-ir-v2";
const KINDS: &[&str] = &[
    "def",
    "theorem",
    "axiom",
    "opaque",
    "inductive",
    "ctor",
    "recursor",
    "quot",
];
const KIND_STATUSES: &[&str] = &["extracted", "public-stub-unresolved"];
const BODY_STATUSES: &[&str] = &[
    "extracted",
    "omitted-policy",
    "omitted-budget",
    "not-applicable",
    "unavailable",
];
const DEPS_VALUE_STATUSES: &[&str] = &["complete", "not-applicable", "unavailable"];
const SAFETIES: &[&str] = &["safe", "unsafe", "partial"];
const TRANSITIVE_STATUSES: &[&str] = &[
    "collected",
    "incomplete-missing-constants",
    "not-collected-scan-mode",
];

#[derive(Clone, Copy)]
enum Ty {
    Str,
    Bool,
    List,
    ListOrNull,
    Dict,
    DictOrNull,
}

/// Every required v2 field with its JSON type (same table as Python's
/// `V2_FIELD_TYPES` plus `schema_version`).
const FIELDS: &[(&str, Ty)] = &[
    ("schema", Ty::Str),
    ("module", Ty::Str),
    ("source_file", Ty::Str),
    ("name", Ty::Str),
    ("kind", Ty::Str),
    ("kind_status", Ty::Str),
    ("body_status", Ty::Str),
    ("deps_value_status", Ty::Str),
    ("safety", Ty::Str),
    ("is_private_name", Ty::Bool),
    ("is_unsafe", Ty::Bool),
    ("level_params", Ty::List),
    ("type_binders", Ty::List),
    ("body_binders", Ty::List),
    ("deps_type", Ty::List),
    ("deps_body", Ty::List),
    ("deps_value", Ty::List),
    ("deps_rules", Ty::List),
    ("deps_direct", Ty::List),
    ("type_tree", Ty::List),
    ("body_tree", Ty::ListOrNull),
    ("mutual_group", Ty::ListOrNull),
    ("reducibility_hints", Ty::DictOrNull),
    ("axiom_census", Ty::Dict),
    ("attributes", Ty::Dict),
    ("tree_stats", Ty::Dict),
    ("extra", Ty::Dict),
];

fn type_ok(v: &Value, ty: Ty) -> bool {
    match ty {
        Ty::Str => v.is_string(),
        Ty::Bool => v.is_boolean(),
        Ty::List => v.is_array(),
        Ty::ListOrNull => v.is_array() || v.is_null(),
        Ty::Dict => v.is_object(),
        Ty::DictOrNull => v.is_object() || v.is_null(),
    }
}

/// Fields only an export-ir-v2 record carries (same list as Python
/// `V2_ONLY_FIELDS`); on a v0/v1 record they are a contradiction.
const V2_ONLY_FIELDS: &[&str] = &[
    "schema",
    "kind_status",
    "axiom_census",
    "attributes",
    "deps_value_status",
    "is_private_name",
];

fn looks_v2(obj: &Map<String, Value>) -> bool {
    V2_ONLY_FIELDS.iter().any(|f| obj.contains_key(*f))
}

/// Record version; a record without `schema_version` is v1 only when it has
/// no v2 field. Non-integer versions (bool, string, float, null) are refused.
pub fn record_version(obj: &Map<String, Value>) -> Result<i64, String> {
    match obj.get("schema_version") {
        None if looks_v2(obj) => Err("export-ir-v2 shaped record has no schema_version".into()),
        None => Ok(1),
        Some(v) => v
            .as_i64()
            .filter(|_| v.is_i64() || v.is_u64())
            .ok_or_else(|| format!("schema_version is not an integer: {v}")),
    }
}

fn str_in(obj: &Map<String, Value>, field: &str, allowed: &[&str]) -> Result<(), String> {
    let s = obj.get(field).and_then(Value::as_str).unwrap_or("");
    if allowed.contains(&s) {
        Ok(())
    } else {
        Err(format!("unknown {field} {s:?}"))
    }
}

/// Version of the record; refuses unknown versions and v2 records that break
/// the shared contract (fields, types, enums, cross-field rules).
pub fn check_record_schema(obj: &Map<String, Value>) -> Result<i64, String> {
    let version = record_version(obj)?;
    if !(0..=2).contains(&version) {
        return Err(format!("schema_version {version} not supported (0..=2)"));
    }
    if version != 2 {
        if looks_v2(obj) {
            return Err(format!("schema_version {version} contradicts v2 fields"));
        }
        return Ok(version);
    }
    let missing: Vec<&str> = FIELDS
        .iter()
        .map(|(f, _)| *f)
        .filter(|f| !obj.contains_key(*f))
        .collect();
    if !missing.is_empty() {
        return Err(format!("export-ir-v2 record missing {missing:?}"));
    }
    // shared-dag/v1 (phase 10.1B): trees are null and the node table carries
    // the expressions; the table itself is checked by `SharedView::of`.
    let shared = obj.contains_key("expr_encoding") || obj.contains_key("expr_nodes");
    for (f, ty) in FIELDS {
        if shared && matches!(*f, "type_tree" | "body_tree") {
            if !obj[*f].is_null() {
                return Err(format!("shared record: {f} must be null"));
            }
            continue;
        }
        if !type_ok(&obj[*f], *ty) {
            return Err(format!("export-ir-v2 field {f} has wrong type"));
        }
    }
    if shared {
        let view = crate::domain::shared_expr::SharedView::of(obj).map_err(|e| e.refusal().detail)?;
        if view.body_root.is_some() != (obj["body_status"].as_str() == Some("extracted")) {
            return Err("body_root present iff body_status is extracted".into());
        }
    }
    if obj["schema"].as_str() != Some(RECORD_SCHEMA) {
        return Err(format!("schema {} is not {RECORD_SCHEMA}", obj["schema"]));
    }
    str_in(obj, "kind", KINDS)?;
    str_in(obj, "kind_status", KIND_STATUSES)?;
    str_in(obj, "body_status", BODY_STATUSES)?;
    str_in(obj, "deps_value_status", DEPS_VALUE_STATUSES)?;
    str_in(obj, "safety", SAFETIES)?;
    let body_status = obj["body_status"].as_str();
    if !shared && !obj["body_tree"].is_null() != (body_status == Some("extracted")) {
        return Err("body_tree present iff body_status is extracted".into());
    }
    if obj["kind_status"].as_str() == Some("public-stub-unresolved")
        && (obj["kind"].as_str() != Some("axiom") || body_status != Some("unavailable"))
    {
        return Err("public stub must be an axiomInfo with body unavailable".into());
    }
    if obj["is_unsafe"].as_bool() != Some(obj["safety"].as_str() == Some("unsafe")) {
        return Err("is_unsafe disagrees with safety".into());
    }
    let census = obj["axiom_census"].as_object().expect("type checked above");
    let status = census
        .get("transitive_status")
        .and_then(Value::as_str)
        .unwrap_or("");
    if !TRANSITIVE_STATUSES.contains(&status) {
        return Err(format!("unknown transitive_status {status:?}"));
    }
    let axioms = census.get("transitive_axioms");
    match status {
        "collected" => {
            let ok = axioms
                .and_then(Value::as_array)
                .is_some_and(|a| a.iter().all(Value::is_string));
            if !ok {
                return Err("collected census without a list of names".into());
            }
        }
        "not-collected-scan-mode" if axioms.is_some_and(|a| !a.is_null()) => {
            return Err("scan-mode census carries transitive_axioms".into());
        }
        _ => {}
    }
    Ok(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CASES: &str = include_str!(
        "../../../../omega_engine/alephir/tests/fixtures/export_ir_v2/schema_contract_cases.json"
    );

    fn build(doc: &Value, case: &Value) -> Value {
        let mut record = doc["bases"][case["base"].as_str().unwrap()].clone();
        if let Some(set) = case.get("set").and_then(Value::as_object) {
            for (key, value) in set {
                let parts: Vec<&str> = key.split('.').collect();
                let (last, path) = parts.split_last().unwrap();
                let mut target = &mut record;
                for p in path {
                    target = target.get_mut(*p).unwrap();
                }
                let map = target.as_object_mut().unwrap();
                if value.as_str() == Some("__delete__") {
                    map.remove(*last);
                } else {
                    map.insert((*last).to_owned(), value.clone());
                }
            }
        }
        record
    }

    #[test]
    fn shared_schema_contract_cases() {
        let doc: Value = serde_json::from_str(CASES).unwrap();
        let cases = doc["cases"].as_array().unwrap();
        assert!(cases.len() >= 25);
        for case in cases {
            let record = build(&doc, case);
            let got = check_record_schema(record.as_object().unwrap());
            let name = case["name"].as_str().unwrap();
            match case["expect"].as_str().unwrap() {
                "accept" | "accept-rust-only" => assert!(got.is_ok(), "{name}: {got:?}"),
                _ => assert!(got.is_err(), "{name}: accepted"),
            }
        }
    }
}
