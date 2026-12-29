//! The dual-adversary critique tables for the derivation DAG.
//!
//! The Python module `scripts/wdp_adversarial_critiques.py` held two dictionaries of text and
//! exported nothing else. The data now lives in `dag/wdp_adversarial_critiques.json` under the
//! same two names, and this crate loads it and checks its shape. The check is structural: it
//! says nothing about whether a critique is correct.

use serde_json::{Map, Value};
use std::collections::BTreeSet;

/// The data file, relative to the repository root.
pub const DATA_PATH: &str = "dag/wdp_adversarial_critiques.json";

/// Top-level key of the first adversary's table (node id -> seven text fields).
pub const ADV1_KEY: &str = "ADV1_WDP_CRITIQUES";
/// Top-level key of the second adversary's table (node id -> coverage record).
pub const ADV2_KEY: &str = "ADV2_WDP_NODES";

/// The fields of every first-adversary entry, all strings.
pub const ADV1_FIELDS: [&str; 7] = [
    "soundness",
    "prose_vs_code",
    "boundaries_assumptions",
    "missing_unit",
    "missing_integration",
    "missing_e2e",
    "missing_mutation",
];

/// String fields of every second-adversary entry.
pub const ADV2_STRING_FIELDS: [&str; 6] = ["id", "code", "layer", "bucket", "status_detail", "title"];
/// List-of-string fields of every second-adversary entry.
pub const ADV2_LIST_FIELDS: [&str; 4] = [
    "missing_unit_tests",
    "missing_integration_tests",
    "missing_end_to_end_tests",
    "missing_mutation_tests",
];
/// Fields of every `current_coverage` record.
pub const COVERAGE_FIELDS: [&str; 6] = [
    "lean_theorems_count",
    "python_checks",
    "standalone_python_mechanization",
    "meta_validation_only",
    "incoming_edge_count",
    "outgoing_edge_count",
];
const RUST_COVERAGE_FIELDS: [&str; 6] = [
    "lean_theorems_count",
    "rust_checks",
    "rust_modules",
    "meta_validation_only",
    "incoming_edge_count",
    "outgoing_edge_count",
];
/// The second-adversary fields that copy a DAG node field of the same name.
pub const ADV2_DAG_COPIED_FIELDS: [&str; 5] = ["code", "layer", "bucket", "status_detail", "title"];

/// Single words the catalog generator's claim-hygiene pattern rejects (matched whole, any case).
pub const FORBIDDEN_WORDS: [&str; 25] = [
    "metaphysics", "ontology", "philosophy", "philosophical", "proves", "prove", "proved",
    "proving", "guarantees", "fundamentally", "impossible", "universal", "flawless", "perfectly",
    "clearly", "obviously", "simply", "merely", "weaponized", "gpt", "gemini", "claude", "chatgpt",
    "openai", "anthropic",
];
/// Two-word phrases of that pattern (the words separated by whitespace only).
pub const FORBIDDEN_PAIRS: [(&str, &str); 2] = [("mathematically", "verifies"), ("true", "intelligence")];

/// Both tables as read from the data file.
#[derive(Debug, Clone)]
pub struct Critiques {
    pub adv1: Map<String, Value>,
    pub adv2: Map<String, Value>,
}

/// Split the parsed data file into its two tables.
pub fn from_value(v: &Value) -> Result<Critiques, String> {
    let top = v.as_object().ok_or("top level is not an object")?;
    let keys: BTreeSet<&str> = top.keys().map(String::as_str).collect();
    if keys != BTreeSet::from([ADV1_KEY, ADV2_KEY]) {
        return Err(format!("top-level keys are {keys:?}, expected {ADV1_KEY} and {ADV2_KEY}"));
    }
    let table = |k: &str| top[k].as_object().cloned().ok_or(format!("{k} is not an object"));
    Ok(Critiques { adv1: table(ADV1_KEY)?, adv2: table(ADV2_KEY)? })
}

/// Load both tables from `dag/wdp_adversarial_critiques.json`.
pub fn load() -> Result<Critiques, String> {
    from_value(&codex_check_common::read_json(DATA_PATH)?)
}

fn exact_keys(obj: &Map<String, Value>, want: &[&str]) -> bool {
    let have: BTreeSet<&str> = obj.keys().map(String::as_str).collect();
    let want: BTreeSet<&str> = want.iter().copied().collect();
    have == want
}

fn is_string_list(v: &Value) -> bool {
    v.as_array().is_some_and(|a| a.iter().all(Value::is_string))
}

fn is_nonempty_string(v: Option<&Value>) -> bool {
    v.and_then(Value::as_str).is_some_and(|s| !s.trim().is_empty())
}

/// Shape errors of the two tables, one line each; empty when the shape is as documented.
///
/// Checked: both tables have the same ids; every first-adversary entry has exactly the seven
/// string fields, each non-empty; every second-adversary entry has its ten fields plus
/// `current_coverage` and optional non-empty `review_provenance`, with an `id` equal to its key.
pub fn shape_errors(c: &Critiques) -> Vec<String> {
    let mut errs = Vec::new();
    for id in c.adv1.keys().filter(|k| !c.adv2.contains_key(*k)) {
        errs.push(format!("{id}: in {ADV1_KEY} but not in {ADV2_KEY}"));
    }
    for id in c.adv2.keys().filter(|k| !c.adv1.contains_key(*k)) {
        errs.push(format!("{id}: in {ADV2_KEY} but not in {ADV1_KEY}"));
    }
    for (id, entry) in &c.adv1 {
        let Some(obj) = entry.as_object() else {
            errs.push(format!("{id}: {ADV1_KEY} entry is not an object"));
            continue;
        };
        if !exact_keys(obj, &ADV1_FIELDS) {
            errs.push(format!("{id}: {ADV1_KEY} entry does not have exactly the seven fields"));
        }
        for f in ADV1_FIELDS {
            if !is_nonempty_string(obj.get(f)) {
                errs.push(format!("{id}: {ADV1_KEY}.{f} is not a non-empty string"));
            }
        }
    }
    let mut adv2_fields: Vec<&str> = ADV2_STRING_FIELDS.to_vec();
    adv2_fields.extend(ADV2_LIST_FIELDS);
    adv2_fields.push("current_coverage");
    for (id, entry) in &c.adv2 {
        let Some(obj) = entry.as_object() else {
            errs.push(format!("{id}: {ADV2_KEY} entry is not an object"));
            continue;
        };
        let allowed = if obj.contains_key("review_provenance") {
            obj.len() == adv2_fields.len() + 1
                && adv2_fields.iter().all(|field| obj.contains_key(*field))
                && is_nonempty_string(obj.get("review_provenance"))
        } else {
            exact_keys(obj, &adv2_fields)
        };
        if !allowed {
            errs.push(format!("{id}: {ADV2_KEY} entry has invalid fields or review provenance"));
        }
        for f in ADV2_STRING_FIELDS {
            if !is_nonempty_string(obj.get(f)) {
                errs.push(format!("{id}: {ADV2_KEY}.{f} is not a non-empty string"));
            }
        }
        if obj.get("id").and_then(Value::as_str) != Some(id.as_str()) {
            errs.push(format!("{id}: {ADV2_KEY}.id differs from its key"));
        }
        for f in ADV2_LIST_FIELDS {
            if !obj.get(f).is_some_and(is_string_list) {
                errs.push(format!("{id}: {ADV2_KEY}.{f} is not a list of strings"));
            }
        }
        let cov_ok = obj.get("current_coverage").and_then(Value::as_object).is_some_and(|cov| {
            let legacy = exact_keys(cov, &COVERAGE_FIELDS)
                || (cov.len() == COVERAGE_FIELDS.len() + 1
                    && COVERAGE_FIELDS.iter().all(|key| cov.contains_key(*key))
                    && cov.get("rust_checks").is_some_and(is_string_list));
            let legacy = legacy && is_string_list(&cov["python_checks"]) && cov["standalone_python_mechanization"].is_boolean();
            let rust = exact_keys(cov, &RUST_COVERAGE_FIELDS)
                && is_string_list(&cov["rust_checks"]) && is_string_list(&cov["rust_modules"]);
            (legacy || rust)
                && cov["lean_theorems_count"].is_u64()
                && cov["meta_validation_only"].is_boolean()
                && cov["incoming_edge_count"].is_u64()
                && cov["outgoing_edge_count"].is_u64()
        });
        if !cov_ok {
            errs.push(format!("{id}: {ADV2_KEY}.current_coverage has the wrong fields or types"));
        }
    }
    errs
}

/// Ids in either table that are not node ids of the given DAG.
pub fn ids_not_in_dag(c: &Critiques, dag: &Value) -> Vec<String> {
    let ids: BTreeSet<&str> =
        codex_check_common::dag_nodes(dag).iter().filter_map(|n| n["id"].as_str()).collect();
    let mine: BTreeSet<&String> = c.adv1.keys().chain(c.adv2.keys()).collect();
    mine.into_iter().filter(|k| !ids.contains(k.as_str())).cloned().collect()
}

/// DAG node ids that have no entry in the first-adversary table, in DAG order.
pub fn dag_ids_without_critique(c: &Critiques, dag: &Value) -> Vec<String> {
    codex_check_common::dag_nodes(dag)
        .iter()
        .filter_map(|n| n["id"].as_str())
        .filter(|id| !c.adv1.contains_key(*id))
        .map(str::to_string)
        .collect()
}

/// `(id, field)` pairs where a second-adversary entry's copy of a DAG field differs from the DAG.
/// The table is a snapshot taken when each node was registered, so drift is reported, not an error.
pub fn dag_field_drift(c: &Critiques, dag: &Value) -> Vec<(String, &'static str)> {
    let mut out = Vec::new();
    for node in codex_check_common::dag_nodes(dag) {
        let Some(id) = node["id"].as_str() else { continue };
        let Some(entry) = c.adv2.get(id) else { continue };
        for f in ADV2_DAG_COPIED_FIELDS {
            if entry[f] != node[f] {
                out.push((id.to_string(), f));
            }
        }
    }
    out
}

/// The forbidden words and phrases found in one string, lower-cased, in order of appearance.
///
/// This follows the pattern in the test-gap catalog generator: a whole-word match of any single
/// word, or one of the two phrases with only whitespace between its words. A word is a run of
/// alphanumeric characters and underscores.
pub fn forbidden_in(text: &str) -> Vec<String> {
    let lower = text.to_lowercase();
    // Each word with a flag: the text between it and the previous word is whitespace only.
    let mut words: Vec<(&str, bool)> = Vec::new();
    let mut start: Option<usize> = None;
    let mut gap_start = 0;
    let ends = lower.char_indices().map(|(i, ch)| (i, Some(ch))).chain([(lower.len(), None)]);
    for (i, ch) in ends {
        let is_word = ch.is_some_and(|ch| ch.is_alphanumeric() || ch == '_');
        match (is_word, start) {
            (true, None) => start = Some(i),
            (false, Some(s)) => {
                let gap = &lower[gap_start..s];
                words.push((&lower[s..i], !gap.is_empty() && gap.chars().all(char::is_whitespace)));
                start = None;
                gap_start = i;
            }
            _ => {}
        }
    }
    let mut hits = Vec::new();
    for (i, (w, _)) in words.iter().enumerate() {
        if FORBIDDEN_WORDS.contains(w) {
            hits.push(w.to_string());
        }
        if let Some((next, ws_only)) = words.get(i + 1) {
            if *ws_only && FORBIDDEN_PAIRS.contains(&(*w, *next)) {
                hits.push(format!("{w} {next}"));
            }
        }
    }
    hits
}

fn collect_strings<'a>(v: &'a Value, out: &mut Vec<&'a str>) {
    match v {
        Value::String(s) => out.push(s),
        Value::Array(a) => a.iter().for_each(|x| collect_strings(x, out)),
        Value::Object(o) => o.values().for_each(|x| collect_strings(x, out)),
        _ => {}
    }
}

/// `(id, hit)` for every forbidden word or phrase in any string value of either table.
pub fn forbidden_hits(c: &Critiques) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for table in [&c.adv1, &c.adv2] {
        for (id, entry) in table {
            let mut strings = Vec::new();
            collect_strings(entry, &mut strings);
            for s in strings {
                out.extend(forbidden_in(s).into_iter().map(|h| (id.clone(), h)));
            }
        }
    }
    out
}

/// The `python_checks` paths named in the second-adversary table that are not files in the repo.
pub fn missing_check_paths(c: &Critiques) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for entry in c.adv2.values() {
        for p in entry["current_coverage"]["python_checks"].as_array().into_iter().flatten() {
            if let Some(p) = p.as_str() {
                if !codex_check_common::repo_path(p).is_file() {
                    out.insert(p.to_string());
                }
            }
        }
    }
    out
}
