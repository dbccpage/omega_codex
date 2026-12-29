//! Contract validation, contract models and the domain index against Python.
//!
//! Every JSON file under `contracts_json_dir()` goes through
//! `validate_contract_dict` and `NormalFormContract::from_value`. A set of
//! mutations of one real contract, receipt cases and index mutations
//! (`CASES`) were run through the Python source with `python3 -I`, and the
//! outputs were pinned in `PINNED_FILES` and `PINNED_CASES`. Model failures
//! are compared by their top-level field, because Pydantic error text is not
//! reproduced.

use std::path::Path;

use normal_forms::contracts_json_dir;
use normal_forms::domain::contract_validation::validate_contract_dict;
use normal_forms::domain::contracts::{NormalFormContract, NormalFormVerificationReceipt, ProofObligation, ProofObligationEntry};
use normal_forms::domain::nf_domain_index::{NfDomainIndex, NfFamily, NfIndexEntry, DOMAIN_CONTRACT_IDS};
use normal_forms::domain::{is_tbnf_token_string, DomainError};
use serde_json::{json, Map, Value};

fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, root, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("json") {
            out.push(p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/"));
        }
    }
}

fn defects_json(r: Result<Vec<normal_forms::domain::contract_validation::ContractDefect>, DomainError>) -> Value {
    match r {
        Ok(ds) => json!(ds.iter().map(|d| [d.field.clone(), d.message.clone()]).collect::<Vec<_>>()),
        Err(e) => json!({"err": e.class_name()}),
    }
}

fn top_field(loc: &str) -> String {
    loc.split('.').next().unwrap_or("").to_string()
}

fn model_json(v: &Value) -> Value {
    match NormalFormContract::from_value(v) {
        Ok(m) => json!({"ok": [m.proof_obligations.len(), m.identity.alias_of]}),
        Err(e) => json!({"fail": top_field(&e.loc)}),
    }
}

fn pinned_model(v: &Value) -> Value {
    match v.get("fail") {
        Some(f) => json!({"fail": f[0][0]}),
        None => v.clone(),
    }
}

fn apply(doc: &Value, muts: &Value) -> Value {
    let mut doc = doc.clone();
    for m in muts.as_array().unwrap() {
        let (path, val) = (m[0].as_array().unwrap(), &m[1]);
        let copy = val.as_str().and_then(|s| s.strip_prefix("__COPY0__")).map(|k| doc["contracts"][0][k].clone());
        let mut cur = &mut doc;
        for k in &path[..path.len() - 1] {
            cur = match k {
                Value::String(s) => &mut cur[s.as_str()],
                _ => &mut cur[k.as_u64().unwrap() as usize],
            };
        }
        let last = &path[path.len() - 1];
        match (val.as_str(), cur, last) {
            (Some("__DEL__"), Value::Array(a), Value::Number(n)) => {
                a.remove(n.as_u64().unwrap() as usize);
            }
            (Some("__DEL__"), Value::Object(o), Value::String(s)) => {
                o.remove(s);
            }
            (_, Value::Object(o), Value::String(s)) => {
                o.insert(s.clone(), copy.clone().unwrap_or_else(|| val.clone()));
            }
            (_, Value::Array(a), Value::Number(n)) => a[n.as_u64().unwrap() as usize] = copy.clone().unwrap_or_else(|| val.clone()),
            other => panic!("bad mutation {other:?}"),
        }
    }
    doc
}

#[test]
fn every_contract_file_matches_python() {
    let root = contracts_json_dir();
    let want: Map<String, Value> = serde_json::from_str(PINNED_FILES).unwrap();
    let mut files = Vec::new();
    walk(&root, &root, &mut files);
    assert_eq!(files, want.keys().cloned().collect::<Vec<_>>());
    let mut models_ok = 0;
    for rel in &files {
        let data: Value = serde_json::from_str(&std::fs::read_to_string(root.join(rel)).unwrap()).unwrap();
        let stem = Path::new(rel).file_stem().and_then(|s| s.to_str());
        assert_eq!(defects_json(validate_contract_dict(&data, stem)), want[rel]["defects"], "{rel}");
        let ok = NormalFormContract::from_value(&data).is_ok();
        assert_eq!(json!(ok), want[rel]["model"], "{rel}: {:?}", NormalFormContract::from_value(&data).err());
        models_ok += usize::from(ok);
    }
    assert_eq!(models_ok, 113);
}

#[test]
fn contract_mutations_match_python() {
    let cases: Value = serde_json::from_str(CASES).unwrap();
    let want: Value = serde_json::from_str(PINNED_CASES).unwrap();
    let base: Value = serde_json::from_str(
        &std::fs::read_to_string(contracts_json_dir().join(cases["base"].as_str().unwrap())).unwrap(),
    )
    .unwrap();
    let muts = cases["mutations"].as_array().unwrap();
    assert_eq!(muts.len(), want["mutations"].as_object().unwrap().len());
    for m in muts {
        let name = m[0].as_str().unwrap();
        let doc = apply(&base, &m[1]);
        let w = &want["mutations"][name];
        assert_eq!(defects_json(validate_contract_dict(&doc, Some("x"))), w["defects"], "{name}");
        assert_eq!(model_json(&doc), pinned_model(&w["model"]), "{name}");
    }
}

#[test]
fn receipts_match_python() {
    let cases: Value = serde_json::from_str(CASES).unwrap();
    let want: Value = serde_json::from_str(PINNED_CASES).unwrap();
    for r in cases["receipts"].as_array().unwrap() {
        let name = r[0].as_str().unwrap();
        let got = match NormalFormVerificationReceipt::from_value(&r[1]) {
            Ok(m) => json!({"ok": [m.chase_steps_count, m.defects_remaining, m.is_confluent, m.authority_effect]}),
            Err(_) => json!({"fail": true}),
        };
        assert_eq!(got, want["receipts"][name], "{name}");
    }
}

#[test]
fn domain_index_matches_python() {
    let cases: Value = serde_json::from_str(CASES).unwrap();
    let want: Value = serde_json::from_str(PINNED_CASES).unwrap();
    let idx_path = contracts_json_dir().join("nf_domain_index.json");
    let idx: Value = serde_json::from_str(&std::fs::read_to_string(&idx_path).unwrap()).unwrap();
    let mut all = vec![json!(["base", []])];
    all.extend(cases["index_mutations"].as_array().unwrap().iter().cloned());
    for m in &all {
        let name = m[0].as_str().unwrap();
        let got = match NfDomainIndex::from_value(&apply(&idx, &m[1])) {
            Ok(i) => json!({"ok": i.contracts.len()}),
            Err(_) => json!({"fail": true}),
        };
        assert_eq!(got, want["index"][name], "{name}");
    }
    let loaded = NfDomainIndex::load().unwrap();
    assert_eq!(loaded, NfDomainIndex::from_json_file(&idx_path).unwrap());
    let mut ids: Vec<&str> = loaded.contracts.iter().map(|c| c.nf_id.as_str()).collect();
    ids.sort();
    let mut canon = DOMAIN_CONTRACT_IDS.to_vec();
    canon.sort();
    assert_eq!(ids, canon);
    assert!(loaded.contracts.iter().all(|c| !c.qualifies_as_true_normal_form && c.authority_effect == "None"));
    // The copy beside the domain contracts lacks one canonical entry, as in Python.
    let partial = NfDomainIndex::from_json_file(&contracts_json_dir().join("domain/nf_domain_index.json")).unwrap_err();
    assert!(partial.msg.contains("complete canonical contract set"), "{partial}");
    assert!(NfDomainIndex::from_json_file(Path::new("/nonexistent/x.json")).unwrap_err().msg.starts_with("cannot read"));
    // Error locations name the row and field.
    let e = NfIndexEntry::from_value(&json!({"nf_id": "bad"}), "contracts.3").unwrap_err();
    assert_eq!((e.loc.as_str(), e.to_string().starts_with("contracts.3.nf_id: ")), ("contracts.3.nf_id", true));
    for f in NfFamily::ALL {
        assert_eq!(NfFamily::parse(f.as_str()), Some(f));
    }
    assert_eq!(NfFamily::parse("Coda"), None);
}

#[test]
fn proof_obligations_and_tbnf_tokens() {
    let p = ProofObligation::from_value(&json!({"id": "p1", "status": "open", "section": "s"}), "").unwrap();
    assert_eq!((p.key.as_str(), p.status.as_str(), p.section.as_str()), ("p1", "open", "s"));
    let d = ProofObligation::from_value(&json!({"id": "p1"}), "x").unwrap();
    assert_eq!((d.status.as_str(), d.r#ref.as_str(), d.section.as_str()), ("upstream_theorem", "", ""));
    assert_eq!(ProofObligation::from_value(&json!({"status": "x"}), "po").unwrap_err().loc, "po.id");
    assert_eq!(ProofObligation::from_value(&json!({"id": "p", "more": 1}), "po").unwrap_err().loc, "po.more");
    assert!(ProofObligation::from_value(&json!({"id": ""}), "po").is_err());
    let cases: Value = serde_json::from_str(CASES).unwrap();
    let base: Value = serde_json::from_str(
        &std::fs::read_to_string(contracts_json_dir().join(cases["base"].as_str().unwrap())).unwrap(),
    )
    .unwrap();
    let typed = cases["mutations"].as_array().unwrap().iter().find(|m| m[0] == "po_typed").unwrap();
    let c = NormalFormContract::from_value(&apply(&base, &typed[1])).unwrap();
    assert!(matches!(&c.proof_obligations[0], ProofObligationEntry::Typed(p) if p.key == "p1"));
    assert!(matches!(&c.proof_obligations[1], ProofObligationEntry::Text(t) if t == "plain text"));
    assert!(matches!(&c.proof_obligations[2], ProofObligationEntry::Typed(p) if p.status == "upstream_theorem"));
    let mut loose = base.clone();
    loose["proof_obligations"] = json!([{"id": "p", "more": 1}]);
    let c = NormalFormContract::from_value(&loose).unwrap();
    assert!(matches!(&c.proof_obligations[0], ProofObligationEntry::Mapping(m) if m.len() == 2));
    assert!(is_tbnf_token_string("<ab09>"));
    assert!(is_tbnf_token_string(""));
    assert!(!is_tbnf_token_string("A"));
    assert!(!is_tbnf_token_string("a b"));
    assert!(!is_tbnf_token_string("é"));
    assert_eq!(validate_contract_dict(&json!([1]), None).unwrap_err().class_name(), "TypeError");
}

const CASES: &str = r##"
{
 "base": "nf.change.bqnf.json",
 "mutations": [
  ["bad_schema", [[["schema_version"], "smplx.nf.contract.v9"]]],
  ["schema_int", [[["schema_version"], 3]]],
  ["kind_bad", [[["contract_kind"], "weird"]]],
  ["kind_list", [[["contract_kind"], ["a"]]]],
  ["ident_str", [[["identity"], "x"]]],
  ["ident_missing", [[["identity", "version"], "__DEL__"], [["identity", "status"], "__DEL__"]]],
  ["status_bad", [[["identity", "status"], "retired"]]],
  ["family_dict", [[["identity", "family"], {"a": 1}]]],
  ["family_none", [[["identity", "family"], null]]],
  ["classif_list", [[["classification"], [1]]]],
  ["classif_bad", [[["classification", "hierarchy_level"], "x"], [["classification", "subject_kind"], []], [["classification", "data_posture"], 5], [["classification", "mathematical_posture"], "__DEL__"]]],
  ["purpose_none", [[["purpose"], null]]],
  ["purpose_missing", [[["purpose", "non_claims"], "__DEL__"], [["purpose", "erased_structure"], "__DEL__"]]],
  ["purpose_nonclaims_str", [[["purpose", "non_claims"], "nothing"]]],
  ["routes_empty", [[["terminal_routes"], []], [["declarations_required"], {}], [["evidence_required"], "x"]]],
  ["route_unmapped", [[["terminal_routes"], ["Preserve", "Mystery", 7]], [["terminal_route_map"], {"Other": "x"}]]],
  ["route_list", [[["terminal_routes"], [["a"]]], [["terminal_route_map"], {"Other": "x"}]]],
  ["route_nomap", [[["terminal_routes"], ["Mystery"]], [["terminal_route_map"], "__DEL__"], [["canonical_terminal_map"], "__DEL__"]]],
  ["route_canon", [[["terminal_routes"], ["Mystery"]], [["terminal_route_map"], "__DEL__"], [["canonical_terminal_map"], {"Mystery": "Refuse"}]]],
  ["cert_bad", [[["certification", "certificate_required"], "yes"], [["certification", "verifier_required"], "__DEL__"]]],
  ["cert_list", [[["certification"], []]]],
  ["auth_bad", [[["authorization", "authorized_by"], "root"], [["authorization", "certified_implies_authorized"], 0]]],
  ["auth_missing_flag", [[["authorization", "certified_implies_authorized"], "__DEL__"]]],
  ["auth_str", [[["authorization"], "none"]]],
  ["missing_top", [[["certification"], "__DEL__"], [["purpose"], "__DEL__"]]],
  ["extra_key", [[["surprise"], {"x": 1}]]],
  ["po_typed", [[["proof_obligations"], [{"id": "p1", "status": "open", "section": "s"}, "plain text", {"id": "p2"}]]]],
  ["po_bad", [[["proof_obligations"], [5]]]],
  ["decl_int", [[["declarations_required"], ["a", 3]]]],
  ["ident_alias", [[["identity", "alias_of"], "nf.x.y"], [["identity", "deprecation_note"], 4]]],
  ["refs_bad", [[["references"], "x"]]],
  ["schema_ref_int", [[["schema_ref"], 1]]]
 ],
 "receipts": [
  ["ok", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": false, "chase_steps_count": 3, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["str_int", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": "3", "terminal_route": "Preserve", "defects_remaining": 0}],
  ["float_int", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": 2.0, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["bool_int", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": true, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["frac_int", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": 2.5, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["int_bool", {"normal_form_id": "nf.a.b", "is_confluent": 1, "is_in_normal_form": true, "chase_steps_count": 2, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["missing", {"normal_form_id": "nf.a.b", "is_confluent": true}],
  ["authority", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": 2, "terminal_route": "Preserve", "defects_remaining": 0, "authority_effect": "Grant"}],
  ["authority_none", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": 2, "terminal_route": "Preserve", "defects_remaining": 0, "authority_effect": "None"}],
  ["str_id_int", {"normal_form_id": 5, "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": 2, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["neg", {"normal_form_id": "nf.a.b", "is_confluent": true, "is_in_normal_form": true, "chase_steps_count": -1, "terminal_route": "Preserve", "defects_remaining": 0}],
  ["notdict", [1]]
 ],
 "index_mutations": [
  ["qualifies", [[["contracts", 0, "qualifies_as_true_normal_form"], true]]],
  ["bad_pattern", [[["contracts", 0, "nf_id"], "nf.A.b"]]],
  ["extra", [[["contracts", 0, "extra"], 1]]],
  ["extra_top", [[["extra"], 1]]],
  ["dup_short", [[["contracts", 1, "short_name"], "__COPY0__short_name"]]],
  ["dup_id", [[["contracts", 1, "nf_id"], "__COPY0__nf_id"]]],
  ["family", [[["contracts", 0, "family"], "nope"]]],
  ["authority", [[["contracts", 0, "authority_effect"], "Some"]]],
  ["authority_missing", [[["contracts", 0, "authority_effect"], "__DEL__"], [["authority_effect"], "__DEL__"]]],
  ["empty_name", [[["contracts", 0, "name"], ""]]],
  ["category", [[["contracts", 0, "form_category"], "Normal Form"]]],
  ["qual_int", [[["contracts", 0, "qualifies_as_true_normal_form"], 0]]],
  ["drop_row", [[["contracts", 0], "__DEL__"]]],
  ["contracts_dict", [[["contracts"], {}]]]
 ]
}
"##;

const PINNED_FILES: &str = r##"
{
"MANIFEST.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"_golden_nfs/naming_rule.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"_golden_nfs/normal_form_contract_schema.json": {
"defects": [
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"_golden_nfs/normal_form_definitions.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"_golden_nfs/standard.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"bqnf/bqnf_fsign_contract.json": {
"defects": [],
"model": true
},
"domain/nf_domain_index.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"index.json": {
"defects": [
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"nf.ai.ascnf.json": {
"defects": [],
"model": true
},
"nf.bridge.wir_relvar.json": {
"defects": [],
"model": true
},
"nf.change.bqnf.json": {
"defects": [],
"model": true
},
"nf.change.bqnf_fermion_sign.json": {
"defects": [],
"model": true
},
"nf.change.rational_quotient.json": {
"defects": [],
"model": true
},
"nf.change.sign_switching.json": {
"defects": [],
"model": true
},
"nf.classical.0nf.json": {
"defects": [],
"model": true
},
"nf.classical.1nf.json": {
"defects": [],
"model": true
},
"nf.classical.2nf.json": {
"defects": [],
"model": true
},
"nf.classical.3nf.json": {
"defects": [],
"model": true
},
"nf.classical.4nf.json": {
"defects": [],
"model": true
},
"nf.classical.5nf.json": {
"defects": [],
"model": true
},
"nf.classical.6nf.json": {
"defects": [],
"model": true
},
"nf.classical.bcnf.json": {
"defects": [],
"model": true
},
"nf.classical.dknf.json": {
"defects": [],
"model": true
},
"nf.classical.eknf.json": {
"defects": [],
"model": true
},
"nf.classical.etnf.json": {
"defects": [],
"model": true
},
"nf.classical.nf2.json": {
"defects": [],
"model": true
},
"nf.classical.rfnf.json": {
"defects": [],
"model": true
},
"nf.classical.sknf.json": {
"defects": [],
"model": true
},
"nf.cochain.dhnf.json": {
"defects": [],
"model": true
},
"nf.coda.eqnf.json": {
"defects": [],
"model": true
},
"nf.coda.gbqnf.json": {
"defects": [],
"model": true
},
"nf.coda.mur_transport.json": {
"defects": [],
"model": true
},
"nf.coda.tsnf.json": {
"defects": [],
"model": true
},
"nf.cohomology.acnf.json": {
"defects": [],
"model": true
},
"nf.compilation.cpnf.json": {
"defects": [],
"model": true
},
"nf.ddc.context_boundary.json": {
"defects": [],
"model": true
},
"nf.ddc.dual_witness.json": {
"defects": [],
"model": true
},
"nf.ddc.hodge_canonical.json": {
"defects": [],
"model": true
},
"nf.ddc.lift_ledger.json": {
"defects": [],
"model": true
},
"nf.ddc.loss_ledger.json": {
"defects": [],
"model": true
},
"nf.ddc.refusal_receipt.json": {
"defects": [],
"model": true
},
"nf.ddc.terminal_partition.json": {
"defects": [],
"model": true
},
"nf.ddc.trace_merkle.json": {
"defects": [],
"model": true
},
"nf.derivation.aonf.json": {
"defects": [],
"model": true
},
"nf.derivation.apnf.json": {
"defects": [],
"model": true
},
"nf.derivation.ignf.json": {
"defects": [],
"model": true
},
"nf.derivation.irnf.json": {
"defects": [],
"model": true
},
"nf.derivation.lsnf.json": {
"defects": [],
"model": true
},
"nf.derivation.obnf.json": {
"defects": [],
"model": true
},
"nf.derivation.pdnf.json": {
"defects": [],
"model": true
},
"nf.derivation.rpnf.json": {
"defects": [],
"model": true
},
"nf.derivation.scnf.json": {
"defects": [],
"model": true
},
"nf.derivation.sernf.json": {
"defects": [],
"model": true
},
"nf.epistemic.authority.json": {
"defects": [],
"model": true
},
"nf.epistemic.cnf.json": {
"defects": [],
"model": true
},
"nf.epistemic.efnf.json": {
"defects": [],
"model": true
},
"nf.epistemic.enf.json": {
"defects": [],
"model": true
},
"nf.epistemic.freshness.json": {
"defects": [],
"model": true
},
"nf.epistemic.location.json": {
"defects": [],
"model": true
},
"nf.epistemic.nar_nf.json": {
"defects": [],
"model": true
},
"nf.epistemic.observer.json": {
"defects": [],
"model": true
},
"nf.epistemic.odnf.json": {
"defects": [],
"model": true
},
"nf.epistemic.onf.json": {
"defects": [],
"model": true
},
"nf.epistemic.pvnf.json": {
"defects": [],
"model": true
},
"nf.epistemic.replica.json": {
"defects": [],
"model": true
},
"nf.epistemic.snnf.json": {
"defects": [],
"model": true
},
"nf.epistemic.state.json": {
"defects": [],
"model": true
},
"nf.evidence.cdc.json": {
"defects": [],
"model": true
},
"nf.evidence.certificate.json": {
"defects": [],
"model": true
},
"nf.evidence.ddanf.json": {
"defects": [],
"model": true
},
"nf.evidence.loss_ledger.json": {
"defects": [],
"model": true
},
"nf.evidence.provenance.json": {
"defects": [],
"model": true
},
"nf.experimental.7nf.json": {
"defects": [],
"model": true
},
"nf.experimental.bell_contextuality.json": {
"defects": [],
"model": true
},
"nf.experimental.gauge.json": {
"defects": [],
"model": true
},
"nf.experimental.qm_classical.json": {
"defects": [],
"model": true
},
"nf.experimental.quantum_observer_ontology.json": {
"defects": [],
"model": true
},
"nf.fsp.bssnf.json": {
"defects": [],
"model": true
},
"nf.fsp.micnf.json": {
"defects": [],
"model": true
},
"nf.logic.qanf.json": {
"defects": [],
"model": true
},
"nf.motion.flow_control.json": {
"defects": [],
"model": true
},
"nf.motion.horizon_emission.json": {
"defects": [],
"model": true
},
"nf.motion.locality_lrb.json": {
"defects": [],
"model": true
},
"nf.mssn.bqnf.json": {
"defects": [],
"model": true
},
"nf.mssn.mssnf.json": {
"defects": [],
"model": true
},
"nf.ontology.ainf.json": {
"defects": [],
"model": true
},
"nf.operational.schema-totality.json": {
"defects": [],
"model": true
},
"nf.pfp.pfnf.json": {
"defects": [],
"model": true
},
"nf.physics.bianchi_regge.json": {
"defects": [],
"model": true
},
"nf.physics.bqnf_fsign.json": {
"defects": [],
"model": true
},
"nf.physics.bqnf_regge.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_fermion_sign.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_kd_doubling.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_matter_coupling.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_overlap_fermions.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_spectral_dimension.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_susy_witten.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_topological_charge.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_wick_mc.json": {
"defects": [],
"model": true
},
"nf.physics.cdt_zolotarev_overlap.json": {
"defects": [],
"model": true
},
"nf.physics.dfnf.json": {
"defects": [],
"model": true
},
"nf.physics.l1_constraint_closure.json": {
"defects": [],
"model": true
},
"nf.physics.lorentzian_cdt.json": {
"defects": [],
"model": true
},
"nf.physics.pachner_lp_scaling.json": {
"defects": [],
"model": true
},
"nf.physics.pwnf.json": {
"defects": [],
"model": true
},
"nf.physics.rcnf.json": {
"defects": [],
"model": true
},
"nf.physics.rpcnf.json": {
"defects": [],
"model": true
},
"nf.physics.schlafli_nf.json": {
"defects": [],
"model": true
},
"nf.physics.wdwnf.json": {
"defects": [],
"model": true
},
"nf.query.spja.json": {
"defects": [],
"model": true
},
"nf.recursion.asrf.json": {
"defects": [],
"model": true
},
"nf.relativistic.lightcone.json": {
"defects": [],
"model": true
},
"nf.relativistic.time_sync.json": {
"defects": [],
"model": true
},
"nf.representation.dbcnf.json": {
"defects": [],
"model": true
},
"nf.representation.gnf.json": {
"defects": [],
"model": true
},
"nf.representation.tbnf.json": {
"defects": [],
"model": true
},
"nf.runtime.mtnf.json": {
"defects": [],
"model": true
},
"nf.runtime.zfnf.json": {
"defects": [],
"model": true
},
"nf.security.efnf.json": {
"defects": [],
"model": true
},
"nf.wdp.wdnf.json": {
"defects": [],
"model": true
},
"nf_domain_index.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"contract_kind",
"Missing required top-level section: 'contract_kind'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
},
"packaged_demo_catalog.json": {
"defects": [
[
"schema_version",
"Missing required top-level section: 'schema_version'"
],
[
"identity",
"Missing required top-level section: 'identity'"
],
[
"classification",
"Missing required top-level section: 'classification'"
],
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"declarations_required",
"Missing required top-level section: 'declarations_required'"
],
[
"evidence_required",
"Missing required top-level section: 'evidence_required'"
],
[
"validation_criteria",
"Missing required top-level section: 'validation_criteria'"
],
[
"terminal_routes",
"Missing required top-level section: 'terminal_routes'"
],
[
"certification",
"Missing required top-level section: 'certification'"
],
[
"authorization",
"Missing required top-level section: 'authorization'"
]
],
"model": false
}
}
"##;

const PINNED_CASES: &str = r##"
{
"index": {
"authority": {
"fail": true
},
"authority_missing": {
"ok": 10
},
"bad_pattern": {
"fail": true
},
"base": {
"ok": 10
},
"category": {
"fail": true
},
"contracts_dict": {
"fail": true
},
"drop_row": {
"fail": true
},
"dup_id": {
"fail": true
},
"dup_short": {
"fail": true
},
"empty_name": {
"fail": true
},
"extra": {
"fail": true
},
"extra_top": {
"fail": true
},
"family": {
"fail": true
},
"qual_int": {
"fail": true
},
"qualifies": {
"fail": true
}
},
"mutations": {
"auth_bad": {
"defects": [
[
"authorization.authorized_by",
"authorized_by must be null (AuthorityEffect: None), got 'root'"
],
[
"authorization.certified_implies_authorized",
"certified_implies_authorized must be explicitly false"
]
],
"model": {
"ok": [
2,
null
]
}
},
"auth_missing_flag": {
"defects": [
[
"authorization.certified_implies_authorized",
"certified_implies_authorized must be explicitly false"
]
],
"model": {
"ok": [
2,
null
]
}
},
"auth_str": {
"defects": [
[
"authorization",
"authorization section must be a mapping"
]
],
"model": {
"fail": [
[
"authorization"
]
]
}
},
"bad_schema": {
"defects": [
[
"schema_version",
"Unsupported schema_version: 'smplx.nf.contract.v9'"
]
],
"model": {
"ok": [
2,
null
]
}
},
"cert_bad": {
"defects": [
[
"certification.certificate_required",
"certificate_required must be a boolean"
],
[
"certification.verifier_required",
"verifier_required must be a boolean"
]
],
"model": {
"ok": [
2,
null
]
}
},
"cert_list": {
"defects": [
[
"certification",
"certification section must be a mapping"
]
],
"model": {
"fail": [
[
"certification"
]
]
}
},
"classif_bad": {
"defects": [
[
"classification.hierarchy_level",
"Invalid hierarchy: 'x'"
],
[
"classification.subject_kind",
"subject_kind must be a non-empty sequence"
],
[
"classification.data_posture",
"Invalid data_posture: 5"
],
[
"classification.mathematical_posture",
"Invalid math posture: None"
]
],
"model": {
"fail": [
[
"classification",
"data_posture"
]
]
}
},
"classif_list": {
"defects": [
[
"classification",
"classification section must be a mapping"
]
],
"model": {
"fail": [
[
"classification"
]
]
}
},
"decl_int": {
"defects": [],
"model": {
"fail": [
[
"declarations_required",
"1",
"str"
]
]
}
},
"extra_key": {
"defects": [],
"model": {
"ok": [
2,
null
]
}
},
"family_dict": {
"defects": {
"err": "TypeError"
},
"model": {
"fail": [
[
"identity",
"family"
]
]
}
},
"family_none": {
"defects": [
[
"identity.family",
"Invalid family: None"
]
],
"model": {
"fail": [
[
"identity",
"family"
]
]
}
},
"ident_alias": {
"defects": [],
"model": {
"fail": [
[
"identity",
"deprecation_note"
]
]
}
},
"ident_missing": {
"defects": [
[
"identity.version",
"Missing identity field: 'version'"
],
[
"identity.status",
"Missing identity field: 'status'"
],
[
"identity.status",
"Invalid status: None"
]
],
"model": {
"ok": [
2,
null
]
}
},
"ident_str": {
"defects": [
[
"identity",
"identity section must be a mapping"
]
],
"model": {
"fail": [
[
"identity"
]
]
}
},
"kind_bad": {
"defects": [
[
"contract_kind",
"Unsupported contract_kind: 'weird'"
]
],
"model": {
"ok": [
2,
null
]
}
},
"kind_list": {
"defects": {
"err": "TypeError"
},
"model": {
"fail": [
[
"contract_kind"
]
]
}
},
"missing_top": {
"defects": [
[
"purpose",
"Missing required top-level section: 'purpose'"
],
[
"certification",
"Missing required top-level section: 'certification'"
]
],
"model": {
"fail": [
[
"purpose"
]
]
}
},
"po_bad": {
"defects": [],
"model": {
"fail": [
[
"proof_obligations",
"0",
"ProofObligation"
]
]
}
},
"po_typed": {
"defects": [],
"model": {
"ok": [
3,
null
]
}
},
"purpose_missing": {
"defects": [
[
"purpose.erased_structure",
"Missing purpose field: 'erased_structure'"
],
[
"purpose.non_claims",
"Missing purpose field: 'non_claims'"
],
[
"purpose.non_claims",
"non_claims must be a non-empty sequence of explicit boundaries"
]
],
"model": {
"ok": [
2,
null
]
}
},
"purpose_nonclaims_str": {
"defects": [
[
"purpose.non_claims",
"non_claims must be a non-empty sequence of explicit boundaries"
]
],
"model": {
"fail": [
[
"purpose",
"non_claims"
]
]
}
},
"purpose_none": {
"defects": [
[
"purpose",
"purpose section must be a mapping"
]
],
"model": {
"fail": [
[
"purpose"
]
]
}
},
"refs_bad": {
"defects": [],
"model": {
"fail": [
[
"references"
]
]
}
},
"route_canon": {
"defects": [],
"model": {
"ok": [
2,
null
]
}
},
"route_list": {
"defects": {
"err": "TypeError"
},
"model": {
"fail": [
[
"terminal_routes",
"0",
"str"
]
]
}
},
"route_nomap": {
"defects": [],
"model": {
"ok": [
2,
null
]
}
},
"route_unmapped": {
"defects": [
[
"terminal_route_map",
"Terminal route 'Mystery' has no mapping entry in terminal_route_map"
],
[
"terminal_route_map",
"Terminal route '7' has no mapping entry in terminal_route_map"
]
],
"model": {
"fail": [
[
"terminal_routes",
"2",
"str"
]
]
}
},
"routes_empty": {
"defects": [
[
"declarations_required",
"declarations_required must be a non-empty list"
],
[
"terminal_routes",
"terminal_routes must be a non-empty list"
],
[
"evidence_required",
"evidence_required must be a list"
]
],
"model": {
"fail": [
[
"declarations_required"
]
]
}
},
"schema_int": {
"defects": [
[
"schema_version",
"Unsupported schema_version: 3"
]
],
"model": {
"fail": [
[
"schema_version"
]
]
}
},
"schema_ref_int": {
"defects": [],
"model": {
"fail": [
[
"schema_ref"
]
]
}
},
"status_bad": {
"defects": [
[
"identity.status",
"Invalid status: 'retired'"
]
],
"model": {
"ok": [
2,
null
]
}
}
},
"receipts": {
"authority": {
"ok": [
2,
0,
true,
"Grant"
]
},
"authority_none": {
"ok": [
2,
0,
true,
"None"
]
},
"bool_int": {
"ok": [
1,
0,
true,
"None"
]
},
"float_int": {
"ok": [
2,
0,
true,
"None"
]
},
"frac_int": {
"fail": true
},
"int_bool": {
"fail": true
},
"missing": {
"fail": true
},
"neg": {
"fail": true
},
"notdict": {
"fail": true
},
"ok": {
"ok": [
3,
0,
true,
"None"
]
},
"str_id_int": {
"fail": true
},
"str_int": {
"ok": [
3,
0,
true,
"None"
]
}
}
}
"##;
