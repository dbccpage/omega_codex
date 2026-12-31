//! Machine check between the ANA-010 DAG, the main DAG and the correspondence receipt.
//!
//! Four different things are kept apart:
//!
//! | Level | Checked here |
//! |---|---|
//! | Source integrity: the Lean files are the ones the receipt names | yes |
//! | Declaration extraction: AlephIR reports the recorded module, kind, type and axioms | only by the ignored test, against a fresh export |
//! | Kernel verification | no; `lake build` and `leanchecker` do that |
//! | Semantic correspondence: a theorem says what an obligation says | no; it is a reviewer's judgement |
//!
//! The receipt is written by the author of the change. Passing this check promotes nothing.
//!
//! AuthorityEffect: None.

use serde::de::{Deserializer, MapAccess, Visitor};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

const ANA: &str = "atlas/ANA-010-NORMAL-FORMS";
const RECEIPT: &str = "dag/derivations/bqnf/receipts/correspondence_2026_12_30.json";
/// Local rows with no main DAG entry. Each is a registration still owed.
const UNMAPPED: [&str; 3] = [
    "bqnf.rust_exactness_checker",
    "bqnf.simulator_replay",
    "ext.bqnf.witnessed_difference",
];
const ALLOWED_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];
/// Declarations renamed since a main DAG row recorded them: (main row, recorded, current).
/// Both names are fully qualified. An entry needs the two propositions compared in review.
const MIGRATIONS: [(&str, &str, &str); 0] = [];

#[derive(Deserialize)]
struct LocalNode {
    id: String,
    status: String,
    main_dag_ids: Option<Vec<String>>,
    lean_theorems: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct RootDag {
    nodes: Vec<LocalNode>,
    corpus_nodes: Vec<String>,
}

#[derive(Deserialize)]
struct PartDag {
    nodes: Vec<LocalNode>,
}

#[derive(Deserialize)]
struct MainDag {
    nodes: Vec<MainNode>,
}

#[derive(Deserialize)]
struct MainNode {
    id: String,
    bucket: String,
    statement: String,
    artifacts: Option<Artifacts>,
}

#[derive(Deserialize)]
struct Artifacts {
    lean_module: Option<String>,
    lean_theorems: Option<Vec<String>>,
}

/// Every field is required: a missing or mistyped census is a failure, not an empty one.
#[derive(Deserialize)]
struct Declaration {
    module: String,
    kind: String,
    type_tree_sha256: String,
    transitive_axioms: Vec<String>,
    transitive_status: String,
    source: String,
    source_sha256: String,
}

#[derive(Deserialize)]
struct Record {
    obligation: String,
    disposition: String,
    theorems: Vec<String>,
    main_dag_ids: Vec<String>,
    main_status: Vec<String>,
}

#[derive(Deserialize)]
struct Receipt {
    authority_effect: String,
    #[serde(deserialize_with = "unique_keys")]
    declarations: BTreeMap<String, Declaration>,
    records: Vec<Record>,
}

/// A JSON object read into a map, refusing a repeated key.
fn unique_keys<'de, D: Deserializer<'de>>(d: D) -> Result<BTreeMap<String, Declaration>, D::Error> {
    struct Keys;
    impl<'de> Visitor<'de> for Keys {
        type Value = BTreeMap<String, Declaration>;
        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str("an object with distinct keys")
        }
        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut out = BTreeMap::new();
            while let Some((key, value)) = map.next_entry::<String, Declaration>()? {
                if out.insert(key.clone(), value).is_some() {
                    return Err(serde::de::Error::custom(format!(
                        "duplicate declaration {key}"
                    )));
                }
            }
            Ok(out)
        }
    }
    d.deserialize_map(Keys)
}

fn index<T>(rows: Vec<T>, id: impl Fn(&T) -> &str) -> Result<BTreeMap<String, T>, String> {
    let mut out = BTreeMap::new();
    for row in rows {
        let key = id(&row).to_owned();
        if out.insert(key.clone(), row).is_some() {
            return Err(format!("duplicate identifier {key}"));
        }
    }
    Ok(out)
}

fn parse<'a, T: Deserialize<'a>>(what: &str, text: &'a str) -> Result<T, String> {
    serde_json::from_str(text).map_err(|e| format!("{what}: {e}"))
}

fn require(ok: bool, message: impl FnOnce() -> String) -> Result<(), String> {
    if ok {
        Ok(())
    } else {
        Err(message())
    }
}

/// `needle` occurs in `hay` and is not a piece of a longer identifier.
fn mentions(hay: &str, needle: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    hay.match_indices(needle).any(|(i, _)| {
        !hay[..i]
            .chars()
            .next_back()
            .is_some_and(|c| part(c) || c == '.' || c == '-')
            && !hay[i + needle.len()..].chars().next().is_some_and(part)
    })
}

#[derive(Clone)]
struct Inputs {
    /// (path, text); the first entry is the root DAG.
    local: Vec<(String, String)>,
    main: String,
    receipt: String,
}

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: &str) -> String {
    std::fs::read_to_string(repo().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn inputs() -> Inputs {
    let root = format!("{ANA}/dag/derivation_dag.json");
    let root_text = read(&root);
    let dag: RootDag = parse(&root, &root_text).unwrap_or_else(|e| panic!("{e}"));
    let mut local = vec![(root, root_text)];
    for part in dag.corpus_nodes {
        let path = format!("{ANA}/{part}");
        let text = read(&path);
        local.push((path, text));
    }
    Inputs {
        local,
        main: read("dag/derivation_dag.json"),
        receipt: read(&format!("{ANA}/{RECEIPT}")),
    }
}

fn check(input: &Inputs) -> Result<(), String> {
    let mut rows = Vec::new();
    for (i, (path, text)) in input.local.iter().enumerate() {
        if i == 0 {
            rows.extend(parse::<RootDag>(path, text)?.nodes);
        } else {
            rows.extend(parse::<PartDag>(path, text)?.nodes);
        }
    }
    let local = index(rows, |n| &n.id)?;
    let main = index(parse::<MainDag>("main DAG", &input.main)?.nodes, |n| &n.id)?;
    let receipt: Receipt = parse("receipt", &input.receipt)?;
    require(receipt.authority_effect == "None", || {
        "authority_effect".into()
    })?;
    let records = index(receipt.records, |r| &r.obligation)?;

    for (name, d) in &receipt.declarations {
        require(d.transitive_status == "collected", || {
            format!("{name}: census not collected")
        })?;
        require(d.kind == "theorem", || format!("{name}: kind {}", d.kind))?;
        let hex = |s: &str| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit());
        require(hex(&d.type_tree_sha256), || format!("{name}: no type hash"))?;
        require(!d.module.is_empty(), || format!("{name}: no module"))?;
        let bytes = std::fs::read(repo().join(&d.source)).map_err(|e| format!("{name}: {e}"))?;
        let digest: String = Sha256::digest(&bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        require(digest == d.source_sha256, || {
            format!("{name}: {} changed", d.source)
        })?;
    }

    for (id, node) in &local {
        if ["obl.", "bqnf.", "ext."].iter().any(|p| id.starts_with(p)) {
            check_mapping(id, node, &main, &receipt.declarations)?;
        }
        if node.status == "PROVED_LEAN" {
            let theorems = node.lean_theorems.as_deref().unwrap_or_default();
            require(!theorems.is_empty(), || {
                format!("{id}: PROVED_LEAN without a theorem")
            })?;
            require(records.contains_key(id), || {
                format!("{id}: PROVED_LEAN without a record")
            })?;
        }
    }

    for (id, record) in &records {
        let node = local
            .get(id)
            .ok_or_else(|| format!("{id}: record without a DAG row"))?;
        require(record.disposition == node.status, || {
            format!("{id}: disposition")
        })?;
        let theorems = node.lean_theorems.as_deref().unwrap_or_default();
        require(record.theorems == theorems, || {
            format!("{id}: theorem list")
        })?;
        let ids = node.main_dag_ids.as_deref().unwrap_or_default();
        require(record.main_dag_ids == ids, || {
            format!("{id}: main_dag_ids differ")
        })?;
        let mut now = Vec::new();
        for m in ids {
            now.push(&main.get(m).ok_or_else(|| format!("{id}: no {m}"))?.bucket);
        }
        require(record.main_status.iter().eq(now), || {
            format!("{id}: main DAG status moved")
        })?;
        if node.status == "PROVED_LEAN" {
            require(!record.theorems.is_empty(), || {
                format!("{id}: empty proof record")
            })?;
            for t in &record.theorems {
                let d = receipt
                    .declarations
                    .get(t)
                    .ok_or_else(|| format!("{id}: no declaration {t}"))?;
                for axiom in &d.transitive_axioms {
                    require(ALLOWED_AXIOMS.contains(&axiom.as_str()), || {
                        format!("{id}: {t} uses {axiom}")
                    })?;
                }
            }
        }
    }
    Ok(())
}

fn check_mapping(
    id: &str,
    node: &LocalNode,
    main: &BTreeMap<String, MainNode>,
    declarations: &BTreeMap<String, Declaration>,
) -> Result<(), String> {
    let ids = node.main_dag_ids.as_deref().unwrap_or_default();
    require(ids.is_empty() == UNMAPPED.contains(&id), || {
        format!("{id}: mapping presence")
    })?;
    for target in ids {
        let row = main
            .get(target)
            .ok_or_else(|| format!("{id}: no {target}"))?;
        let key = match id.strip_prefix("obl.") {
            Some(k) => Some(k.to_owned()),
            None => id
                .strip_prefix("bqnf.obligation.")
                .map(|k| format!("bqnf.{k}")),
        };
        if let Some(k) = key {
            require(mentions(&row.statement, &k), || {
                format!("{id}: {target} omits {k}")
            })?;
            continue;
        }
        // A main row records a module and names inside it. Together they are one full name.
        let artifacts = row.artifacts.as_ref();
        let module = artifacts
            .and_then(|a| a.lean_module.as_deref())
            .unwrap_or_default();
        let theirs = artifacts
            .and_then(|a| a.lean_theorems.as_deref())
            .unwrap_or_default();
        let found = node.lean_theorems.iter().flatten().any(|ours| {
            declarations.get(ours).is_some_and(|d| d.module == module)
                && theirs.iter().any(|t| *ours == format!("{module}.{t}"))
                || MIGRATIONS
                    .iter()
                    .any(|(m, _, new)| m == target && new == ours)
        });
        require(found, || {
            format!("{id}: no shared declaration with {target}")
        })?;
    }
    Ok(())
}

#[test]
fn the_committed_records_agree() {
    check(&inputs()).unwrap_or_else(|e| panic!("{e}"));
}

// ---- failing cases ----

const PROVED: &str = "bqnf.d1_d0";
const THEOREM: &str = "SnfRetirement.BqnfSlice.d1_d0_of_declared_face";

fn value(text: &str) -> Value {
    serde_json::from_str(text).expect("committed JSON parses")
}

fn refused(input: &Inputs, expect: &str) {
    let error = check(input).expect_err("must be refused");
    assert!(error.contains(expect), "expected `{expect}`, got `{error}`");
}

fn with_receipt(edit: impl FnOnce(&mut Value)) -> Inputs {
    let mut input = inputs();
    let mut receipt = value(&input.receipt);
    edit(&mut receipt);
    input.receipt = receipt.to_string();
    input
}

fn record<'a>(receipt: &'a mut Value, id: &str) -> &'a mut Value {
    receipt["records"]
        .as_array_mut()
        .and_then(|a| a.iter_mut().find(|r| r["obligation"] == id))
        .expect("record")
}

/// Edit one local row, in whichever file holds it.
fn with_node(input: &mut Inputs, id: &str, edit: impl FnOnce(&mut Value)) {
    for (_, text) in &mut input.local {
        let mut file = value(text);
        let found = file["nodes"]
            .as_array_mut()
            .and_then(|a| a.iter_mut().find(|n| n["id"] == id));
        if let Some(node) = found {
            edit(node);
            *text = file.to_string();
            return;
        }
    }
    panic!("no local row {id}");
}

#[test]
fn f08_malformed_axiom_census_is_refused() {
    for bad in [
        json!(null),
        json!("sorryAx"),
        json!([123]),
        json!(["propext", null]),
        json!({}),
    ] {
        let input = with_receipt(|r| r["declarations"][THEOREM]["transitive_axioms"] = bad.clone());
        refused(&input, "receipt:");
    }
    let missing = with_receipt(|r| {
        r["declarations"][THEOREM]
            .as_object_mut()
            .expect("declaration")
            .remove("transitive_axioms");
    });
    refused(&missing, "missing field `transitive_axioms`");
    let sorry =
        with_receipt(|r| r["declarations"][THEOREM]["transitive_axioms"] = json!(["sorryAx"]));
    refused(&sorry, "uses sorryAx");
    let uncollected =
        with_receipt(|r| r["declarations"][THEOREM]["transitive_status"] = json!("skipped"));
    refused(&uncollected, "census not collected");
}

#[test]
fn f09_proved_without_evidence_is_refused() {
    // An obl.* row, so the refusal comes from the proof rule and not from the name mapping.
    let id = "obl.apnf.indist_equivalence_theorem";
    for bad in [Some(json!([])), Some(json!(null)), None] {
        let mut input = with_receipt(|r| record(r, id)["theorems"] = json!([]));
        with_node(&mut input, id, |n| match &bad {
            Some(v) => n["lean_theorems"] = v.clone(),
            None => {
                n.as_object_mut().expect("row").remove("lean_theorems");
            }
        });
        refused(&input, "PROVED_LEAN without a theorem");
    }
    let undeclared = with_receipt(|r| {
        r["declarations"]
            .as_object_mut()
            .expect("declarations")
            .remove("Aleph.Apartness.indist_equivalence");
    });
    refused(
        &undeclared,
        "no declaration Aleph.Apartness.indist_equivalence",
    );
}

#[test]
fn f10_duplicate_identifiers_are_refused() {
    let repeat = |text: &str, key: &str| {
        let mut file = value(text);
        let rows = file[key].as_array_mut().expect("rows");
        let mut copy = rows[0].clone();
        if key == "nodes" {
            copy["status"] = json!("PROVED_LEAN");
        }
        rows.push(copy);
        file.to_string()
    };
    let mut within = inputs();
    within.local[1].1 = repeat(&within.local[1].1, "nodes");
    refused(&within, "duplicate identifier");

    for target in [0, 2] {
        let mut across = inputs();
        let copy = value(&across.local[1].1)["nodes"][0].clone();
        let mut file = value(&across.local[target].1);
        file["nodes"].as_array_mut().expect("nodes").push(copy);
        across.local[target].1 = file.to_string();
        refused(&across, "duplicate identifier");
    }

    let mut records = inputs();
    records.receipt = repeat(&records.receipt, "records");
    refused(&records, "duplicate identifier");

    let mut declarations = inputs();
    let entry = value(&declarations.receipt)["declarations"][THEOREM].clone();
    let head = "\"declarations\": {";
    assert!(declarations.receipt.contains(head));
    declarations.receipt =
        declarations
            .receipt
            .replacen(head, &format!("{head}{}: {entry},", json!(THEOREM)), 1);
    refused(&declarations, "duplicate declaration");

    let mut field = inputs();
    let first = field.local[1]
        .1
        .replacen("\"status\":", "\"status\": \"OPEN\", \"status\":", 1);
    field.local[1].1 = first;
    refused(&field, "duplicate field `status`");
}

#[test]
fn f11_same_short_name_in_another_namespace_is_refused() {
    let other = "SnfRetirement.ExternalBqnf.d1_d0_of_declared_face";
    let mut input = with_receipt(|r| {
        let mut copy = r["declarations"][THEOREM].clone();
        copy["module"] = json!("SnfRetirement.ExternalBqnf");
        r["declarations"][other] = copy;
        record(r, PROVED)["theorems"] = json!([other]);
    });
    with_node(&mut input, PROVED, |n| n["lean_theorems"] = json!([other]));
    refused(&input, "no shared declaration with DER-10003");
}

#[test]
fn f12_receipt_mapping_must_equal_the_row_mapping() {
    // A different main row with the same status.
    let input = with_receipt(|r| record(r, PROVED)["main_dag_ids"] = json!(["DER-10001"]));
    refused(&input, "main_dag_ids differ");
    let dropped = with_receipt(|r| record(r, PROVED)["main_dag_ids"] = json!([]));
    refused(&dropped, "main_dag_ids differ");
}

/// Compare the receipt with a fresh `aleph-export-ir` run. The receipt lists the commands.
/// `ALEPH_EXPORT_JSONL=export.jsonl cargo test --test dag_correspondence_tests -- --ignored`
#[test]
#[ignore = "needs a fresh AlephIR export named by ALEPH_EXPORT_JSONL"]
fn receipt_matches_alephir_extraction() {
    let path = std::env::var("ALEPH_EXPORT_JSONL").expect("set ALEPH_EXPORT_JSONL");
    // Type trees nest deeper than the default reader allows.
    let worker = std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(move || compare_with_export(&path))
        .expect("thread");
    worker.join().expect("comparison failed");
}

fn compare_with_export(path: &str) {
    use std::io::BufRead;
    let receipt: Receipt =
        parse("receipt", &read(&format!("{ANA}/{RECEIPT}"))).unwrap_or_else(|e| panic!("{e}"));
    let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut seen = BTreeMap::new();
    for line in std::io::BufReader::new(file).lines() {
        let line = line.expect("line");
        let mut reader = serde_json::Deserializer::from_str(&line);
        reader.disable_recursion_limit();
        let row = Value::deserialize(&mut reader).expect("export line");
        let Some(name) = row["name"].as_str() else {
            continue;
        };
        let Some(d) = receipt.declarations.get(name) else {
            continue;
        };
        assert_eq!(row["module"], d.module.as_str(), "{name}");
        assert_eq!(row["kind"], d.kind.as_str(), "{name}");
        let census = &row["axiom_census"];
        assert_eq!(
            census["transitive_status"],
            d.transitive_status.as_str(),
            "{name}"
        );
        assert_eq!(
            census["transitive_axioms"],
            json!(d.transitive_axioms),
            "{name}"
        );
        let tree = serde_json::to_string(&row["type_tree"]).expect("type tree");
        let digest: String = Sha256::digest(tree.as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(digest, d.type_tree_sha256, "{name}: proposition differs");
        seen.insert(name.to_owned(), ());
    }
    for name in receipt.declarations.keys() {
        assert!(seen.contains_key(name), "{name}: not in the export");
    }
}
