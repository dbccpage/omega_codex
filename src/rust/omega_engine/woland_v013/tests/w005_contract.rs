//! W-005 on `dispatch_profile(Profile::V005, "genome", ...)`.
//! One content-addressed genome id per text. No self-edge. A retrieved
//! precedent stays at causal weight zero and does not change the causal-edge
//! count. AuthorityEffect stays None.
//!
//! Distinct byte strings store distinct ids. That is the v005 demo, not a
//! second id for one text. An id that was not recorded, a self-edge, and a
//! nonzero weight are refused.

use serde_json::{json, Value};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard};
use woland_v013::{dispatch_profile, Profile};

const COMPOSED: &str = "é\nα";
const DECOMPOSED: &str = "e\u{301}\nα";
const COMPOSED_ID: &str = "op_6d4f40626eec89353058e126af266e2faf213bdf9bec55b68e8b5d851e24e85f";
const DECOMPOSED_ID: &str = "op_0345f47e6e3a9c06a3baf22f45170e7e1a45916faacdc16e43212b218ba37a8e";

static DIR_LOCK: Mutex<()> = Mutex::new(());
static SERIAL: AtomicU64 = AtomicU64::new(0);

struct StoreDir {
    _guard: MutexGuard<'static, ()>,
    prev: PathBuf,
    dir: PathBuf,
}

impl StoreDir {
    fn new() -> Self {
        let guard = DIR_LOCK.lock().unwrap_or_else(|err| err.into_inner());
        let prev = std::env::current_dir().expect("cwd");
        let dir = std::env::temp_dir().join(format!(
            "woland-w005-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("temp store");
        std::env::set_current_dir(&dir).expect("chdir");
        Self {
            _guard: guard,
            prev,
            dir,
        }
    }

    fn events(&self) -> Vec<Value> {
        let path = self.dir.join(".woland-v005.json");
        if !path.exists() {
            return Vec::new();
        }
        serde_json::from_slice(&fs::read(path).expect("store")).expect("store json")
    }
}

impl Drop for StoreDir {
    fn drop(&mut self) {
        let _ = std::env::set_current_dir(&self.prev);
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn genome(body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V005, "genome", &body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["ok"], true);
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["model_called"], false);
    assert_eq!(value["prompt_template_loaded"], false);
    assert_eq!(value["historical_rows_updated"], false);
    assert_eq!(value["socket_opened"], false);
    assert_eq!(value["env_read"], false);
}

fn assert_no_self_edge(events: &[Value]) {
    for event in events {
        if event["op"] == "edge" {
            assert_ne!(event["from"], event["to"], "stored self-edge: {event}");
        }
    }
}

fn zero_weight() -> Value {
    json!({"numerator": 0, "denominator": 1})
}

#[test]
fn one_genome_id_has_no_self_edge_and_precedent_weight_zero() {
    let store = StoreDir::new();
    assert_eq!(Profile::parse("v005"), Some(Profile::V005));
    assert_eq!(
        dispatch_profile(
            Profile::V004,
            "genome",
            &json!({"op": "record", "text": COMPOSED})
        )
        .unwrap_err(),
        "unknown command: genome"
    );
    assert!(store.events().is_empty(), "v004 must not store a genome");
    assert_eq!(
        dispatch_profile(Profile::V005, "quarantine", &json!({})).unwrap_err(),
        "unknown command: quarantine"
    );

    let first = genome(json!({"op": "record", "text": COMPOSED})).unwrap();
    assert_eq!(
        first["row"],
        json!({"op": "record", "text": COMPOSED, "genome_id": COMPOSED_ID})
    );
    assert_eq!(first["causal_edge_count"], 0);
    assert_authority_none(&first);

    let repeat = genome(json!({"op": "record", "text": COMPOSED})).unwrap();
    assert_eq!(repeat, first);
    assert_eq!(repeat["row"]["genome_id"], COMPOSED_ID);
    assert_eq!(store.events().len(), 1);

    let precedent_body = json!({
        "op": "precedent",
        "genome_id": COMPOSED_ID,
        "citation": "paper §3",
        "weight": zero_weight()
    });
    let precedent = genome(precedent_body.clone()).unwrap();
    assert_eq!(precedent["row"], precedent_body);
    assert_eq!(precedent["row"]["weight"], zero_weight());
    assert_eq!(precedent["causal_edge_count"], 0);
    assert_authority_none(&precedent);

    let refused =
        genome(json!({"op": "edge", "from": COMPOSED_ID, "to": COMPOSED_ID})).unwrap_err();
    assert_eq!(refused, "SELF_EDGE");
    assert_no_self_edge(&store.events());
    assert_eq!(store.events().len(), 2);

    let distinct = genome(json!({"op": "record", "text": DECOMPOSED})).unwrap();
    assert_eq!(distinct["row"]["genome_id"], DECOMPOSED_ID);
    assert_ne!(distinct["row"]["genome_id"], COMPOSED_ID);
    assert_eq!(distinct["causal_edge_count"], 0);
    assert_authority_none(&distinct);

    let edge = genome(json!({"op": "edge", "from": COMPOSED_ID, "to": DECOMPOSED_ID})).unwrap();
    assert_eq!(edge["causal_edge_count"], 1);
    assert_ne!(edge["row"]["from"], edge["row"]["to"]);
    assert_authority_none(&edge);
    assert_no_self_edge(&store.events());

    let retrieved = genome(precedent_body).unwrap();
    assert_eq!(retrieved["causal_edge_count"], 1);
    assert_eq!(retrieved["row"]["weight"], zero_weight());
    assert_authority_none(&retrieved);
    assert_no_self_edge(&store.events());
}

#[test]
fn second_genome_id_self_edge_or_nonzero_weight_is_refused() {
    let store = StoreDir::new();
    let recorded = genome(json!({"op": "record", "text": COMPOSED})).unwrap();
    assert_eq!(recorded["row"]["genome_id"], COMPOSED_ID);
    assert_eq!(recorded["causal_edge_count"], 0);
    assert_authority_none(&recorded);

    let other = format!("op_{}", "a".repeat(64));
    assert_ne!(other, COMPOSED_ID);
    assert_eq!(
        genome(json!({"op": "edge", "from": COMPOSED_ID, "to": &other})).unwrap_err(),
        "UNKNOWN_GENOME"
    );
    assert_eq!(
        genome(json!({
            "op": "precedent",
            "genome_id": &other,
            "citation": "prior",
            "weight": zero_weight()
        }))
        .unwrap_err(),
        "UNKNOWN_GENOME"
    );
    assert_eq!(
        genome(json!({
            "op": "record",
            "text": COMPOSED,
            "genome_id": other
        }))
        .unwrap_err(),
        "extra property: genome_id"
    );
    assert_eq!(
        genome(json!({"op": "edge", "from": COMPOSED_ID, "to": COMPOSED_ID})).unwrap_err(),
        "SELF_EDGE"
    );

    for weight in [
        json!({"numerator": 1, "denominator": 1}),
        json!({"numerator": 0, "denominator": 2}),
        json!(0.0),
        json!("0"),
        json!({"numerator": false, "denominator": 1}),
    ] {
        let err = genome(json!({
            "op": "precedent",
            "genome_id": COMPOSED_ID,
            "citation": "prior",
            "weight": weight
        }))
        .unwrap_err();
        assert_eq!(err, "ZERO_WEIGHT_REQUIRED", "{weight}");
    }

    assert_eq!(store.events().len(), 1);
    assert_no_self_edge(&store.events());
    let kept = genome(json!({"op": "record", "text": COMPOSED})).unwrap();
    assert_eq!(kept["row"]["genome_id"], COMPOSED_ID);
    assert_eq!(kept["causal_edge_count"], 0);
    assert_authority_none(&kept);

    let precedent = genome(json!({
        "op": "precedent",
        "genome_id": COMPOSED_ID,
        "citation": "prior",
        "weight": zero_weight()
    }))
    .unwrap();
    assert_eq!(precedent["causal_edge_count"], 0);
    assert_eq!(precedent["row"]["weight"]["numerator"], 0);
    assert_eq!(precedent["row"]["weight"]["denominator"], 1);
    assert_authority_none(&precedent);
    assert_no_self_edge(&store.events());
}
