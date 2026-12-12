//! Ported v005 genome tests, run against `--compat v005`.
use serde_json::{json, Value};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static SERIAL: AtomicUsize = AtomicUsize::new(0);

struct Session(std::path::PathBuf);

impl Session {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "woland-v005-test-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn call(dir: &Path, body: Value, success: bool) -> Value {
    call_with_args(dir, &["--compat", "v005"], body, success)
}

fn call_with_args(dir: &Path, args: &[&str], body: Value, success: bool) -> Value {
    let mut child = Command::new(env!("CARGO_BIN_EXE_woland_v013"))
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(&json!({"cmd":"genome","body":body})).unwrap())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        output.status.success(),
        success,
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    assert!(output.stderr.is_empty());
    let value: Value = serde_json::from_slice(&output.stdout).unwrap();
    if !success {
        assert_eq!(value.get("row"), Some(&Value::Null));
    }
    value
}

#[test]
fn refusing_self_edge_and_weight_changes_preserves_persisted_count() {
    let dir = Session::new();
    let a = call(&dir.0, json!({"op":"record","text":"é"}), true)["row"]["genome_id"].clone();
    let b =
        call(&dir.0, json!({"op":"record","text":"e\u{301}"}), true)["row"]["genome_id"].clone();
    assert_ne!(a, b);
    let precedent = json!({"op":"precedent","genome_id":a,"citation":"prior","weight":{"numerator":0,"denominator":1}});
    let refused = call(&dir.0, json!({"op":"edge","from":a,"to":a}), false);
    assert_eq!(refused["error"], "SELF_EDGE");
    assert_eq!(
        call(&dir.0, precedent.clone(), true)["causal_edge_count"],
        0
    );
    let edge = call(&dir.0, json!({"op":"edge","from":a,"to":b}), true);
    assert_eq!(edge["causal_edge_count"], 1);
    for weight in [
        json!(0.0),
        json!("0"),
        json!({"numerator":1,"denominator":1}),
        json!({"numerator":false,"denominator":1}),
        json!({"numerator":0,"denominator":2}),
    ] {
        let mut bad = precedent.clone();
        bad["weight"] = weight;
        call(&dir.0, bad, false);
    }
    let stored = call(&dir.0, precedent, true);
    assert_eq!(stored["causal_edge_count"], 1);
    assert_eq!(
        stored["row"]["weight"],
        json!({"numerator":0,"denominator":1})
    );
}

#[test]
fn missing_keys_precede_extra_and_unknown_ids_store_no_edge() {
    let dir = Session::new();
    let refusal = call(&dir.0, json!({"op":"record","unused":true}), false);
    assert_eq!(refusal["error"], "missing property: text");
    call(&dir.0, json!({"op":"record","text":""}), false);
    let first = call(&dir.0, json!({"op":"record","text":"a\nb"}), true);
    let id = &first["row"]["genome_id"];
    call(
        &dir.0,
        json!({"op":"edge","from":id,"to":format!("op_{}", "a".repeat(64))}),
        false,
    );
    let again = call(&dir.0, json!({"op":"record","text":"a\nb"}), true);
    assert_eq!(again, first);
}

#[test]
fn concurrent_edges_are_not_lost_and_corrupt_history_is_refused() {
    let dir = Session::new();
    let a = call(&dir.0, json!({"op":"record","text":"one"}), true)["row"]["genome_id"].clone();
    let b = call(&dir.0, json!({"op":"record","text":"two"}), true)["row"]["genome_id"].clone();
    let mut counts = std::thread::scope(|scope| {
        let mut threads = Vec::new();
        for _ in 0..4 {
            threads.push(scope.spawn(|| {
                call(&dir.0, json!({"op":"edge","from":a,"to":b}), true)["causal_edge_count"]
                    .as_u64()
                    .unwrap()
            }));
        }
        threads
            .into_iter()
            .map(|t| t.join().unwrap())
            .collect::<Vec<_>>()
    });
    counts.sort();
    assert_eq!(counts, [1, 2, 3, 4]);
    let log = dir.0.join(".woland-v005.json");
    fs::write(&log, b"[null]").unwrap();
    let reply = call(&dir.0, json!({"op":"record","text":"third"}), false);
    assert_eq!(reply["error"], "invalid genome store");
    assert_eq!(fs::read(log).unwrap(), b"[null]");
}

#[test]
fn default_profile_uses_the_v005_store() {
    let dir = Session::new();
    let body = json!({"op":"record","text":"a"});
    let default = call_with_args(&dir.0, &[], body.clone(), true);
    let compat = call(&dir.0, body, true);
    assert_eq!(default, compat);
    let events: Vec<Value> =
        serde_json::from_slice(&fs::read(dir.0.join(".woland-v005.json")).unwrap()).unwrap();
    assert_eq!(events.len(), 1);
}
