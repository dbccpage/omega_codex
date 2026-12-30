//! ALEPHIR_REFACTOR_010: `aleph-ir archive-statements` writes, for every
//! archive entry, exactly the statement the Phase 09 decoder rebuilds, and
//! fails closed on a damaged archive (nothing written).
//!
//! AuthorityEffect: None.

use std::process::Command;

use aleph_ir::domain::schema_codec::{encode, Archive, Entry, EntryBody};
use aleph_ir::domain::schema_mine::{Hole, HoleKind, Schema};
use serde_json::{json, Value};

fn run(args: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir")).args(args).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    (out.status.code().unwrap_or(-1), serde_json::from_str(text.trim()).unwrap_or(Value::Null))
}

struct Tmp(std::path::PathBuf);
impl Tmp {
    fn new(tag: &str) -> Self {
        let d = std::env::temp_dir().join(format!("alephir_r15_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        Tmp(d)
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}
impl Drop for Tmp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn sample() -> Archive {
    Archive {
        schemas: vec![Schema {
            template: json!(["pi", 1, ["sort", ["?u", 0]], ["?", 1]]),
            holes: vec![Hole { kind: HoleKind::Level, depth: 0 }, Hole { kind: HoleKind::Pattern, depth: 1 }],
        }],
        entries: vec![
            Entry { name: json!("A.lit"), level_count: 0, body: EntryBody::Literal(json!(["c", [null, "True"], []])) },
            Entry {
                name: json!("A.inst"),
                level_count: 1,
                body: EntryBody::Instance { schema: 0, subst: vec![json!(["u", 0]), json!(["v", 0])] },
            },
        ],
    }
}

#[test]
fn every_entry_is_written_as_its_rebuilt_statement() {
    let dir = Tmp::new("ok");
    let arch = dir.path().join("a.asd");
    std::fs::write(&arch, encode(&sample()).unwrap()).unwrap();
    let out = dir.path().join("s.jsonl");
    let (code, env) = run(&["archive-statements", "--archive", arch.to_str().unwrap(), "--out", out.to_str().unwrap()]);
    assert_eq!(code, 0, "{env}");
    assert_eq!(env["payload"]["entries"], 2);
    let lines: Vec<Value> =
        std::fs::read_to_string(&out).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines[0], json!({"name": "A.lit", "level_count": 0, "type_tree": ["c", [null, "True"], []]}));
    assert_eq!(
        lines[1],
        json!({"name": "A.inst", "level_count": 1, "type_tree": ["pi", 1, ["sort", ["u", 0]], ["v", 0]]})
    );
}

#[test]
fn damaged_archive_is_refused_and_writes_nothing() {
    let dir = Tmp::new("damaged");
    let mut bytes = encode(&sample()).unwrap();
    bytes.truncate(bytes.len() - 3);
    let arch = dir.path().join("a.asd");
    std::fs::write(&arch, bytes).unwrap();
    let out = dir.path().join("s.jsonl");
    let (code, env) = run(&["archive-statements", "--archive", arch.to_str().unwrap(), "--out", out.to_str().unwrap()]);
    assert_ne!(code, 0);
    assert_eq!(env["outcome"], "refused", "{env}");
    assert!(!out.exists());
}

#[test]
fn ill_scoped_substitution_is_refused() {
    let mut a = sample();
    // pattern hole at depth 1 given a variable that escapes its binder
    a.entries[1].body = EntryBody::Instance { schema: 0, subst: vec![json!(["u", 0]), json!(["v", 1])] };
    let dir = Tmp::new("scope");
    let arch = dir.path().join("a.asd");
    std::fs::write(&arch, encode(&a).unwrap()).unwrap();
    let out = dir.path().join("s.jsonl");
    let (code, env) = run(&["archive-statements", "--archive", arch.to_str().unwrap(), "--out", out.to_str().unwrap()]);
    assert_ne!(code, 0);
    assert_eq!(env["payload"]["code"], "reconstruction-refused", "{env}");
    assert!(!out.exists());
}
