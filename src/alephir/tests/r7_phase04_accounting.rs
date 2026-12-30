//! ALEPHIR_REFACTOR_004 regressions: full-cost accounting (`aleph-ir account`)
//! and pre-expansion budgeting in `aleph-ir-subst-verify`.
//!
//! The tests drive the two binaries as a caller would, so the same file
//! runs against the pre-repair tree (where `account` does not exist and the
//! budget is checked only after expansion). That is the "before" evidence in
//! the receipt.
//!
//! AuthorityEffect: None.

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "aleph_r7_{}_{}_{name}",
        std::process::id(),
        Instant::now().elapsed().as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, bytes).unwrap();
}

/// Canonical JSON: sorted keys (serde_json's default map), compact, UTF-8.
fn canonical(value: &Value) -> String {
    serde_json::to_string(value).unwrap()
}

fn sealed_receipt(mut body: Map<String, Value>) -> Value {
    body.remove("receipt_sha256");
    let digest = sha256_hex(canonical(&Value::Object(body.clone())).as_bytes());
    body.insert("receipt_sha256".into(), Value::String(digest));
    Value::Object(body)
}

const TOOLCHAIN: &str = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit 0, Release)";

fn receipt_body(archive_sha: &str) -> Map<String, Value> {
    let v = json!({
        "schema": "aleph_ir.replay-receipt/v1",
        "authority_effect": "None",
        "payload_sha256": archive_sha,
        "left": "Corpus.foo",
        "right": "Corpus.bar",
        "relation": "propositional equality",
        "verify_class": "proved-propositional",
        "kernel_checked": true,
        "policy_checked": true,
        "edge_promoted": true,
        "axioms": ["propext"],
        "axiom_policy": "standard-mathematical",
        "toolchain": TOOLCHAIN,
        "checked_source_sha256": sha256_hex(b"Checked.lean"),
        "checked_log_sha256": sha256_hex(b"checked.log"),
        "verifier_sha256": sha256_hex(b"verify_replay.py"),
    });
    v.as_object().unwrap().clone()
}

struct Fixture {
    dir: PathBuf,
    manifest: Map<String, Value>,
    archive: Vec<u8>,
}

impl Fixture {
    /// A corpus of two `.lean` files, a literal JSONL incumbent, a decoder
    /// (shared) and a candidate archive (incremental) that is far smaller
    /// than the JSONL but larger than the `.lean` source.
    fn new(name: &str) -> Self {
        let dir = scratch(name);
        let src_a = "theorem foo : 1 + 1 = 2 := rfl\n".repeat(20);
        let src_b = "theorem bar : 2 + 2 = 4 := rfl\n".repeat(20);
        write(&dir.join("src/A.lean"), src_a.as_bytes());
        write(&dir.join("src/sub dir/B.lean"), src_b.as_bytes());
        write(&dir.join("src/notes.txt"), b"not lean, never counted");
        let jsonl = "{\"name\":\"x\",\"tree\":[\"@\",[\"c\",1],[\"c\",2]]}\n".repeat(400);
        write(&dir.join("literal.jsonl"), jsonl.as_bytes());
        let archive: Vec<u8> = (0..3000u32)
            .map(|i| (i.wrapping_mul(2654435761) >> 13) as u8)
            .collect();
        write(&dir.join("archive.bin"), &archive);
        write(
            &dir.join("decoder.py"),
            b"# decoder source\n".repeat(30).as_slice(),
        );
        write(&dir.join("rules.json"), b"[[\"hole\",\"a\"]]");
        let manifest = json!({
            "schema": "aleph_ir.account-manifest/v1",
            "mode": "M2",
            "source_root": "src",
            "literal_jsonl": "literal.jsonl",
            "archive": {"path": "archive.bin", "sha256": sha256_hex(&archive)},
            "shared_infrastructure": [{"path": "decoder.py", "role": "decoder"}],
            "incremental_corpus": [{"path": "rules.json", "role": "rule-dictionary"}],
            "claims": {"verified_mathematical_consolidation": false},
        });
        Self {
            dir,
            manifest: manifest.as_object().unwrap().clone(),
            archive,
        }
    }

    fn set(&mut self, key: &str, value: Value) -> &mut Self {
        self.manifest.insert(key.to_string(), value);
        self
    }

    fn run(&self, extra: &[&str]) -> (i32, Value) {
        let path = self.dir.join("manifest.json");
        write(
            &path,
            canonical(&Value::Object(self.manifest.clone())).as_bytes(),
        );
        let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
            .arg("account")
            .arg("--manifest")
            .arg(&path)
            .args(extra)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        let value = serde_json::from_str(text.trim()).unwrap_or(Value::Null);
        (out.status.code().unwrap_or(-1), value)
    }
}

fn assert_no_floats(v: &Value) {
    match v {
        Value::Number(n) => assert!(n.is_u64() || n.is_i64(), "float {n}"),
        Value::Array(a) => a.iter().for_each(assert_no_floats),
        Value::Object(o) => o.values().for_each(assert_no_floats),
        _ => {}
    }
}

fn payload(v: &Value) -> &Value {
    &v["payload"]
}

fn refusal_code(v: &Value) -> String {
    payload(v)["code"].as_str().unwrap_or("").to_string()
}

fn zlib9(bytes: &[u8]) -> u64 {
    let mut enc = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::new(9));
    enc.write_all(bytes).unwrap();
    enc.finish().unwrap().len() as u64
}

fn zstd19(bytes: &[u8]) -> u64 {
    zstd::stream::encode_all(bytes, 19).unwrap().len() as u64
}

fn source_concat(dir: &Path) -> Vec<u8> {
    // Sorted by relative path with '/' separators: "A.lean" < "sub dir/B.lean".
    let mut all = fs::read(dir.join("src/A.lean")).unwrap();
    all.extend(fs::read(dir.join("src/sub dir/B.lean")).unwrap());
    all
}

#[test]
fn account_emits_shared_incremental_and_source_baselines() {
    let fx = Fixture::new("baselines");
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 0, "{out}");
    let ledger = payload(&out);
    assert_eq!(out["outcome"], "accepted");
    assert_eq!(ledger["schema"], "aleph_ir.account-ledger/v1");
    let decoder = fs::metadata(fx.dir.join("decoder.py")).unwrap().len();
    let rules = fs::metadata(fx.dir.join("rules.json")).unwrap().len();
    let archive = fx.archive.len() as u64;
    assert_eq!(ledger["shared_infrastructure_bytes"], decoder);
    assert_eq!(ledger["incremental_corpus_bytes"], archive + rules);
    assert_eq!(ledger["total_bytes"], decoder + archive + rules);
    let src = source_concat(&fx.dir);
    let base = &ledger["source_baseline"];
    assert_eq!(base["status"], "measured");
    assert_eq!(base["file_count"], 2);
    assert_eq!(base["raw_bytes"], src.len() as u64);
    // Independently recomputed: per-file sum of compressed sizes.
    let a = fs::read(fx.dir.join("src/A.lean")).unwrap();
    let b = fs::read(fx.dir.join("src/sub dir/B.lean")).unwrap();
    assert_eq!(base["zlib9_concat_bytes"], zlib9(&src));
    assert_eq!(base["zstd19_concat_bytes"], zstd19(&src));
    assert_eq!(base["zlib9_per_file_bytes"], zlib9(&a) + zlib9(&b));
    assert_eq!(base["zstd19_per_file_bytes"], zstd19(&a) + zstd19(&b));
    // Exact integer ratios only; the archive loses to raw source here.
    assert_eq!(
        ledger["ratios"]["incremental_vs_source_raw"],
        json!([archive + rules, src.len() as u64])
    );
    assert_eq!(ledger["beats"]["incremental_vs_source_raw"], false);
    assert_eq!(ledger["beats"]["total_vs_source_raw"], false);
    // The JSONL incumbent is reported, but never alone.
    assert_eq!(ledger["beats"]["incremental_vs_literal_jsonl"], true);
    assert_eq!(ledger["verified_mathematical_consolidation"], false);
    assert_eq!(ledger["kolmogorov_claimed"], false);
    assert_no_floats(&out);
}

#[test]
fn tampered_archive_is_refused_exit_11() {
    let mut fx = Fixture::new("tamper");
    let mut bytes = fx.archive.clone();
    bytes[17] ^= 1;
    write(&fx.dir.join("archive.bin"), &bytes);
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "archive-digest-mismatch");
    // A declared digest on any other entry is checked too.
    write(&fx.dir.join("archive.bin"), &fx.archive);
    fx.set(
        "shared_infrastructure",
        json!([{"path": "decoder.py", "role": "decoder", "sha256": sha256_hex(b"other")}]),
    );
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "file-digest-mismatch");
}

#[test]
fn missing_source_baseline_is_refused_unless_reason_given() {
    let mut fx = Fixture::new("nosource");
    fx.manifest.remove("source_root");
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "source-baseline-missing");
    fx.set(
        "source_absent_reason",
        json!("stdlib Init: no source in corpus"),
    );
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(payload(&out)["source_baseline"]["status"], "absent");
    assert_eq!(
        payload(&out)["ratios"]["incremental_vs_source_raw"],
        Value::Null
    );
    // A source root without any .lean file is not a baseline.
    fx.manifest.remove("source_absent_reason");
    fs::create_dir_all(fx.dir.join("empty")).unwrap();
    fx.set("source_root", json!("empty"));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "source-baseline-empty");
}

#[test]
fn double_counted_or_hidden_entries_are_refused() {
    let mut fx = Fixture::new("dup");
    fx.set(
        "incremental_corpus",
        json!([{"path": "decoder.py", "role": "decoder-again"}]),
    );
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "duplicate-cost-entry");
    let mut fx = Fixture::new("missingfile");
    fx.set(
        "shared_infrastructure",
        json!([{"path": "nowhere.bin", "role": "decoder"}]),
    );
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "cost-entry-unreadable");
}

#[test]
fn verified_claim_needs_bound_receipt() {
    let mut fx = Fixture::new("receipt");
    let archive_sha = sha256_hex(&fx.archive);
    fx.set("mode", json!("M3"));
    fx.set("toolchain", json!(TOOLCHAIN));
    fx.set(
        "claims",
        json!({"verified_mathematical_consolidation": true}),
    );
    // No receipt.
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "replay-receipt-missing");

    let cases: Vec<(&str, Box<dyn Fn(&mut Map<String, Value>)>, bool)> = vec![
        ("ok", Box::new(|_| {}), true),
        (
            "replay-receipt-payload-mismatch",
            Box::new(|b| {
                b.insert("payload_sha256".into(), json!(sha256_hex(b"x")));
            }),
            true,
        ),
        (
            "replay-receipt-toolchain-mismatch",
            Box::new(|b| {
                b.insert("toolchain".into(), json!("Lean (version 4.34.0)"));
            }),
            true,
        ),
        (
            "replay-receipt-axiom-outside-allowlist",
            Box::new(|b| {
                b.insert("axioms".into(), json!(["propext", "Corpus.myAxiom"]));
            }),
            true,
        ),
        (
            "replay-receipt-axiom-outside-allowlist",
            Box::new(|b| {
                b.insert("axioms".into(), json!(["Fake.propext"]));
            }),
            true,
        ),
        (
            "replay-receipt-axiom-outside-allowlist",
            Box::new(|b| {
                b.insert("axioms".into(), json!(["sorryAx"]));
            }),
            true,
        ),
        (
            "replay-receipt-not-kernel-checked",
            Box::new(|b| {
                b.insert("policy_checked".into(), json!(false));
            }),
            true,
        ),
        (
            "replay-receipt-circular",
            Box::new(|b| {
                b.insert("right".into(), json!("Corpus.foo"));
            }),
            true,
        ),
        (
            "replay-receipt-relation",
            Box::new(|b| {
                b.insert("verify_class".into(), json!("specialized-agreement"));
            }),
            true,
        ),
        // Edited after sealing: digest no longer recomputes.
        (
            "replay-receipt-digest-mismatch",
            Box::new(|b| {
                b.insert("axioms".into(), json!([]));
            }),
            false,
        ),
    ];
    for (expected, edit, reseal) in cases {
        let mut body = receipt_body(&archive_sha);
        let receipt = if reseal {
            edit(&mut body);
            sealed_receipt(body)
        } else {
            let mut sealed = sealed_receipt(body).as_object().unwrap().clone();
            edit(&mut sealed);
            Value::Object(sealed)
        };
        write(&fx.dir.join("receipt.json"), canonical(&receipt).as_bytes());
        fx.set("replay_receipt", json!("receipt.json"));
        let (code, out) = fx.run(&[]);
        if expected == "ok" {
            // F01 (final repair): an integrity-consistent, self-sealed
            // receipt with every flag true still cannot verify.
            assert_eq!(code, 11, "{out}");
            assert_eq!(refusal_code(&out), "archive-verification-unavailable");
        } else {
            assert_eq!(code, 11, "{expected}: {out}");
            assert_eq!(refusal_code(&out), expected);
        }
    }
}

#[test]
fn verified_claim_refused_outside_m2_m3_and_m4_needs_loss_ledger() {
    let mut fx = Fixture::new("modes");
    fx.set(
        "claims",
        json!({"verified_mathematical_consolidation": true}),
    );
    for mode in ["M1", "M4", "M5"] {
        fx.set("mode", json!(mode));
        let (code, out) = fx.run(&[]);
        assert_eq!(code, 11, "{mode}: {out}");
        assert_eq!(refusal_code(&out), "verified-claim-mode");
    }
    fx.set(
        "claims",
        json!({"verified_mathematical_consolidation": false}),
    );
    fx.set("mode", json!("M4"));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "demand-ledger-missing");
    fx.set("demand", json!("dependency graph + axiom census"));
    fx.set("loss_ledger", json!(["proof bodies", "binder names"]));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 0, "{out}");
    fx.set("mode", json!("M5"));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(payload(&out)["reconstruction_credit"], "none");
    fx.set("mode", json!("M9"));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 11, "{out}");
    assert_eq!(refusal_code(&out), "unknown-mode");
}

/// A rule whose template repeats one hole `holes` times, applied to a
/// residual of `residual_nodes` nodes, expands to about holes x residual
/// nodes, while the archive itself stays small.
fn blowup_archive(dir: &Path, holes: usize, residual_nodes: usize) -> (PathBuf, PathBuf) {
    let mut template = json!(["hole", "x"]);
    for _ in 1..holes {
        template = json!(["@", template, ["hole", "x"]]);
    }
    let mut residual = json!(["c", 0, []]);
    for i in 1..residual_nodes {
        residual = json!(["@", residual, ["nat", i]]);
    }
    let archive = json!({
        "schema": "aleph_ir.subst-exp/v1",
        "authority_effect": "None",
        "encoding": "subst",
        "declaration_count": 1,
        "rules": [template],
        "declarations": [{
            "schema_version": 1, "module": "M", "source_file": "f.lean",
            "name": "n", "kind": "theorem", "level_params": [],
            "type": {"r": 0, "res": [residual]}, "body": null,
            "type_binders": [], "body_binders": [], "deps_type": [],
            "deps_body": [], "extra": {}
        }]
    });
    let a = dir.join("archive.json");
    let r = dir.join("reference.jsonl");
    write(&a, canonical(&archive).as_bytes());
    write(&r, b"");
    (a, r)
}

/// The 1900-deep fixtures are built, serialized and dropped recursively by
/// serde_json; a debug build overflows the 2 MiB test-thread stack
/// (ALEPHIR_REFACTOR_006: `cargo test -j 1` aborted on main too).
fn on_deep_fixture_stack(body: fn()) {
    let stack = if cfg!(debug_assertions) {
        64 << 20
    } else {
        8 << 20
    };
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(body)
        .expect("spawn")
        .join()
        .expect("test body");
}

#[test]
fn subst_verify_refuses_before_expansion() {
    on_deep_fixture_stack(subst_verify_refuses_before_expansion_body);
}

fn subst_verify_refuses_before_expansion_body() {
    let dir = scratch("blowup");
    // Template depth is bounded by the JSON depth limit (2048), so the
    // expansion is ~2000 holes x ~2000-node residual x a few nodes each
    // = tens of millions of nodes: over the 100M default would take a lot
    // of memory; with --node-budget the pre-check must refuse at once.
    let (a, r) = blowup_archive(&dir, 1900, 1900);
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir-subst-verify"))
        .args([
            "--archive",
            a.to_str().unwrap(),
            "--reference",
            r.to_str().unwrap(),
        ])
        .args(["--node-budget", "1000000"])
        .output()
        .unwrap();
    let elapsed = start.elapsed();
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["reasons"], json!(["expansion-budget"]), "{report}");
    assert_eq!(report["expanded_nodes_before_refusal"], 0, "{report}");
    assert!(elapsed < Duration::from_secs(20), "took {elapsed:?}");
    assert_eq!(report["kernel_replay"], false);
}

#[test]
fn subst_verify_budget_counts_exact_expansion() {
    let dir = scratch("exact");
    // ["@",["@",h,h],h] with a 1-node... use the generator: 3 holes,
    // residual of 1 node ["c",0,[]] (array 1 + "c" 1 + 0 1 + [] 1 = 4).
    let (a, r) = blowup_archive(&dir, 3, 1);
    let decoded_nodes = {
        // ["@",["@",R,R],R]: outer 1+"@"1 + inner (1+"@"1+4+4) + 4 = 16
        16u64
    };
    for (budget, expect_ok) in [(decoded_nodes - 1, false), (decoded_nodes, true)] {
        let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir-subst-verify"))
            .args([
                "--archive",
                a.to_str().unwrap(),
                "--reference",
                r.to_str().unwrap(),
            ])
            .args(["--node-budget", &budget.to_string()])
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        let reasons = report["reasons"].clone();
        if expect_ok {
            // Decodes; then fails only on count (reference is empty).
            assert_eq!(reasons, json!(["count-mismatch"]), "{report}");
        } else {
            assert_eq!(reasons, json!(["expansion-budget"]), "{report}");
        }
    }
}

#[test]
fn subst_verify_default_budget_refuses_wide_blowup() {
    on_deep_fixture_stack(subst_verify_default_budget_refuses_wide_blowup_body);
}

fn subst_verify_default_budget_refuses_wide_blowup_body() {
    // 329 KB archive whose expansion is ~197M nodes (> the 100M default).
    // Before the repair the decoder built the expansion first; under a
    // 4 GB address-space cap it aborted on allocation (receipt).
    let dir = scratch("wide");
    let mut template = json!(["hole", "x"]);
    for _ in 1..1900 {
        template = json!(["@", template, ["hole", "x"]]);
    }
    let mut leaf = vec![json!("str")];
    leaf.extend((0..50).map(|i| json!(i)));
    let leaf = Value::Array(leaf);
    let mut residual = json!(["c", 0, []]);
    for _ in 1..1900 {
        residual = json!(["@", residual, leaf.clone()]);
    }
    let archive = json!({
        "schema": "aleph_ir.subst-exp/v1", "authority_effect": "None",
        "encoding": "subst", "declaration_count": 1, "rules": [template],
        "declarations": [{"schema_version": 1, "module": "M", "source_file": "f.lean",
            "name": "n", "kind": "theorem", "level_params": [],
            "type": {"r": 0, "res": [residual]}, "body": null,
            "type_binders": [], "body_binders": [], "deps_type": [],
            "deps_body": [], "extra": {}}]
    });
    let a = dir.join("archive.json");
    let r = dir.join("reference.jsonl");
    write(&a, canonical(&archive).as_bytes());
    write(&r, b"");
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir-subst-verify"))
        .args([
            "--archive",
            a.to_str().unwrap(),
            "--reference",
            r.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["reasons"], json!(["expansion-budget"]), "{report}");
    assert_eq!(report["expanded_nodes_before_refusal"], 0);
    assert!(start.elapsed() < Duration::from_secs(20));
}

/// F01/F02 negative controls (final repair). Each receipt is sealed with a
/// recomputed digest and passes integrity; none may verify.
#[test]
fn f02_negative_controls_never_verify() {
    // (a) receipt for an unrelated declaration pair, bound to this archive.
    // (b) receipt bound to an unrelated archive.
    // (c) one-node mutation of the archive, then archive digest and receipt
    //     payload digest recomputed.
    // (d) receipt naming one transformation of an archive holding two.
    let mut fx = Fixture::new("f02");
    fx.set("mode", json!("M3"));
    fx.set("toolchain", json!(TOOLCHAIN));
    let archive_sha = sha256_hex(&fx.archive);
    let mut cases: Vec<(&str, Map<String, Value>, Option<Vec<u8>>, &str)> = Vec::new();
    let mut a = receipt_body(&archive_sha);
    a.insert("left".into(), json!("Unrelated.x"));
    a.insert("right".into(), json!("Unrelated.y"));
    cases.push((
        "unrelated-pair",
        a,
        None,
        "archive-verification-unavailable",
    ));
    let b = receipt_body(&sha256_hex(b"some other archive"));
    cases.push((
        "unrelated-archive",
        b,
        None,
        "replay-receipt-payload-mismatch",
    ));
    let mut mutated = fx.archive.clone();
    mutated[0] ^= 1;
    let c = receipt_body(&sha256_hex(&mutated));
    cases.push((
        "mutated-resealed",
        c,
        Some(mutated),
        "archive-verification-unavailable",
    ));
    let mut d = receipt_body(&archive_sha);
    d.insert("note".into(), json!("covers transformation 1 of 2"));
    cases.push(("one-of-two", d, None, "archive-verification-unavailable"));
    for (name, body, archive, expected) in cases {
        let bytes = archive.unwrap_or_else(|| fx.archive.clone());
        write(&fx.dir.join("archive.bin"), &bytes);
        fx.set(
            "archive",
            json!({"path": "archive.bin", "sha256": sha256_hex(&bytes)}),
        );
        write(
            &fx.dir.join("receipt.json"),
            canonical(&sealed_receipt(body)).as_bytes(),
        );
        fx.set("replay_receipt", json!("receipt.json"));
        fx.set(
            "claims",
            json!({"verified_mathematical_consolidation": true}),
        );
        let (code, out) = fx.run(&[]);
        assert_eq!(code, 11, "{name}: {out}");
        assert_eq!(refusal_code(&out), expected, "{name}");
        // Without the claim the account is accepted and still unverified.
        fx.set(
            "claims",
            json!({"verified_mathematical_consolidation": false}),
        );
        let (code, out) = fx.run(&[]);
        if expected == "archive-verification-unavailable" {
            assert_eq!(code, 0, "{name}: {out}");
            let ledger = payload(&out);
            assert_eq!(ledger["verified_mathematical_consolidation"], false);
            assert_eq!(ledger["replay_receipt"]["authority"], "integrity-only");
        } else {
            assert_eq!(code, 11, "{name}: {out}");
        }
    }
}

/// F03: receipts are charged; costs are declared, not complete; mode
/// semantics are reported unchecked.
#[test]
fn f03_cost_classes_and_mode_semantics() {
    let mut fx = Fixture::new("f03");
    let archive_sha = sha256_hex(&fx.archive);
    fx.set("toolchain", json!(TOOLCHAIN));
    let receipt = canonical(&sealed_receipt(receipt_body(&archive_sha)));
    write(&fx.dir.join("receipt.json"), receipt.as_bytes());
    fx.set("replay_receipt", json!("receipt.json"));
    let (code, out) = fx.run(&[]);
    assert_eq!(code, 0, "{out}");
    let ledger = payload(&out);
    let rules = fs::metadata(fx.dir.join("rules.json")).unwrap().len();
    assert_eq!(
        ledger["incremental_corpus_bytes"],
        fx.archive.len() as u64 + rules + receipt.len() as u64
    );
    let classes = &ledger["cost_classes"];
    assert_eq!(classes["declared_by"], "caller-manifest");
    assert_eq!(classes["declared_package_complete"], false);
    assert_eq!(classes["declared_artifact_bytes"], ledger["total_bytes"]);
    assert_eq!(classes["reconstruction_complete"]["status"], "unchecked");
    assert_eq!(classes["reconstruction_complete"]["bytes"], Value::Null);
    assert_eq!(classes["verification_complete"]["status"], "unavailable");
    for mode in ["M1", "M4"] {
        fx.set("mode", json!(mode));
        fx.set("demand", json!("dependency graph"));
        fx.set("loss_ledger", json!(["proof bodies"]));
        let (code, out) = fx.run(&[]);
        assert_eq!(code, 0, "{mode}: {out}");
        let sem = &payload(&out)["mode_semantics"];
        assert_eq!(sem["mode_declared_only"], true);
        assert_eq!(sem["reconstruction_checked"], false);
        assert_eq!(sem["demand_preservation_checked"], false);
    }
}
