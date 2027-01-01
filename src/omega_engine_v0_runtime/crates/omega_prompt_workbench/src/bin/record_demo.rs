//! Writes the recorded demo bundle: the supplier example prepared offline with
//! a fixed injected time and nonce, the four recorded fixture replies checked,
//! and the package for the correct one. No model runs, no network, no clock.
//!
//! Usage: `record_demo <output-directory> [--commit <sha>] [--now <rfc3339>]`.
//! `--commit` names the code commit the recording was made from and `--now` the
//! recording time; both are written into the bundle's `recorded` object and the
//! time is the run's injected clock. Writes `recorded_bundle.json` and
//! `recorded_package.zip`. Operads come from a committed engine-mined fixture
//! (`tests/fixtures/supplier_operads.json`); regenerate that file with the
//! engine's miner to refresh it. AuthorityEffect: None.

use omega_prompt_workbench::check::{check, CheckRequest, Origin};
use omega_prompt_workbench::prepare::{prepare, Analyzer, Mode, PrepareEnv, PrepareRequest};
use omega_prompt_workbench::util::{canonical_file_bytes, sha256_hex};
use omega_prompt_workbench::{package, receipt, FamilyChoice, RUN_SCHEMA};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const SEED: &str = "Recommend the best supplier for 100 laptops. A costs $900 each and can deliver in 20 days. B costs $970 each and can deliver in 10 days. The budget is $100,000 and we need them in 14 days. Keep the answer short and don't make up missing details.";
const OPERADS: &str =
    include_str!("../../../tests/omega_prompt_workbench/fixtures/supplier_operads.json");

struct Recorded;

impl Analyzer for Recorded {
    fn mine(&self, _text: &str) -> Value {
        serde_json::from_str(OPERADS).unwrap_or(Value::Null)
    }
}

fn fail(message: &str) -> ! {
    eprintln!("record_demo: {message}");
    std::process::exit(2)
}

fn flag(args: &[String], name: &str) -> Option<String> {
    let at = args.iter().position(|a| a == name)?;
    Some(
        args.get(at + 1)
            .cloned()
            .unwrap_or_else(|| fail(&format!("{name} needs a value"))),
    )
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(dir) = args.first().filter(|a| !a.starts_with("--")).cloned() else {
        fail("usage: record_demo <output-directory> [--commit <sha>] [--now <rfc3339>]");
    };
    let commit = flag(&args, "--commit").unwrap_or_else(|| "not stated".to_owned());
    let now = flag(&args, "--now").unwrap_or_else(|| "2026-11-05T00:00:00Z".to_owned());
    let env = PrepareEnv {
        run_id: "00000000000000000000000000000001".to_owned(),
        nonce: "00000000000000000000000000000002".to_owned(),
        now: now.clone(),
        mode_granted: Mode::Offline,
        mode_reason: "recorded demo: no model is called".to_owned(),
        healthy_catalog: Vec::new(),
        parent: None,
        engine_version: format!(
            "omega_prompt_workbench/{} record_demo",
            env!("CARGO_PKG_VERSION")
        ),
        catalog_versions: BTreeMap::from([(
            "prompt_operads".to_owned(),
            "recorded fixture".to_owned(),
        )]),
    };
    let req = PrepareRequest {
        seed: SEED.to_owned(),
        family: FamilyChoice::Auto,
        apply_ops: Vec::new(),
        parent_run: None,
        mode: Mode::Offline,
    };
    let base = prepare(&req, &env, &Recorded).unwrap_or_else(|e| fail(&e.message));
    let mut reports = serde_json::Map::new();
    let mut receipts = serde_json::Map::new();
    let mut correct = base.clone();
    for name in [
        "recorded_correct",
        "recorded_wrong_total",
        "recorded_wrong_deadline",
        "recorded_self_approval",
    ] {
        let creq = CheckRequest {
            raw_reply: None,
            fixture: Some(name.to_owned()),
            origin: Origin::UserPasted,
            served_by: None,
            requested_model: None,
        };
        let report = check(&base, &creq).unwrap_or_else(|e| fail(&e.message));
        let mut run = base.clone();
        run.attach_check(report.clone());
        receipts.insert(name.to_owned(), receipt(&run));
        reports.insert(
            name.to_owned(),
            serde_json::to_value(&report).unwrap_or(Value::Null),
        );
        if name == "recorded_correct" {
            correct = run;
        }
    }
    let pkg = package(&correct).unwrap_or_else(|e| fail(&e.message));
    let bundle = json!({
        "schema_version": RUN_SCHEMA,
        "authority_effect": "None",
        "origin": "recorded_fixture",
        "banner": "Recorded example: produced offline by the engine code with a fixed time and nonce; no model ran.",
        "recorded": {
            "engine_commit": commit,
            "recorded_at": now,
            "note": "Made by the record_demo binary of omega_prompt_workbench: the supplier example prepared offline, the four recorded fixture replies checked, and the package built from the correct one. The operads come from a committed engine-mined fixture. No model ran and no network was used.",
        },
        "seed_text": SEED,
        "default_fixture": "recorded_correct",
        "prepare": base.to_wire_value(),
        "checks": Value::Object(reports),
        "receipts": Value::Object(receipts),
        "package": {
            "built_from": "recorded_correct",
            "manifest": pkg.manifest_value(),
            "zip_file": "recorded_package.zip",
            "zip_sha256": sha256_hex(&pkg.zip),
        },
    });
    let out = std::path::Path::new(&dir);
    if let Err(e) = std::fs::create_dir_all(out) {
        fail(&format!("cannot create {dir}: {e}"));
    }
    if let Err(e) = std::fs::write(
        out.join("recorded_bundle.json"),
        canonical_file_bytes(&bundle),
    ) {
        fail(&format!("cannot write the bundle: {e}"));
    }
    if let Err(e) = std::fs::write(out.join("recorded_package.zip"), &pkg.zip) {
        fail(&format!("cannot write the package: {e}"));
    }
    println!("wrote {dir}/recorded_bundle.json and {dir}/recorded_package.zip");
}
