//! JSONL bridge for the procurement A/B experiment. No network or model calls.
use omega_prompt_workbench::util::sha256_hex;
use omega_prompt_workbench::{
    check, prepare, Analyzer, CheckRequest, FamilyChoice, Mode, Origin, PrepareEnv, PrepareRequest,
    Run,
};
use omega_symbol_game_runtime::{
    catalog::{Catalog, CATALOG_JSON},
    mine,
};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};

struct Native(Catalog);
impl Analyzer for Native {
    fn mine(&self, text: &str) -> Value {
        let clauses = mine::clauses(text, &self.0);
        let witnesses = mine::witnesses(text, &clauses, &self.0);
        mine::operad(text, &clauses, &witnesses, &self.0)
    }
}
fn execute(v: Value, analyzer: &Native) -> Result<Value, String> {
    if v["command"] == "check" {
        let run = Run::from_store_value(&v["run"]).map_err(|e| e.message)?;
        let raw = v["reply"].as_str().ok_or("missing reply")?;
        let report = check(
            &run,
            &CheckRequest {
                raw_reply: Some(raw.into()),
                fixture: None,
                origin: Origin::UserPasted,
                served_by: None,
                requested_model: None,
            },
        )
        .map_err(|e| e.message)?;
        return serde_json::to_value(report).map_err(|e| e.to_string());
    }
    let id = v["id"].as_str().ok_or("missing id")?;
    let seed = v["seed_text"].as_str().ok_or("missing seed")?;
    let env = PrepareEnv {
        run_id: sha256_hex(format!("ab-run:{id}").as_bytes())[..32].into(),
        nonce: sha256_hex(format!("ab-nonce:{id}").as_bytes())[..32].into(),
        now: "2026-11-08T00:00:00Z".into(),
        mode_granted: Mode::Offline,
        mode_reason: "A/B prompt preparation; no provider call".into(),
        healthy_catalog: vec![],
        parent: None,
        engine_version: format!(
            "omega_prompt_workbench/{} ab_workbench",
            env!("CARGO_PKG_VERSION")
        ),
        catalog_versions: BTreeMap::from([(
            "prompt_operads".into(),
            analyzer.0.schema_version.clone(),
        )]),
    };
    let run = prepare(
        &PrepareRequest {
            seed: seed.into(),
            family: FamilyChoice::Auto,
            apply_ops: vec![],
            parent_run: None,
            mode: Mode::Offline,
        },
        &env,
        analyzer,
    )
    .map_err(|e| e.message)?;
    // Expose the actual procurement field contract, even on extraction misses,
    // so baseline A always receives the same procurement schema text.
    let inputs = omega_prompt_workbench::prompts::PromptInputs {
        family: if run.family.id == omega_prompt_workbench::tiered::FAMILY {
            omega_prompt_workbench::tiered::FAMILY
        } else {
            omega_prompt_workbench::PROCUREMENT_FAMILY
        },
        task_id: &run.task_id,
        input_digest: &run.input_digest,
        seed_used: seed,
        procurement: run.family.procurement.as_ref(),
        tiered: run.family.tiered.as_ref(),
        unresolved: &[],
        ops: &[],
        declared_tail: "",
    };
    let mut contract = omega_prompt_workbench::prompts::contract(&inputs);
    // This experiment always supplies both constraints, including on OOD seeds.
    if run.family.id != omega_prompt_workbench::tiered::FAMILY {
        contract["fields"]["options"][0]["deadline_met_by_quote"] = json!("boolean");
        contract["fields"]["options"][0]["subtotal_within_budget"] = json!("boolean");
    }
    let fields = omega_prompt_workbench::prompts::procurement_format(&inputs);
    Ok(
        json!({"id": id, "run": run.to_store_value(), "baseline_contract": contract, "baseline_fields": fields, "contract_rules": format!("{}{}", omega_prompt_workbench::prompts::PROCUREMENT_RULES, if run.family.id == omega_prompt_workbench::tiered::FAMILY { omega_prompt_workbench::tiered::CONTRACT_RULES } else { "" })}),
    )
}
fn main() {
    let analyzer = Native(Catalog::parse(CATALOG_JSON).expect("native catalog"));
    for line in io::stdin().lock().lines() {
        let output = line
            .map_err(|e| e.to_string())
            .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
            .and_then(|v| execute(v, &analyzer));
        println!("{}", output.unwrap_or_else(|e| json!({"error": e})));
    }
}
