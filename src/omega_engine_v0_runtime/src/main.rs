//! `omega-v0` CLI entrypoint for the live/dry-run Omega Engine V0 runtime.
//!
//! Commands:
//!   omega-v0 roster [--roster PATH]
//!   omega-v0 run [--dry-run | --live] [--allow-paid] [--max-microusd 250000]
//!                [--max-calls 12] [--max-tokens 100000]
//!                [--preset retinue_v1] [--prompt-family NAME] [--prompt TEXT] [--claim-id c1]
//!                [--claim-stmt "(x+1)**2 == x**2 + 2*x + 1"]
//!                [--out-dir DIR]
//!   omega-v0 quip-pilot --items FILE.tsv --out FILE.jsonl --model KEY [--allow-paid]
//!                [--max-microusd 250000] [--readings 5] [--shard I/N] [--max-output-tokens 3000]
//! AuthorityEffect: None.

mod config;
mod openrouter;
mod quip_pilot;
mod secrets;
mod store;

use std::collections::BTreeMap;
use std::path::PathBuf;

use _v0::app::barn::BarnEnvelope;
use _v0::app::controller::{run_round, RoundInput};
use _v0::app::fake::FakeModelPort;
use _v0::app::forge::{ForgeConfig, ForgeSeats};
use _v0::app::ports::{BuiltinCheckerRouter, ControlledModel, ModelPort, Seat};
use _v0::domain::antibody::AntibodyLedger;
use _v0::domain::budget::BudgetAccountant;
use _v0::domain::roster::CostClass;
use _v0::domain::stage_graph::default_white_barn_graph;
use _v0::domain::state::{Budget, RoundState};
use _v0::domain::template::{OutputContract, SeatRole};
use _v0::domain::verification::{
    Claim, HostChecker, RationalIdentityChecker, VerificationRequest, Witness,
};
use _v0::symbol_wire::AntibodyRegistry;
use _v0::white_barn::Arrival;

use crate::config::{load_roster, load_template};
use crate::openrouter::{LiveHttpModelPort, DEFAULT_MAX_MICROUSD};
use crate::secrets::{key_name_for_provider, load_secret, SecretString};
use crate::store::write_run_artifacts;

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn repo_root() -> PathBuf {
    crate_dir()
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn execute_with_port<M: ModelPort>(
    port: M,
    run_id: &str,
    prompt: &str,
    claim_id: &str,
    claim_stmt: &str,
    use_checker: bool,
    preset_name: &str,
    prompt_family: &str,
    loaded: &config::LoadedRoster,
    max_calls: u64,
    max_tokens: u64,
    out_dir: &PathBuf,
    secrets_for_redact: &[&SecretString],
) -> Result<(), String> {
    let preset = loaded
        .roster
        .preset(preset_name)
        .map_err(|e| format!("preset {preset_name}: {e}"))?;
    let get_seat = |name: &str| -> Result<Seat, String> {
        let key = preset
            .get(name)
            .ok_or_else(|| format!("preset {preset_name} missing seat {name}"))?;
        Ok(Seat::new(name, key.key()))
    };
    let hella_seat = get_seat("hella")?;
    let mut begemot_seat = get_seat("begemot")?;
    if let Ok(alt) = get_seat("begemot_alt") {
        begemot_seat = begemot_seat.with_alternatives(vec![alt.model_id]);
    }
    let seats = ForgeSeats {
        begemot: begemot_seat,
        koroviev: get_seat("koroviev")?,
        woland: get_seat("woland")?,
    };

    let tdir = crate_dir().join("templates");
    let tpl_hella = load_template(
        &tdir.join("hella_v1.md"),
        "hella_v1",
        SeatRole::Intake,
        "hella",
        true,
        &[],
        OutputContract::FreeForm,
    )?;
    let hella_prompt = tpl_hella
        .render(&BTreeMap::new(), &[])
        .map_err(|e| format!("render hella_v1: {e}"))?;
    let tpl_ctor = if use_checker {
        load_template(
            &tdir.join("begemot_v1.md"),
            "begemot_v1",
            SeatRole::Constructor,
            "begemot",
            false,
            &["PROBLEM", "CLAIM_ID", "CLAIM_STATEMENT"],
            OutputContract::AssertClaim,
        )?
    } else {
        load_template(
            &tdir.join("begemot_open_v1.md"),
            "begemot_open_v1",
            SeatRole::Constructor,
            "begemot",
            false,
            &["PROBLEM"],
            OutputContract::FreeForm,
        )?
    };
    let tpl_opp = load_template(
        &tdir.join("koroviev_v1.md"),
        "koroviev_v1",
        SeatRole::Opposer,
        "koroviev",
        true,
        &["ANTIBODY_CONSTRAINTS"],
        OutputContract::NumberedOpposition,
    )?;
    let tpl_adj = load_template(
        &tdir.join("woland_v1.md"),
        "woland_v1",
        SeatRole::Adjudicator,
        "woland",
        true,
        &[],
        OutputContract::AdvisoryDisposition,
    )?;

    let ctor_vals = if use_checker {
        BTreeMap::from([
            ("PROBLEM".to_string(), prompt.to_string()),
            ("CLAIM_ID".to_string(), claim_id.to_string()),
            ("CLAIM_STATEMENT".to_string(), claim_stmt.to_string()),
        ])
    } else {
        BTreeMap::from([("PROBLEM".to_string(), prompt.to_string())])
    };
    let ctor_prompt = tpl_ctor
        .render(&ctor_vals, &[])
        .map_err(|e| format!("render {}: {e}", tpl_ctor.id()))?;

    let opp_vals = BTreeMap::from([(
        "ANTIBODY_CONSTRAINTS".to_string(),
        "(none active)".to_string(),
    )]);
    let opp_prompt = tpl_opp
        .render(&opp_vals, &[])
        .map_err(|e| format!("render koroviev_v1: {e}"))?;
    let adj_prompt = tpl_adj
        .render(&BTreeMap::new(), &[])
        .map_err(|e| format!("render woland_v1: {e}"))?;

    let id_checker = RationalIdentityChecker;
    let req_owned = if use_checker {
        Some(VerificationRequest::new(
            claim_id,
            Claim::RationalIdentity {
                statement: claim_stmt.to_string(),
            },
            Some(Witness::RationalIdentity {
                statement: claim_stmt.to_string(),
            }),
            id_checker.name(),
            id_checker.version(),
            id_checker.config_hash(),
        ))
    } else {
        None
    };

    let state = RoundState {
        round_id: 1,
        prompt: prompt.to_string(),
        operons: Vec::new(),
        dead_ends: Vec::new(),
        antibodies: Vec::new(),
        portfolio: Default::default(),
        budget: Budget {
            max_calls,
            max_cost_units: 100,
            spent_calls: 0,
            spent_cost_units: 0,
        },
        mutagens: Vec::new(),
        sanctuary: Vec::new(),
        stage_antibodies: BTreeMap::new(),
    };

    let mut model = ControlledModel::new(port);
    let checker = BuiltinCheckerRouter;
    let mut acc = BudgetAccountant::new(max_calls, 100, max_tokens);
    let mut ledger = AntibodyLedger::new();
    let wire_abs = AntibodyRegistry::seeded();

    let origin = model.execution_origin();
    let out = run_round(
        RoundInput {
            run_id,
            prompt_family,
            parent_trace_sha256: None,
            envelope: BarnEnvelope {
                arrival: Arrival::Slip(prompt.to_string()),
                candidate_origin: origin,
                state,
                stages: default_white_barn_graph(),
                roster: loaded.roster.clone(),
                preset_name: preset_name.to_string(),
                prior_generator: None,
            },
            demand: None,
            wire_antibodies: &wire_abs,
            hella_seat: &hella_seat,
            hella_base_prompt: &hella_prompt,
            hella_template_sha256: tpl_hella.sha256(),
            constructor_base_prompt: &ctor_prompt,
            constructor_template_sha256: tpl_ctor.sha256(),
            opposer_base_prompt: &opp_prompt,
            opposer_template_sha256: tpl_opp.sha256(),
            woland_base_prompt: &adj_prompt,
            woland_template_sha256: tpl_adj.sha256(),
            requested_layer: 1,
            seats: &seats,
            forge_config: ForgeConfig::default(),
            verification_request: req_owned.as_ref(),
            signed_graph: None,
            antibody_cap: 5,
            stalled: false,
        },
        &mut model,
        &checker,
        &mut acc,
        &mut ledger,
    )
    .map_err(|e| format!("{e}"))?;

    write_run_artifacts(out_dir, &out, &ledger, secrets_for_redact)?;
    println!(
        "run={run_id} origin={origin:?} hella={:?} terminal={:?} door={:?} calls={} tokens={} antibodies={} learning_candidates={} out={}",
        out.hella.decision,
        out.sieve.as_ref().map(|s| s.gate.terminal),
        out.sieve.as_ref().map(|s| s.route_door),
        out.trace.budget.spent_calls,
        out.trace.budget.spent_token_units,
        out.trace.antibodies_captured.len(),
        out.learning_candidates.len(),
        out_dir.display()
    );
    Ok(())
}

fn quip_pilot_command(args: &[String], loaded: &config::LoadedRoster) -> Result<(), String> {
    let need = |flag: &str| arg_val(args, flag).ok_or_else(|| format!("{flag} is required"));
    let number = |flag: &str, default: u64| match arg_val(args, flag) {
        Some(v) => v.parse::<u64>().map_err(|_| format!("{flag} must be a whole number")),
        None => Ok(default),
    };
    let model = need("--model")?;
    let mut meta = loaded.meta_by_key.get(&model).cloned().ok_or_else(|| format!("unknown model key {model}"))?;
    meta.max_output_tokens = number("--max-output-tokens", 3000)?;
    let text = std::fs::read_to_string(need("--items")?).map_err(|e| e.to_string())?;
    let shard = arg_val(args, "--shard").unwrap_or_else(|| "0/1".into());
    let (i, n) = shard
        .split_once('/')
        .and_then(|(i, n)| Some((i.parse::<usize>().ok()?, n.parse::<usize>().ok()?)))
        .filter(|(i, n)| i < n)
        .ok_or("--shard must be I/N with I < N")?;
    let items: Vec<_> = quip_pilot::parse_items(&text)?
        .into_iter()
        .enumerate()
        .filter(|(j, _)| j % n == i)
        .map(|(_, item)| item)
        .collect();
    let mut keys = BTreeMap::new();
    if let Some(name) = key_name_for_provider(&meta.provider) {
        if let Some(secret) = load_secret(Some(&repo_root().join(".env")), name) {
            keys.insert(meta.provider.clone(), secret);
        }
    }
    let mut port = LiveHttpModelPort {
        meta_by_key: BTreeMap::from([(model.clone(), meta)]),
        keys_by_provider: keys,
        allow_paid: args.iter().any(|a| a == "--allow-paid"),
        max_microusd: number("--max-microusd", DEFAULT_MAX_MICROUSD)?,
        spent_microusd: 0,
        timeout_secs: 90,
        temperature_milli: 0,
        reasoning_off: false,
        save_partial: false,
    };
    let readings = number("--readings", 5)? as usize;
    let off = quip_pilot::ReasoningOff::parse(&arg_val(args, "--reasoning-off").unwrap_or_else(|| "judge".into()))?;
    let (ok, failed) = quip_pilot::run(&mut port, &model, &items, readings, off, &PathBuf::from(need("--out")?))?;
    println!("measured {ok}, failed {failed}, spent {} micro-USD", port.spent_microusd);
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("help");
    let roster_path = arg_val(&args, "--roster")
        .map(PathBuf::from)
        .unwrap_or_else(|| crate_dir().join("config").join("roster.conf"));

    let loaded = match load_roster(&roster_path) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    };

    match cmd {
        "roster" => {
            println!(
                "Loaded roster: {} ({} models)",
                roster_path.display(),
                loaded.meta_by_key.len()
            );
            for (k, m) in &loaded.meta_by_key {
                let tier = if m.cost_class == CostClass::Free {
                    "free"
                } else {
                    "paid"
                };
                println!("  {tier:<5} {k:<32} -> {}", m.slug);
            }
            if let Ok(p) = loaded.roster.preset("retinue_v1") {
                println!("Preset retinue_v1 OK (22 employees + begemot_alt):");
                for (seat, key) in p {
                    println!("  {seat:<14} = {}", key.key());
                }
            }
        }
        "run" => {
            let live = args.iter().any(|a| a == "--live");
            let allow_paid = args.iter().any(|a| a == "--allow-paid");
            let max_microusd: u64 = arg_val(&args, "--max-microusd")
                .and_then(|s| s.parse().ok())
                .unwrap_or(DEFAULT_MAX_MICROUSD);
            let max_calls: u64 = arg_val(&args, "--max-calls")
                .and_then(|s| s.parse().ok())
                .unwrap_or(12);
            let max_tokens: u64 = arg_val(&args, "--max-tokens")
                .and_then(|s| s.parse().ok())
                .unwrap_or(100_000);
            let preset_name = arg_val(&args, "--preset").unwrap_or_else(|| "retinue_v1".into());
            let prompt_family =
                arg_val(&args, "--prompt-family").unwrap_or_else(|| "omega_prompt".into());
            let no_checker = args.iter().any(|a| a == "--no-checker");
            let use_checker = !no_checker;
            let claim_id = arg_val(&args, "--claim-id").unwrap_or_else(|| "c1".into());
            let claim_stmt = arg_val(&args, "--claim-stmt")
                .unwrap_or_else(|| "(x + 1)**2 == x**2 + 2*x + 1".into());
            let prompt = if let Some(pf) = arg_val(&args, "--prompt-file") {
                match std::fs::read_to_string(&pf) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("error reading --prompt-file {pf}: {e}");
                        std::process::exit(1);
                    }
                }
            } else {
                arg_val(&args, "--prompt")
                    .unwrap_or_else(|| format!("Verify the rational identity {claim_stmt}"))
            };
            let out_dir = arg_val(&args, "--out-dir")
                .map(PathBuf::from)
                .unwrap_or_else(|| crate_dir().join("runs").join("latest"));
            let run_id = arg_val(&args, "--run-id").unwrap_or_else(|| "run-001".into());

            let res = if live {
                let env_path = repo_root().join(".env");
                let mut redact_keys = Vec::new();
                for prov in ["openrouter", "nvidia", "gemini"] {
                    if let Some(kname) = key_name_for_provider(prov) {
                        if let Some(sec) = load_secret(Some(&env_path), kname) {
                            redact_keys.push(sec);
                        }
                    }
                }
                let mut keys = BTreeMap::new();
                for prov in ["openrouter", "nvidia", "gemini"] {
                    if let Some(kname) = key_name_for_provider(prov) {
                        if let Some(sec) = load_secret(Some(&env_path), kname) {
                            keys.insert(prov.to_string(), sec);
                        }
                    }
                }
                let port = LiveHttpModelPort {
                    meta_by_key: loaded.meta_by_key.clone(),
                    keys_by_provider: keys,
                    allow_paid,
                    max_microusd,
                    spent_microusd: 0,
                    timeout_secs: 90,
                    temperature_milli: 0,
                    reasoning_off: false,
                    save_partial: true,
                };
                let redact_refs: Vec<&SecretString> = redact_keys.iter().collect();
                execute_with_port(
                    port,
                    &run_id,
                    &prompt,
                    &claim_id,
                    &claim_stmt,
                    use_checker,
                    &preset_name,
                    &prompt_family,
                    &loaded,
                    max_calls,
                    max_tokens,
                    &out_dir,
                    &redact_refs,
                )
            } else {
                let mut fake = FakeModelPort::new("1. Keep.\n");
                fake.push_text(
                    "hella",
                    "Geometry read: a well-formed demand. It enters the house.\nHELLA_DECISION: WORK\nHELLA_REASON: admissible demand\n",
                );
                for n in 1..=3 {
                    fake.push_text(
                        "begemot",
                        format!(
                            "Candidate {n}: expanding the square term by term.\nASSERT {claim_id} {claim_stmt}\n"
                        ),
                    );
                }
                fake.push_text(
                    "koroviev",
                    "CANDIDATE 1\n1. Keep. The expansion carries both cross terms; no counterexample survives.\nCANDIDATE 2\n1. Keep. Same spine, varied dress.\nCANDIDATE 3\n1. Keep.\nANTIPATTERN: dropping the cross term when squaring a sum\nHELPFUL_PATTERN: expand both sides before comparing\n",
                );
                fake.push_text(
                    "woland",
                    "Koroviev found nothing to break. Candidate 1 goes to the Master.\nSELECTED_CANDIDATE: 1\nWOLAND_ROUTE: MASTER_REVIEW\nDISPOSITION: ACCEPT\n",
                );
                execute_with_port(
                    fake,
                    &run_id,
                    &prompt,
                    &claim_id,
                    &claim_stmt,
                    use_checker,
                    &preset_name,
                    &prompt_family,
                    &loaded,
                    max_calls,
                    max_tokens,
                    &out_dir,
                    &[],
                )
            };
            if let Err(e) = res {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        "quip-pilot" => {
            if let Err(e) = quip_pilot_command(&args, &loaded) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        "ops" => {
            // Operational engine: demands -> AlephIR/store retrieval ->
            // Woland gate -> existing executable mathematics ->
            // independent verification -> digest-bound receipts -> reuse.
            // No model calls are made by this subcommand.
            let demands_path = arg_val(&args, "--demands").map(PathBuf::from);
            let store_dir = arg_val(&args, "--store")
                .map(PathBuf::from)
                .unwrap_or_else(|| crate_dir().join("runs").join("ops_engine"));
            let bridge = arg_val(&args, "--bridge")
                .map(PathBuf::from)
                .or_else(|| {
                    let p = crate_dir().join("ops_bridge.py");
                    p.exists().then_some(p)
                });
            let aleph_ir_bin = arg_val(&args, "--aleph-ir-bin").map(PathBuf::from).or_else(|| {
                let rel = repo_root().join("src/alephir/target/release/aleph-ir");
                if rel.exists() {
                    return Some(rel);
                }
                let dbg = repo_root().join("src/alephir/target/debug/aleph-ir");
                dbg.exists().then_some(dbg)
            });
            let max_ops: u64 = arg_val(&args, "--max-ops")
                .and_then(|v| v.parse().ok())
                .unwrap_or(10_000);
            // --corpus: comma-separated ExportIR JSONL files ingested
            // into the persistent AlephIR database in the store.
            let corpus_files: Vec<PathBuf> = arg_val(&args, "--corpus")
                .map(|v| {
                    v.split(',')
                        .map(|p| PathBuf::from(p.trim()))
                        .filter(|p| !p.as_os_str().is_empty())
                        .collect()
                })
                .unwrap_or_default();
            let Some(demands_path) = demands_path else {
                eprintln!("error: ops requires --demands FILE");
                std::process::exit(1);
            };
            let demands_text = match std::fs::read_to_string(&demands_path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: read demands {}: {e}", demands_path.display());
                    std::process::exit(1);
                }
            };
            let cfg = _v0::ops::OpsConfig {
                store_dir: store_dir.clone(),
                bridge,
                aleph_ir_bin,
                repo_root: repo_root(),
                max_ops,
                corpus_files,
            };
            let receipts = match _v0::ops::run_demands(&cfg, &demands_text) {
                Ok(r) => r,
                Err(e) => {
                    // E.g. a corrupt or unreadable receipt store: the
                    // run refuses rather than treating evidence as
                    // an empty store.
                    eprintln!("error: ops run refused: {e}");
                    std::process::exit(1);
                }
            };
            let mut persistence_failed = false;
            let mut log = String::new();
            for r in &receipts {
                println!("{}", r.to_json());
                if r.persistence.starts_with("FAILED") {
                    persistence_failed = true;
                    eprintln!(
                        "error: receipt {} was NOT persisted: {}",
                        r.id, r.persistence
                    );
                }
                log.push_str(&format!(
                    "- {} [{}] {} — verification: {} | admission: {} | woland: {} ({}) | reuse_kind={} source_receipt={} | llm_calls={} tokens={} cost_microusd={} elapsed_ms={} persistence={}\n",
                    r.id,
                    r.kind,
                    r.disposition.label(),
                    r.verification,
                    r.woland_admission,
                    r.woland_terminal,
                    r.woland_reason,
                    if r.reuse_kind.is_empty() { "none" } else { r.reuse_kind.as_str() },
                    if r.source_receipt.is_empty() { "none" } else { r.source_receipt.as_str() },
                    r.llm_calls,
                    r.tokens,
                    r.cost_microusd,
                    r.elapsed_ms,
                    r.persistence,
                ));
            }
            let log_path = store_dir.join("ops_log.md");
            let mut prior = std::fs::read_to_string(&log_path).unwrap_or_default();
            if !prior.is_empty() && !prior.ends_with('\n') {
                prior.push('\n');
            }
            prior.push_str(&log);
            if let Err(e) = std::fs::write(&log_path, prior) {
                eprintln!("error: write ops log: {e}");
                std::process::exit(1);
            }
            if persistence_failed {
                eprintln!(
                    "error: at least one receipt failed to persist; its result is NOT durable evidence"
                );
                std::process::exit(1);
            }
        }
        _ => {
            println!(
                "omega-v0 roster | quip-pilot | run [--dry-run | --live] [--allow-paid] [--max-microusd 250000] | ops --demands FILE [--store DIR] [--bridge PATH] [--aleph-ir-bin PATH] [--max-ops N] [--corpus FILE[,FILE...]]"
            );
        }
    }
}
