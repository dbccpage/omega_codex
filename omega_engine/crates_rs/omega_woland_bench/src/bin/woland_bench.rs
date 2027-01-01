//! `woland_bench`: freeze, estimate, run, replay, report and dry-run scripts
//! for the Omega Exam lane 1 bench. AuthorityEffect: None.
//!
//! A live run reads one key variable (named by the pinned router) from an
//! explicit env file or the process environment. The value is never printed,
//! logged or written. A live run also needs `--confirm-live <cap>` equal to the
//! manifest's cap in micro-USD, so a spend is always typed by the operator.
use omega_woland::providers::credentials::resolve_named_key;
use omega_woland::providers::direct::DirectRouter;
use omega_woland_bench::learn::{BenchFormulary, WarmLearner};
use omega_woland_bench::ledger::LedgerKind;
use omega_woland_bench::manifest::{estimate_cost_microusd, freeze, load_manifest, planned_calls, refuse_over_cap, Phase1Spec};
use omega_woland_bench::model_port::{LivePort, ModelPort};
use omega_woland_bench::report::report;
use omega_woland_bench::runner::Runner;
use omega_woland_bench::script::{build_script, parse_script, script_port, Pattern};
use omega_woland_bench::BenchError;
use serde_json::json;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

const USAGE: &str = "usage:
  woland_bench freeze   --spec <json> --rule <json> --out <dir>
  woland_bench estimate --dir <dir>
  woland_bench run      --dir <dir> --run-id <id> --test <name|all>... (--script <jsonl> | --env-file <path> --confirm-live <cap>) [--limit <n>]
  woland_bench replay   --dir <dir> --run-id <id>
  woland_bench report   --dir <dir> --run-id <id>
  woland_bench script   --dir <dir> --pattern <perfect|bluffer|misreader|parrot>[,...] --out <jsonl>";

struct Args {
    flags: BTreeMap<String, Vec<String>>,
}

impl Args {
    fn parse(raw: &[String]) -> Result<Self, BenchError> {
        let mut flags: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut it = raw.iter();
        while let Some(f) = it.next() {
            let name = f.strip_prefix("--").ok_or_else(|| BenchError::new("ARGS_INVALID", format!("unexpected {f:?}")))?;
            let value = it.next().ok_or_else(|| BenchError::new("ARGS_INVALID", format!("--{name} needs a value")))?;
            flags.entry(name.to_string()).or_default().push(value.clone());
        }
        Ok(Self { flags })
    }

    fn one(&self, name: &str) -> Result<&str, BenchError> {
        match self.flags.get(name).map(Vec::as_slice) {
            Some([v]) => Ok(v),
            Some(_) => Err(BenchError::new("ARGS_INVALID", format!("--{name} given more than once"))),
            None => Err(BenchError::new("ARGS_INVALID", format!("--{name} is required"))),
        }
    }

    fn opt(&self, name: &str) -> Result<Option<&str>, BenchError> {
        if self.flags.contains_key(name) { self.one(name).map(Some) } else { Ok(None) }
    }

    fn all(&self, name: &str) -> &[String] {
        self.flags.get(name).map_or(&[], Vec::as_slice)
    }

    fn only(&self, allowed: &[&str]) -> Result<(), BenchError> {
        match self.flags.keys().find(|k| !allowed.contains(&k.as_str())) {
            Some(k) => Err(BenchError::new("ARGS_INVALID", format!("--{k} is not a flag of this command"))),
            None => Ok(()),
        }
    }
}

fn io(e: std::io::Error) -> BenchError {
    BenchError::new("IO_FAILED", e.to_string())
}

fn ser(e: serde_json::Error) -> BenchError {
    BenchError::new("SERIALIZE_FAILED", e.to_string())
}

fn run_tests<P: ModelPort>(dir: &PathBuf, run_id: &str, port: P, tests: &[String], limit: Option<u64>) -> Result<(), BenchError> {
    let (manifest, _) = load_manifest(dir)?;
    let mut runner = Runner::open(dir, run_id, port)?;
    let mut learner = WarmLearner::new(&manifest, BenchFormulary::new())?;
    let admitted = runner.ledger().of_kind(LedgerKind::Admission).any(|a| a.body["admitted"] == true);
    if admitted {
        return Err(BenchError::new(
            "FORMULARY_NOT_RESTORED",
            "this run already admitted operands in an earlier process; run dependent tests in one invocation under a fresh run id",
        ));
    }
    let order: Vec<String> = if tests.iter().any(|t| t == "all") { manifest.spec.order.clone() } else { tests.to_vec() };
    for test in &order {
        let s = runner.run_test_bounded(test, &mut learner, limit)?;
        println!("{}", serde_json::to_string(&s).map_err(ser)?);
    }
    Ok(())
}

fn main_inner(raw: Vec<String>) -> Result<(), BenchError> {
    let (cmd, rest) = raw.split_first().ok_or_else(|| BenchError::new("ARGS_INVALID", USAGE))?;
    let args = Args::parse(rest)?;
    match cmd.as_str() {
        "freeze" => {
            args.only(&["spec", "rule", "out"])?;
            let spec: Phase1Spec = serde_json::from_slice(&std::fs::read(args.one("spec")?).map_err(io)?).map_err(ser)?;
            let rule = std::fs::read(args.one("rule")?).map_err(io)?;
            let sha = freeze(&spec, &rule, &PathBuf::from(args.one("out")?))?;
            println!("{}", json!({"manifest_sha256": sha, "authority_effect": "None"}));
        }
        "estimate" => {
            args.only(&["dir"])?;
            let (m, sha) = load_manifest(&PathBuf::from(args.one("dir")?))?;
            let est = estimate_cost_microusd(&m)?;
            println!(
                "{}",
                json!({"manifest_sha256": sha, "planned_calls": planned_calls(&m), "estimate_microusd_upper_bound": est.to_string(),
                       "cap_microusd": m.spec.cap_microusd, "within_cap": refuse_over_cap(&m, &est).is_ok(),
                       "label": "estimate", "authority_effect": "None"})
            );
        }
        "run" => {
            args.only(&["dir", "run-id", "test", "script", "env-file", "confirm-live", "limit"])?;
            let dir = PathBuf::from(args.one("dir")?);
            let run_id = args.one("run-id")?;
            let tests = args.all("test");
            if tests.is_empty() {
                return Err(BenchError::new("ARGS_INVALID", "--test is required"));
            }
            let limit = args.opt("limit")?.map(|l| l.parse::<u64>().map_err(|_| BenchError::new("ARGS_INVALID", "--limit is an integer"))).transpose()?;
            let (m, _) = load_manifest(&dir)?;
            refuse_over_cap(&m, &estimate_cost_microusd(&m)?)?;
            match (args.opt("script")?, args.opt("env-file")?) {
                (Some(_), Some(_)) | (None, None) => {
                    return Err(BenchError::new("ARGS_INVALID", "give exactly one of --script and --env-file"));
                }
                (Some(script), None) => {
                    if args.opt("confirm-live")?.is_some() {
                        return Err(BenchError::new("ARGS_INVALID", "--confirm-live is for live runs only"));
                    }
                    let lines = parse_script(&std::fs::read_to_string(script).map_err(io)?)?;
                    run_tests(&dir, run_id, script_port(lines), tests, limit)?;
                }
                (None, Some(env_file)) => {
                    let confirmed = args.one("confirm-live")?;
                    if confirmed != m.spec.cap_microusd.to_string() {
                        return Err(BenchError::new("LIVE_NOT_CONFIRMED", "--confirm-live must equal the manifest cap in micro-USD"));
                    }
                    if !PathBuf::from(env_file).is_file() {
                        return Err(BenchError::new("ENV_FILE_MISSING", "--env-file does not name a readable file"));
                    }
                    let router = DirectRouter::from_id(&m.spec.model.router).map_err(|r| BenchError::new("ROUTER_UNKNOWN", r.code))?;
                    let mut environ = BTreeMap::new();
                    if let Ok(v) = std::env::var(router.key_name()) {
                        environ.insert(router.key_name().to_string(), v);
                    }
                    let key = resolve_named_key(router.key_name(), Some(&PathBuf::from(env_file)), &environ)
                        .map_err(|r| BenchError::new("KEY_MISSING", r.code))?;
                    let port = LivePort::new(router, key, Duration::from_secs(120)).map_err(|r| BenchError::new("TRANSPORT_INVALID", r.code))?;
                    run_tests(&dir, run_id, port, tests, limit)?;
                }
            }
        }
        "replay" => {
            args.only(&["dir", "run-id"])?;
            let r = omega_woland_bench::replay::replay(&PathBuf::from(args.one("dir")?), args.one("run-id")?)?;
            println!("{}", serde_json::to_string(&r).map_err(ser)?);
        }
        "report" => {
            args.only(&["dir", "run-id"])?;
            let r = report(&PathBuf::from(args.one("dir")?), args.one("run-id")?)?;
            println!("{}", serde_json::to_string_pretty(&r).map_err(ser)?);
        }
        "script" => {
            args.only(&["dir", "pattern", "out"])?;
            let patterns = args.one("pattern")?.split(',').map(Pattern::parse).collect::<Result<Vec<_>, _>>()?;
            let lines = build_script(&PathBuf::from(args.one("dir")?), &patterns)?;
            let mut text = String::new();
            for l in &lines {
                text.push_str(&serde_json::to_string(l).map_err(ser)?);
                text.push('\n');
            }
            std::fs::write(args.one("out")?, text).map_err(io)?;
            println!("{}", json!({"lines": lines.len(), "dry_run": true, "authority_effect": "None"}));
        }
        _ => return Err(BenchError::new("ARGS_INVALID", USAGE)),
    }
    Ok(())
}

fn main() {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = main_inner(raw) {
        eprintln!("{}", json!({"refusal": e.code(), "detail": e.detail()}));
        std::process::exit(2);
    }
}
