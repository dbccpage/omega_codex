//! Exact immune decide owner shared by typed callers, JSON and the CLI.
//! AuthorityEffect: None.
use num_bigint::BigInt;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Pass { json: String },
    Fail { json: String },
}

impl Outcome {
    pub fn json(&self) -> &str {
        match self {
            Outcome::Pass { json } => json,
            Outcome::Fail { json } => json,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireRational {
    pub num: i64,
    pub den: i64,
}

// Subcommand: decide
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecideInput {
    pub signal1_matches: Vec<String>,
    pub danger_score: WireRational,
    pub threshold: WireRational,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecideOutput {
    pub status: String,
    pub disposition: String,
}

pub fn handle_decide(payload: &str) -> Result<Outcome, String> {
    let input: DecideInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid decide input: {e}"))?;
    decide(input)
}

pub fn decide(input: DecideInput) -> Result<Outcome, String> {
    if input.danger_score.den == 0 || input.threshold.den == 0 {
        return Err("division by zero in rational denominator".to_string());
    }

    let danger_score = BigRational::new(
        BigInt::from(input.danger_score.num),
        BigInt::from(input.danger_score.den),
    );
    let threshold = BigRational::new(
        BigInt::from(input.threshold.num),
        BigInt::from(input.threshold.den),
    );

    let danger_present = danger_score > threshold;
    let match_present = !input.signal1_matches.is_empty();

    let (status, disposition) = match (match_present, danger_present) {
        (false, false) => (
            "PASS".to_string(),
            "no rule match and no host danger".to_string(),
        ),
        (true, false) => (
            "DIAGNOSTIC_OR_NORMALIZE".to_string(),
            "rule match without host danger: diagnostic only".to_string(),
        ),
        (false, true) => (
            "HOLD_OR_REPAIR".to_string(),
            format!(
                "host danger score {}/{} exceeds threshold {}/{}",
                input.danger_score.num,
                input.danger_score.den,
                input.threshold.num,
                input.threshold.den
            ),
        ),
        (true, true) => (
            "HOLD_OR_REPAIR".to_string(),
            format!(
                "two-signal activation: rule match and host danger score {}/{} exceeds threshold {}/{}",
                input.danger_score.num,
                input.danger_score.den,
                input.threshold.num,
                input.threshold.den
            ),
        ),
    };

    let is_pass = status == "PASS";
    let out = DecideOutput {
        status,
        disposition,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    if is_pass {
        Ok(Outcome::Pass { json })
    } else {
        Ok(Outcome::Fail { json })
    }
}


//! Host Immune CLI Binary (`pfp_immune`).
//!
//! Provides typed command execution for Epistemic Immune System (EIS)
//! and Prompt Civilization (PCIV) subcommands:
//! - `screen`: Thymus negative selection over self panel
//! - `decide`: Two-signal disposition check using exact rational comparisons
//! - `taint`: Lineage graph forward taint propagation with cycle refusal
//! - `select`: 60/30/10 ecological reserve partition via largest-remainder allocation
//! - `exclusion`: Multi-family consensus agreement and falsifier ordering
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use epistemic_immune_system::anti_skill::{AntiSkillSpecV2, FailureClass};
use epistemic_immune_system::thymus::{ThymusGate, ThymusVerdict};
use prompt_civ::forge::PopulationPolicyV1;
use pfp_immune::{handle_decide, Outcome, WireRational};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::io::Read;
use std::process::ExitCode;

// ---------------------------------------------------------------------------
// Wire Schemas
// ---------------------------------------------------------------------------

// Subcommand: screen
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScreenCandidateWire {
    pub rule_id: String,
    pub pattern: String,
    pub capability_kind: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScreenInput {
    pub self_panel: Vec<String>,
    pub candidates: Vec<ScreenCandidateWire>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PurgedCandidateWire {
    pub rule_id: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScreenOutput {
    pub status: String,
    pub admitted: Vec<String>,
    pub purged: Vec<PurgedCandidateWire>,
}

// Subcommand: taint
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LineageEdgeWire {
    pub parent: String,
    pub child: String,
    pub witness: String,
    /// JSON body the witness digest seals. Inheritance edges require it to hash
    /// to `witness` and bind this parent, child and any stated relationship.
    #[serde(default)]
    pub witness_body: Option<String>,
    /// PCIV relationship. Only inheritance relationships carry taint; a
    /// `RetrievedPrecedent` reference edge does not. Absent means inheritance,
    /// for callers that send only inheritance edges.
    #[serde(default)]
    pub relationship: Option<String>,
}

const INHERITANCE: [&str; 3] = ["DirectMutation", "Repair", "Retry"];
const REFERENCE: [&str; 1] = ["RetrievedPrecedent"];
const PLACEHOLDER_WITNESS: &str = "sha256:causal_witness_ok";

fn is_sealed_digest(value: &str) -> bool {
    value != PLACEHOLDER_WITNESS
        && value.len() == 71
        && value.starts_with("sha256:")
        && value[7..]
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Why an inheritance edge's witness does not hold, if it does not.
fn witness_defect(edge: &LineageEdgeWire) -> Option<String> {
    if !is_sealed_digest(&edge.witness) {
        return Some(format!(
            "edge {} -> {} carries no sealed witness digest",
            edge.parent, edge.child
        ));
    }
    let Some(body) = edge.witness_body.as_deref() else {
        return Some(format!(
            "edge {} -> {} carries no witness body",
            edge.parent, edge.child
        ));
    };
    let digest = epistemic_immune_system::authenticated::bytes_digest(body.as_bytes());
    if digest != edge.witness {
        return Some(format!(
            "edge {} -> {} witness digest does not match its body",
            edge.parent, edge.child
        ));
    }
    let relationship = edge.relationship.as_deref().unwrap_or("DirectMutation");
    let named = match serde_json::from_str::<serde_json::Value>(body) {
        Ok(serde_json::Value::Array(parts)) if parts.len() == 4 => {
            parts[0].as_str() == Some("omega.lineage.edge.v1")
                && parts[1].as_str() == Some(edge.parent.as_str())
                && parts[2].as_str() == Some(edge.child.as_str())
                && parts[3].as_str() == Some(relationship)
        }
        Ok(serde_json::Value::Object(named)) => {
            named.get("parent_id").and_then(|v| v.as_str()) == Some(edge.parent.as_str())
                && named.get("child_id").and_then(|v| v.as_str()) == Some(edge.child.as_str())
                && match named.get("relationship") {
                    None => true,
                    Some(value) => value.as_str() == Some(relationship),
                }
        }
        _ => false,
    };
    if !named {
        return Some(format!(
            "edge {} -> {} witness does not bind this parent, child and relationship",
            edge.parent, edge.child
        ));
    }
    None
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaintInput {
    pub edges: Vec<LineageEdgeWire>,
    pub revoked_parents: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaintOutput {
    pub tainted_nodes: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaintRefusalOutput {
    pub status: String,
    pub reason: String,
}

// Subcommand: select
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PopulationMemberWire {
    pub id: String,
    pub fitness: WireRational,
    pub lineage_depth: u32,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SelectInput {
    pub population: Vec<PopulationMemberWire>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SelectOutput {
    pub core_60: Vec<String>,
    pub exploratory_30: Vec<String>,
    pub novel_10: Vec<String>,
}

// Subcommand: exclusion
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExclusionInput {
    pub family_votes: BTreeMap<String, String>,
    pub hypotheses: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FalsifierWire {
    pub id: String,
    pub cost: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExclusionOutput {
    pub consensus: String,
    pub falsifiers: Vec<FalsifierWire>,
}

// ---------------------------------------------------------------------------
// Subcommand Handlers
// ---------------------------------------------------------------------------

pub fn handle_screen(payload: &str) -> Result<Outcome, String> {
    let input: ScreenInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid screen input: {e}"))?;

    let gate = ThymusGate::new(input.self_panel);
    let mut admitted = Vec::new();
    let mut purged = Vec::new();

    for candidate in &input.candidates {
        let mut spec = AntiSkillSpecV2::propose(
            candidate.pattern.clone(),
            FailureClass::SemanticHallucination,
            candidate.capability_kind.clone(),
            candidate.rule_id.clone(),
            0,
        );

        match gate.screen(&mut spec) {
            ThymusVerdict::Survived { .. } => {
                admitted.push(candidate.rule_id.clone());
            }
            ThymusVerdict::SelfReactive { matched_sample, .. } => {
                purged.push(PurgedCandidateWire {
                    rule_id: candidate.rule_id.clone(),
                    reason: format!("SELF_REACTIVE: matched self sample '{matched_sample}'"),
                });
            }
            ThymusVerdict::InvalidPattern { .. } => {
                purged.push(PurgedCandidateWire {
                    rule_id: candidate.rule_id.clone(),
                    reason: "INVALID_PATTERN: regex compilation error".to_string(),
                });
            }
        }
    }

    let is_pass = purged.is_empty();
    let status = if is_pass { "PASS" } else { "FAIL" }.to_string();
    let out = ScreenOutput {
        status,
        admitted,
        purged,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    if is_pass {
        Ok(Outcome::Pass { json })
    } else {
        Ok(Outcome::Fail { json })
    }
}

fn has_directed_path(adj: &HashMap<String, Vec<String>>, from: &str, to: &str) -> bool {
    if from == to {
        return true;
    }
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    queue.push_back(from.to_string());
    visited.insert(from.to_string());

    while let Some(curr) = queue.pop_front() {
        if curr == to {
            return true;
        }
        if let Some(neighbors) = adj.get(&curr) {
            for next in neighbors {
                if visited.insert(next.clone()) {
                    queue.push_back(next.clone());
                }
            }
        }
    }
    false
}

fn refuse(reason: String) -> Result<Outcome, String> {
    let out = TaintRefusalOutput {
        status: "REFUSED".to_string(),
        reason,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    Ok(Outcome::Fail { json })
}

pub fn handle_taint(payload: &str) -> Result<Outcome, String> {
    let input: TaintInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid taint input: {e}"))?;

    let mut inheritance: Vec<&LineageEdgeWire> = Vec::new();
    for edge in &input.edges {
        let relationship = edge.relationship.as_deref().unwrap_or("DirectMutation");
        if REFERENCE.contains(&relationship) {
            continue;
        }
        if !INHERITANCE.contains(&relationship) {
            return refuse(format!(
                "CAUSAL_WITNESS_REQUIRED: relationship {relationship:?} is not a PCIV relation"
            ));
        }
        if let Some(defect) = witness_defect(edge) {
            return refuse(format!("CAUSAL_WITNESS_REQUIRED: {defect}"));
        }
        inheritance.push(edge);
    }

    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    for edge in &inheritance {
        if edge.parent == edge.child || has_directed_path(&adj, &edge.child, &edge.parent) {
            let out = TaintRefusalOutput {
                status: "REFUSED".to_string(),
                reason: "LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG".to_string(),
            };
            let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
            return Ok(Outcome::Fail { json });
        }
        adj.entry(edge.parent.clone())
            .or_default()
            .push(edge.child.clone());
    }

    let mut parent_map: HashMap<String, Vec<String>> = HashMap::new();
    for edge in &inheritance {
        parent_map
            .entry(edge.child.clone())
            .or_default()
            .push(edge.parent.clone());
    }

    let mut tainted: BTreeSet<String> = input.revoked_parents.into_iter().collect();
    loop {
        let mut grown = tainted.clone();
        for (child, parents) in &parent_map {
            let tainted_parent_count = parents.iter().filter(|p| tainted.contains(*p)).count();
            if tainted_parent_count >= 1 {
                grown.insert(child.clone());
            }
        }
        if grown == tainted {
            break;
        }
        tainted = grown;
    }

    let tainted_nodes: Vec<String> = tainted.into_iter().collect();
    let out = TaintOutput { tainted_nodes };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    Ok(Outcome::Pass { json })
}

pub fn handle_select(payload: &str) -> Result<Outcome, String> {
    let input: SelectInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid select input: {e}"))?;

    let population = &input.population;
    let (core_count, exploratory_count, novel_count) =
        PopulationPolicyV1::allocate_reserves(population.len());

    let mut sorted_population = population.clone();
    for member in &sorted_population {
        if member.fitness.den == 0 {
            return Err("division by zero in fitness denominator".to_string());
        }
    }
    sorted_population.sort_by(|a, b| {
        let fit_a = BigRational::new(BigInt::from(a.fitness.num), BigInt::from(a.fitness.den));
        let fit_b = BigRational::new(BigInt::from(b.fitness.num), BigInt::from(b.fitness.den));
        fit_b
            .cmp(&fit_a)
            .then_with(|| a.lineage_depth.cmp(&b.lineage_depth))
            .then_with(|| a.id.cmp(&b.id))
    });

    let ids: Vec<String> = sorted_population.into_iter().map(|m| m.id).collect();
    let core_60 = ids.iter().take(core_count).cloned().collect();
    let exploratory_30 = ids
        .iter()
        .skip(core_count)
        .take(exploratory_count)
        .cloned()
        .collect();
    let novel_10 = ids
        .iter()
        .skip(core_count + exploratory_count)
        .take(novel_count)
        .cloned()
        .collect();

    let out = SelectOutput {
        core_60,
        exploratory_30,
        novel_10,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    Ok(Outcome::Pass { json })
}

pub fn handle_exclusion(payload: &str) -> Result<Outcome, String> {
    let input: ExclusionInput =
        serde_json::from_str(payload).map_err(|e| format!("invalid exclusion input: {e}"))?;

    let any_include = input.family_votes.values().any(|v| v == "INCLUDE");
    let agreeing_families: Vec<&String> = input
        .family_votes
        .iter()
        .filter(|(_, v)| v.as_str() == "EXCLUDE")
        .map(|(k, _)| k)
        .collect();

    let consensus = if any_include {
        "FRONTIER".to_string()
    } else if agreeing_families.len() >= 2 {
        "PROBABLY_DEAD".to_string()
    } else {
        "UNCORROBORATED".to_string()
    };

    let mut falsifiers: Vec<FalsifierWire> = input
        .hypotheses
        .iter()
        .map(|h| FalsifierWire {
            id: h.clone(),
            cost: 1,
        })
        .collect();
    falsifiers.sort_by(|a, b| a.cost.cmp(&b.cost).then_with(|| a.id.cmp(&b.id)));

    let out = ExclusionOutput {
        consensus,
        falsifiers,
    };
    let json = serde_json::to_string(&out).map_err(|e| e.to_string())?;
    Ok(Outcome::Pass { json })
}

// ---------------------------------------------------------------------------
// CLI Entry Point
// ---------------------------------------------------------------------------

pub const USAGE: &str = "usage: pfp_immune <screen|decide|taint|select|exclusion> [--input <file>]";

fn read_payload(source: Option<&str>) -> Result<String, String> {
    match source {
        None | Some("-") => {
            let mut buf = String::new();
            std::io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("cannot read stdin: {e}"))?;
            Ok(buf)
        }
        Some(path) => {
            std::fs::read_to_string(path).map_err(|e| format!("cannot read file '{path}': {e}"))
        }
    }
}

pub fn run(args: &[&str]) -> Result<Outcome, String> {
    if args.is_empty()
        || args.contains(&"-h")
        || args.contains(&"--help")
        || args.first() == Some(&"help")
    {
        return Err(USAGE.to_string());
    }

    let subcommand = args[0];
    match subcommand {
        "screen" | "decide" | "taint" | "select" | "exclusion" => {}
        other => return Err(format!("unknown subcommand: '{other}'. {USAGE}")),
    }

    let input_source = match &args[1..] {
        [] => None,
        ["--input", file] => Some(*file),
        [file] if !file.starts_with("--") => Some(*file),
        _ => return Err(format!("invalid arguments: {:?}. {USAGE}", &args[1..])),
    };
    let payload = read_payload(input_source)?;

    match subcommand {
        "screen" => handle_screen(&payload),
        "decide" => handle_decide(&payload),
        "taint" => handle_taint(&payload),
        "select" => handle_select(&payload),
        "exclusion" => handle_exclusion(&payload),
        _ => unreachable!(),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();
    match run(&args_ref) {
        Ok(outcome) => {
            let json = outcome.json();
            println!("{json}");
            ExitCode::from(u8::from(!matches!(outcome, Outcome::Pass { .. })))
        }
        Err(err) => {
            eprintln!("pfp_immune: {err}");
            ExitCode::from(2)
        }
    }
}


//! Parity and Integration Tests for `pfp_immune` Host Binary.
//!
//! Exercises CLI entry point across all 5 subcommands:
//! - `screen`: Negative selection filtering and status codes
//! - `decide`: Two-signal disposition check and exact rational evaluation
//! - `taint`: Lineage graph causal taint propagation and cycle refusal
//! - `select`: Largest-remainder 60/30/10 population reserve partition
//! - `exclusion`: Multi-family consensus classification and falsifier ordering
//!
//! AuthorityEffect: None.

use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

fn run_cli(subcommand: &str, input_json: &Value) -> (i32, String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pfp_immune"))
        .arg(subcommand)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn pfp_immune binary");

    let stdin_payload = serde_json::to_string(input_json).expect("failed to serialize payload");
    if let Some(mut stdin) = child.stdin.take() {
        // The binary may exit before reading stdin (an unknown subcommand, say);
        // that closes the pipe and is not a test failure.
        if let Err(error) = stdin.write_all(stdin_payload.as_bytes()) {
            assert_eq!(
                error.kind(),
                std::io::ErrorKind::BrokenPipe,
                "failed to write to stdin: {error}"
            );
        }
    }

    let output = child
        .wait_with_output()
        .expect("failed to wait on pfp_immune child process");
    let exit_code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    (exit_code, stdout, stderr)
}

fn run_cli_args(args: &[&str], stdin_payload: Option<&str>) -> (i32, String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pfp_immune"));
    for arg in args {
        cmd.arg(arg);
    }
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd.spawn().expect("failed to spawn pfp_immune binary");
    if let Some(payload) = stdin_payload {
        if let Some(mut stdin) = child.stdin.take() {
            // The binary may exit before reading stdin (an unknown subcommand, say);
            // that closes the pipe and is not a test failure.
            if let Err(error) = stdin.write_all(payload.as_bytes()) {
                assert_eq!(
                    error.kind(),
                    std::io::ErrorKind::BrokenPipe,
                    "failed to write to stdin: {error}"
                );
            }
        }
    }

    let output = child
        .wait_with_output()
        .expect("failed to wait on pfp_immune child process");
    let exit_code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    (exit_code, stdout, stderr)
}

// ---------------------------------------------------------------------------
// Subcommand 1: screen
// ---------------------------------------------------------------------------

#[test]
fn test_screen_autoimmune_purged() {
    let input = json!({
        "self_panel": [
            "clean_alpha",
            "clean_beta",
            "exact rational gap"
        ],
        "candidates": [
            {
                "rule_id": "rule_defect",
                "pattern": "defect",
                "capability_kind": "Detector"
            },
            {
                "rule_id": "rule_exact_rational",
                "pattern": "exact rational",
                "capability_kind": "Detector"
            },
            {
                "rule_id": "rule_clean_prefix",
                "pattern": "^clean",
                "capability_kind": "Detector"
            },
            {
                "rule_id": "rule_absent",
                "pattern": "^absent$",
                "capability_kind": "Detector"
            }
        ]
    });

    let (exit_code, stdout, _) = run_cli("screen", &input);
    assert_eq!(exit_code, 1, "purged candidates must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "FAIL");
    assert_eq!(parsed["admitted"], json!(["rule_defect", "rule_absent"]));

    let purged = parsed["purged"].as_array().expect("purged array");
    assert_eq!(purged.len(), 2);
    assert_eq!(purged[0]["rule_id"], "rule_exact_rational");
    assert_eq!(
        purged[0]["reason"],
        "SELF_REACTIVE: matched self sample 'exact rational gap'"
    );
    assert_eq!(purged[1]["rule_id"], "rule_clean_prefix");
    assert_eq!(
        purged[1]["reason"],
        "SELF_REACTIVE: matched self sample 'clean_alpha'"
    );
}

#[test]
fn test_screen_all_admitted() {
    let input = json!({
        "self_panel": [
            "clean_alpha",
            "clean_beta"
        ],
        "candidates": [
            {
                "rule_id": "rule_defect",
                "pattern": "defect",
                "capability_kind": "Detector"
            },
            {
                "rule_id": "rule_fraud",
                "pattern": "fraud",
                "capability_kind": "Detector"
            }
        ]
    });

    let (exit_code, stdout, _) = run_cli("screen", &input);
    assert_eq!(exit_code, 0, "all admitted must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "PASS");
    assert_eq!(parsed["admitted"], json!(["rule_defect", "rule_fraud"]));
    assert_eq!(parsed["purged"], json!([]));
}

#[test]
fn test_screen_invalid_pattern() {
    let input = json!({
        "self_panel": ["clean_sample"],
        "candidates": [
            {
                "rule_id": "bad_regex",
                "pattern": "(unclosed parenthesis",
                "capability_kind": "Detector"
            }
        ]
    });

    let (exit_code, stdout, _) = run_cli("screen", &input);
    assert_eq!(exit_code, 1, "invalid pattern must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "FAIL");
    assert_eq!(parsed["admitted"], json!([]));
    assert_eq!(
        parsed["purged"],
        json!([
            {
                "rule_id": "bad_regex",
                "reason": "INVALID_PATTERN: regex compilation error"
            }
        ])
    );
}

// ---------------------------------------------------------------------------
// Subcommand 2: decide
// ---------------------------------------------------------------------------

#[test]
fn test_decide_pass() {
    let input = json!({
        "signal1_matches": [],
        "danger_score": {"num": 0, "den": 1},
        "threshold": {"num": 1, "den": 2}
    });

    let (exit_code, stdout, _) = run_cli("decide", &input);
    assert_eq!(exit_code, 0, "clean signals must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "PASS");
    assert_eq!(parsed["disposition"], "no rule match and no host danger");
}

#[test]
fn test_decide_diagnostic() {
    let input = json!({
        "signal1_matches": ["match.float_call.1"],
        "danger_score": {"num": 1, "den": 4},
        "threshold": {"num": 1, "den": 2}
    });

    let (exit_code, stdout, _) = run_cli("decide", &input);
    assert_eq!(exit_code, 1, "diagnostic must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "DIAGNOSTIC_OR_NORMALIZE");
    assert_eq!(
        parsed["disposition"],
        "rule match without host danger: diagnostic only"
    );
}

#[test]
fn test_decide_host_refusal() {
    let input = json!({
        "signal1_matches": [],
        "danger_score": {"num": 3, "den": 4},
        "threshold": {"num": 1, "den": 2}
    });

    let (exit_code, stdout, _) = run_cli("decide", &input);
    assert_eq!(exit_code, 1, "host refusal must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "HOLD_OR_REPAIR");
    assert_eq!(
        parsed["disposition"],
        "host danger score 3/4 exceeds threshold 1/2"
    );
}

#[test]
fn test_decide_activation() {
    let input = json!({
        "signal1_matches": ["match.float_call.1"],
        "danger_score": {"num": 1, "den": 1},
        "threshold": {"num": 1, "den": 2}
    });

    let (exit_code, stdout, _) = run_cli("decide", &input);
    assert_eq!(exit_code, 1, "two-signal activation must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "HOLD_OR_REPAIR");
    assert_eq!(
        parsed["disposition"],
        "two-signal activation: rule match and host danger score 1/1 exceeds threshold 1/2"
    );
}

#[test]
fn test_decide_boundary_equality() {
    let input = json!({
        "signal1_matches": [],
        "danger_score": {"num": 1, "den": 2},
        "threshold": {"num": 1, "den": 2}
    });

    let (exit_code, stdout, _) = run_cli("decide", &input);
    assert_eq!(exit_code, 0, "danger == threshold must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "PASS");
    assert_eq!(parsed["disposition"], "no rule match and no host danger");
}

// ---------------------------------------------------------------------------
// Subcommand 3: taint
// ---------------------------------------------------------------------------

#[test]
fn test_taint_propagation_cascade() {
    let input = json!({
        "edges": [
            sealed_edge("p0", "p1"),
            sealed_edge("p1", "p2"),
            sealed_edge("p_unrelated", "p_clean")
        ],
        "revoked_parents": ["p0"]
    });

    let (exit_code, stdout, _) = run_cli("taint", &input);
    assert_eq!(exit_code, 0, "valid taint computation must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["tainted_nodes"], json!(["p0", "p1", "p2"]));
}

fn sealed(parent: &str, child: &str) -> (String, String) {
    let body =
        format!(r#"{{"change":"bounded repair","child_id":"{child}","parent_id":"{parent}"}}"#);
    (
        epistemic_immune_system::authenticated::bytes_digest(body.as_bytes()),
        body,
    )
}

fn sealed_edge(parent: &str, child: &str) -> Value {
    let (witness, witness_body) = sealed(parent, child);
    json!({"parent": parent, "child": child, "witness": witness, "witness_body": witness_body})
}

fn taint_reason(edges: Value) -> Option<String> {
    let (code, stdout, _) = run_cli("taint", &json!({"edges": edges, "revoked_parents": ["p"]}));
    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    if code == 0 {
        None
    } else {
        Some(parsed["reason"].as_str().unwrap_or_default().to_string())
    }
}

#[test]
fn test_taint_requires_sealed_witness_matching_its_edge() {
    let (digest, body) = sealed("p", "c");
    let ok = taint_reason(
        json!([{"parent":"p","child":"c","witness":digest,"witness_body":body,"relationship":"DirectMutation"}]),
    );
    assert_eq!(ok, None);
    let refused = [
        json!([{"parent":"p","child":"c","witness":"sha256:00"}]),
        json!([{"parent":"p","child":"c","witness":"sha256:causal_witness_ok"}]),
        json!([{"parent":"p","child":"c","witness":digest}]),
        json!([{"parent":"p","child":"c","witness":digest,"witness_body":null}]),
        json!([{"parent":"p","child":"c","witness":digest,"witness_body":body.replace("bounded", "altered")}]),
        json!([{"parent":"q","child":"c","witness":digest,"witness_body":body}]),
        json!([{"parent":"p","child":"d","witness":digest,"witness_body":body}]),
        json!([{"parent":"p","child":"c","witness":digest,"witness_body":body,"relationship":"SameObjective"}]),
    ];
    for edges in refused {
        let reason = taint_reason(edges.clone()).unwrap_or_default();
        assert!(
            reason.starts_with("CAUSAL_WITNESS_REQUIRED"),
            "{edges} -> {reason}"
        );
    }
}

#[test]
fn test_taint_binds_both_pciv_witness_forms_to_the_relationship() {
    for value in [
        json!(["omega.lineage.edge.v1", "p", "c", "Repair"]),
        json!({"parent_id":"p", "child_id":"c", "relationship":"Repair"}),
    ] {
        let body = serde_json::to_string(&value).expect("serialize fixture");
        let digest = epistemic_immune_system::authenticated::bytes_digest(body.as_bytes());
        assert_eq!(
            taint_reason(json!([{"parent":"p","child":"c","witness":digest,
                "witness_body":body,"relationship":"Repair"}])),
            None
        );
        for (parent, child, relationship) in [
            ("other", "c", "Repair"),
            ("p", "other", "Repair"),
            ("p", "c", "Retry"),
        ] {
            let reason = taint_reason(json!([{"parent":parent,"child":child,
                "witness":digest,"witness_body":body,"relationship":relationship}]))
            .unwrap_or_default();
            assert!(reason.starts_with("CAUSAL_WITNESS_REQUIRED"));
        }
    }
}

#[test]
fn test_reference_precedent_edge_carries_no_taint() {
    let (digest, body) = sealed("p", "c");
    let input = json!({
        "edges": [
            {"parent":"p","child":"c","witness":digest,"witness_body":body,"relationship":"Repair"},
            {"parent":"p","child":"reader","witness":"sha256:00","relationship":"RetrievedPrecedent"}
        ],
        "revoked_parents": ["p"]
    });
    let (code, stdout, _) = run_cli("taint", &input);
    assert_eq!(code, 0);
    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["tainted_nodes"], json!(["c", "p"]));
}

#[test]
fn test_taint_cycle_detected() {
    let input = json!({
        "edges": [
            sealed_edge("x", "y"),
            sealed_edge("y", "x")
        ],
        "revoked_parents": ["x"]
    });

    let (exit_code, stdout, _) = run_cli("taint", &input);
    assert_eq!(exit_code, 1, "cycle refusal must exit 1");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "REFUSED");
    assert_eq!(
        parsed["reason"],
        "LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG"
    );
}

// ---------------------------------------------------------------------------
// Subcommand 4: select
// ---------------------------------------------------------------------------

#[test]
fn test_select_population_10() {
    let input = json!({
        "population": [
            {"id": "c01", "fitness": {"num": 99, "den": 100}, "lineage_depth": 3},
            {"id": "c02", "fitness": {"num": 95, "den": 100}, "lineage_depth": 2},
            {"id": "c03", "fitness": {"num": 90, "den": 100}, "lineage_depth": 4},
            {"id": "c04", "fitness": {"num": 85, "den": 100}, "lineage_depth": 1},
            {"id": "c05", "fitness": {"num": 80, "den": 100}, "lineage_depth": 5},
            {"id": "c06", "fitness": {"num": 75, "den": 100}, "lineage_depth": 3},
            {"id": "c07", "fitness": {"num": 70, "den": 100}, "lineage_depth": 2},
            {"id": "c08", "fitness": {"num": 65, "den": 100}, "lineage_depth": 1},
            {"id": "c09", "fitness": {"num": 60, "den": 100}, "lineage_depth": 0},
            {"id": "c10", "fitness": {"num": 50, "den": 100}, "lineage_depth": 0}
        ]
    });

    let (exit_code, stdout, _) = run_cli("select", &input);
    assert_eq!(exit_code, 0, "select partition must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(
        parsed["core_60"],
        json!(["c01", "c02", "c03", "c04", "c05", "c06"])
    );
    assert_eq!(parsed["exploratory_30"], json!(["c07", "c08", "c09"]));
    assert_eq!(parsed["novel_10"], json!(["c10"]));
}

#[test]
fn test_select_population_empty() {
    let input = json!({
        "population": []
    });

    let (exit_code, stdout, _) = run_cli("select", &input);
    assert_eq!(exit_code, 0, "empty population must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["core_60"], json!([]));
    assert_eq!(parsed["exploratory_30"], json!([]));
    assert_eq!(parsed["novel_10"], json!([]));
}

// ---------------------------------------------------------------------------
// Subcommand 5: exclusion
// ---------------------------------------------------------------------------

#[test]
fn test_exclusion_probably_dead() {
    let input = json!({
        "family_votes": {
            "claude_family": "EXCLUDE",
            "gpt_family": "EXCLUDE"
        },
        "hypotheses": ["hyp_branch_b1", "hyp_branch_b2"]
    });

    let (exit_code, stdout, _) = run_cli("exclusion", &input);
    assert_eq!(exit_code, 0, "exclusion classification must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["consensus"], "PROBABLY_DEAD");
    assert_eq!(
        parsed["falsifiers"],
        json!([
            {"id": "hyp_branch_b1", "cost": 1},
            {"id": "hyp_branch_b2", "cost": 1}
        ])
    );
}

#[test]
fn test_exclusion_frontier_disagreement() {
    let input = json!({
        "family_votes": {
            "claude_family": "EXCLUDE",
            "gpt_family": "INCLUDE"
        },
        "hypotheses": ["hyp_contested"]
    });

    let (exit_code, stdout, _) = run_cli("exclusion", &input);
    assert_eq!(exit_code, 0, "frontier disagreement must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["consensus"], "FRONTIER");
    assert_eq!(
        parsed["falsifiers"],
        json!([
            {"id": "hyp_contested", "cost": 1}
        ])
    );
}

#[test]
fn test_exclusion_uncorroborated() {
    let input = json!({
        "family_votes": {
            "claude_family": "EXCLUDE"
        },
        "hypotheses": ["hyp_lone"]
    });

    let (exit_code, stdout, _) = run_cli("exclusion", &input);
    assert_eq!(exit_code, 0, "uncorroborated must exit 0");

    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["consensus"], "UNCORROBORATED");
    assert_eq!(
        parsed["falsifiers"],
        json!([
            {"id": "hyp_lone", "cost": 1}
        ])
    );
}

// ---------------------------------------------------------------------------
// Usage and Error Tests (Exit Code 2)
// ---------------------------------------------------------------------------

#[test]
fn test_help_flag_exits_two() {
    let (exit_code, _, stderr) = run_cli_args(&["--help"], None);
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("usage: pfp_immune"));
}

#[test]
fn test_help_short_flag_exits_two() {
    let (exit_code, _, stderr) = run_cli_args(&["-h"], None);
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("usage: pfp_immune"));
}

#[test]
fn test_usage_no_args_exits_two() {
    let (exit_code, _, stderr) = run_cli_args(&[], None);
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("usage: pfp_immune"));
}

#[test]
fn test_unknown_subcommand_exits_two() {
    let (exit_code, _, stderr) = run_cli_args(&["unknown_cmd"], Some("{}"));
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("unknown subcommand: 'unknown_cmd'"));
    assert!(stderr.contains("usage: pfp_immune"));
}

#[test]
fn test_malformed_json_exits_two() {
    let (exit_code, _, stderr) = run_cli_args(&["screen"], Some("{bad json"));
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("invalid screen input"));
}

#[test]
fn test_file_input_flag() {
    let temp_file = std::env::temp_dir().join("test_pfp_immune_input.json");
    let input = json!({
        "signal1_matches": [],
        "danger_score": {"num": 0, "den": 1},
        "threshold": {"num": 1, "den": 2}
    });
    std::fs::write(&temp_file, input.to_string()).expect("failed to write temp file");

    let temp_path = temp_file.to_str().expect("valid temp path");
    let (exit_code, stdout, _) = run_cli_args(&["decide", "--input", temp_path], None);
    let _ = std::fs::remove_file(&temp_file);

    assert_eq!(exit_code, 0);
    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["status"], "PASS");
}

#[test]
fn test_missing_file_exits_two() {
    let (exit_code, _, stderr) =
        run_cli_args(&["decide", "--input", "non_existent_file.json"], None);
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("cannot read file"));
}

#[test]
fn test_decide_division_by_zero_exits_two() {
    let input = json!({
        "signal1_matches": [],
        "danger_score": {"num": 1, "den": 0},
        "threshold": {"num": 1, "den": 2}
    });
    let (exit_code, _, stderr) = run_cli("decide", &input);
    assert_eq!(exit_code, 2);
    assert!(stderr.contains("division by zero"));
}


use pfp_immune::{decide, handle_decide, DecideInput, Outcome, WireRational};
use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn typed(matches: Vec<String>, danger: i64, denominator: i64) -> DecideInput {
    DecideInput {
        signal1_matches: matches,
        danger_score: WireRational {
            num: danger,
            den: denominator,
        },
        threshold: WireRational { num: 1, den: 2 },
    }
}

#[test]
fn typed_and_json_decide_preserve_each_exact_disposition() {
    let actual = decide(typed(vec![], 0, 1)).unwrap();
    let expected = json!({"status":"PASS","disposition":"no rule match and no host danger"});
    assert_eq!(
        serde_json::from_str::<Value>(actual.json()).unwrap(),
        expected
    );
    assert!(matches!(actual, Outcome::Pass { .. }));
    let json_input =
        r#"{"signal1_matches":[],"danger_score":{"num":0,"den":1},"threshold":{"num":1,"den":2}}"#;
    assert_eq!(handle_decide(json_input).unwrap(), actual);
    let both = decide(typed(vec!["exact-rule".to_owned()], 1, 1)).unwrap();
    assert!(matches!(both, Outcome::Fail { .. }));
    assert_eq!(
        serde_json::from_str::<Value>(both.json()).unwrap(),
        json!({"status":"HOLD_OR_REPAIR",
                      "disposition":"two-signal activation: rule match and host danger score 1/1 exceeds threshold 1/2"})
    );
    assert_eq!(
        decide(typed(vec![], 0, 0)).unwrap_err(),
        "division by zero in rational denominator"
    );
    assert_eq!(
        handle_decide(&json_input.replace("\"den\":1", "\"den\":0")).unwrap_err(),
        "division by zero in rational denominator"
    );
}

#[test]
fn public_cli_runs_the_shared_decision_on_actual_input() {
    let unique = format!(
        "w03-immune-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let path = std::env::temp_dir().join(unique);
    let raw =
        r#"{"signal1_matches":[],"danger_score":{"num":0,"den":1},"threshold":{"num":1,"den":2}}"#;
    std::fs::File::create(&path)
        .unwrap()
        .write_all(raw.as_bytes())
        .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_pfp_immune"))
        .arg("decide")
        .arg("--input")
        .arg(&path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            std::fs::remove_file(&path).unwrap();
            panic!("immune CLI exceeded its bounded deadline");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let output = child.wait_with_output().unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        json!({"status":"PASS","disposition":"no rule match and no host danger"})
    );
    assert_eq!(output.stderr, b"");
}


