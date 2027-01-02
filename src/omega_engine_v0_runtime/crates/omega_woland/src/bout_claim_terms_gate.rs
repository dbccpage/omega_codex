//! Live Woland bout bridge into `omega_solvers::cert_claim_terms_gate::run_non_lying_solver_gate`
//! (`omega_codex@df6553db`: `DER-13000`, `DER-13001`, `DER-13010..13013`, `OWE-11000..11002`).
//!
//! When `CompleteBoutInput.carrier_context` supplies `"non_lying_solver_gate"`, Act VII runs
//! `run_non_lying_solver_gate` against:
//! 1. The claim's `holds_on` terms, `supplies_terms` providers, and live `CandidateCheck` SHA-256
//!    receipt bytes (`DER-13000`, `OWE-11000`);
//! 2. The live bout's recorded seat-turn custody log (`RecordingSeatPort.turns`) combined with
//!    optional explicit `Emit`/`Forward` events, plus exact `BigRational` `2 x 2` statistical
//!    error independence (`DER-13001`, `DER-13012`, `OWE-11001`);
//! 3. Finite boolean multi-context consistency (`DER-13011`, Slice 10.4);
//! 4. Answer-preserving summary fibre sufficiency (`DER-13010`, Slice 10.3, `OWE-11002`).
//!
//! Any gate failure refuses Act VII fail-closed before terminal verdict resolution,
//! crystallization, or run-bundle persistence. AuthorityEffect: None.

use crate::evidence::{CandidateCheck, CheckerVerdict};
use crate::stage::ports::Refusal;
use num_rational::BigRational;
use omega_solvers::cert_claim_terms_gate::{
    check_context_book, checked_rat_frac, effective_witness_count, run_non_lying_solver_gate,
    Bucket, Claim, ClaimContext, CustodyEvent, GateRefusal, JointErrorTable, ObservationReport,
    Receipt, Terms,
};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const CARRIER_SOLVER_TERMS_GATE_KEY: &str = "non_lying_solver_gate";
pub const SOLVER_TERMS_GATE_INVALID: &str = "WOLAND_SOLVER_TERMS_GATE_INVALID";
const LOCUS: &str = "omega_engine_woland.use_cases.bout_claim_terms_gate";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoutSolverTermsGateOutcome {
    claim_id: String,
    claim_bucket: String,
    receipt_check_status: String,
    gate_spec_sha256: String,
    query_answer: usize,
    effective_independent_witnesses: usize,
    consistent_context_witness: usize,
    recorded_seat_turns: usize,
}

impl BoutSolverTermsGateOutcome {
    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }
    pub fn claim_bucket(&self) -> &str {
        &self.claim_bucket
    }
    pub fn receipt_check_status(&self) -> &str {
        &self.receipt_check_status
    }
    pub fn gate_spec_sha256(&self) -> &str {
        &self.gate_spec_sha256
    }
    pub fn query_answer(&self) -> usize {
        self.query_answer
    }
    pub fn effective_independent_witnesses(&self) -> usize {
        self.effective_independent_witnesses
    }
    pub fn consistent_context_witness(&self) -> usize {
        self.consistent_context_witness
    }
    pub fn recorded_seat_turns(&self) -> usize {
        self.recorded_seat_turns
    }
    pub fn to_dict(&self) -> Value {
        json!({
            "status": "VERIFIED",
            "authority_effect": "None",
            "claim_id": self.claim_id,
            "claim_bucket": self.claim_bucket,
            "receipt_check_status": self.receipt_check_status,
            "gate_spec_sha256": self.gate_spec_sha256,
            "query_answer": self.query_answer,
            "effective_independent_witnesses": self.effective_independent_witnesses,
            "consistent_context_witness": self.consistent_context_witness,
            "recorded_seat_turns": self.recorded_seat_turns,
        })
    }
}

fn invalid_spec(detail: impl Into<String>) -> Refusal {
    let mut r = Refusal::new(SOLVER_TERMS_GATE_INVALID, detail);
    r.locus = LOCUS.into();
    r
}

fn canonicalize_json_value(val: &Value) -> Value {
    match val {
        Value::Object(map) => {
            let sorted: BTreeMap<String, Value> = map
                .iter()
                .map(|(k, v)| (k.clone(), canonicalize_json_value(v)))
                .collect();
            let mut out = Map::new();
            for (k, v) in sorted {
                out.insert(k, v);
            }
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(arr.iter().map(canonicalize_json_value).collect()),
        other => other.clone(),
    }
}

pub fn canonical_spec_sha256(spec: &Map<String, Value>) -> Result<String, Refusal> {
    let canonical = canonicalize_json_value(&Value::Object(spec.clone()));
    let serialized = serde_json::to_string(&canonical)
        .map_err(|e| invalid_spec(format!("failed to serialize canonical spec: {e}")))?;
    Ok(omega_solvers::cert_claim_terms_gate::sha256_hex(serialized.as_bytes()))
}

fn gate_refusal_to_woland(refusal: GateRefusal) -> Refusal {
    let code = refusal.code();
    let mut r = Refusal::new(code, format!("{refusal:?}"));
    r.locus = LOCUS.into();
    r
}

fn req_str<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a str, Refusal> {
    obj.get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| invalid_spec(format!("missing or empty string field `{key}`")))
}

fn req_usize(obj: &Map<String, Value>, key: &str) -> Result<usize, Refusal> {
    let raw = obj
        .get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| invalid_spec(format!("missing or non-u64 field `{key}`")))?;
    usize::try_from(raw).map_err(|_| invalid_spec(format!("field `{key}` overflows usize")))
}

fn opt_bool(obj: &Map<String, Value>, key: &str, default: bool) -> Result<bool, Refusal> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(Value::Bool(v)) => Ok(*v),
        Some(_) => Err(invalid_spec(format!("field `{key}` must be a JSON boolean"))),
    }
}

fn parse_bucket(text: &str, field: &str) -> Result<Bucket, Refusal> {
    match text {
        "DERIVED" => Ok(Bucket::Derived),
        "OWED" => Ok(Bucket::Owed),
        "IMAGINED" => Ok(Bucket::Imagined),
        other => Err(invalid_spec(format!(
            "field `{field}` must be DERIVED, OWED, or IMAGINED; got `{other}`"
        ))),
    }
}

fn parse_string_list(obj: &Map<String, Value>, key: &str) -> Result<Vec<String>, Refusal> {
    let arr = obj
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec(format!("missing array field `{key}`")))?;
    arr.iter()
        .enumerate()
        .map(|(idx, item)| {
            item.as_str()
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| invalid_spec(format!("`{key}[{idx}]` must be a non-empty string")))
        })
        .collect()
}

fn parse_usize_list(obj: &Map<String, Value>, key: &str) -> Result<Vec<usize>, Refusal> {
    let arr = obj
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec(format!("missing array field `{key}`")))?;
    arr.iter()
        .enumerate()
        .map(|(idx, item)| {
            let v = item
                .as_u64()
                .ok_or_else(|| invalid_spec(format!("`{key}[{idx}]` must be u64")))?;
            usize::try_from(v)
                .map_err(|_| invalid_spec(format!("`{key}[{idx}]` overflows usize")))
        })
        .collect()
}

fn parse_rat_pair(obj: &Map<String, Value>, key: &str) -> Result<BigRational, Refusal> {
    let arr = obj
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec(format!("`{key}` must be a 2-element [num, den] array")))?;
    if arr.len() != 2 {
        return Err(invalid_spec(format!(
            "`{key}` must have exactly 2 integer elements [num, den]"
        )));
    }
    let num = arr[0]
        .as_i64()
        .ok_or_else(|| invalid_spec(format!("`{key}[0]` must be i64")))?;
    let den = arr[1]
        .as_i64()
        .ok_or_else(|| invalid_spec(format!("`{key}[1]` must be i64")))?;
    if den <= 0 {
        return Err(invalid_spec(format!(
            "`{key}[1]` denominator must be strictly positive"
        )));
    }
    checked_rat_frac(num, den)
        .ok_or_else(|| invalid_spec(format!("`{key}` failed rational construction")))
}

fn parse_supplies_terms(obj: &Map<String, Value>) -> Result<Vec<Terms>, Refusal> {
    let arr = obj
        .get("supplies_terms")
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec("missing array field `supplies_terms`"))?;
    arr.iter()
        .enumerate()
        .map(|(idx, val)| {
            let row = val
                .as_object()
                .ok_or_else(|| invalid_spec(format!("`supplies_terms[{idx}]` must be an object")))?;
            Ok(Terms {
                term_id: req_str(row, "term_id")?.to_owned(),
                provider_node: req_str(row, "provider_node")?.to_owned(),
                provider_bucket: parse_bucket(req_str(row, "provider_bucket")?, "provider_bucket")?,
            })
        })
        .collect()
}

fn strip_sha256_prefix(digest: &str) -> &str {
    digest.strip_prefix("sha256:").unwrap_or(digest)
}

fn parse_extra_receipts(obj: &Map<String, Value>) -> Result<Vec<Receipt>, Refusal> {
    let Some(val) = obj.get("extra_receipts") else {
        return Ok(Vec::new());
    };
    let arr = val
        .as_array()
        .ok_or_else(|| invalid_spec("`extra_receipts` must be an array"))?;
    arr.iter()
        .enumerate()
        .map(|(idx, item)| {
            let row = item
                .as_object()
                .ok_or_else(|| invalid_spec(format!("`extra_receipts[{idx}]` must be an object")))?;
            let hex_text = row
                .get("actual_hex")
                .and_then(Value::as_str)
                .ok_or_else(|| invalid_spec(format!("`extra_receipts[{idx}].actual_hex` missing")))?;
            let actual_bytes = hex::decode(hex_text).map_err(|e| {
                invalid_spec(format!("`extra_receipts[{idx}].actual_hex` invalid hex: {e}"))
            })?;
            let passed = opt_bool(row, "passed", false)?;
            Ok(Receipt {
                check_id: req_str(row, "check_id")?.to_owned(),
                expected_sha256: strip_sha256_prefix(req_str(row, "expected_sha256")?).to_owned(),
                actual_bytes,
                passed,
            })
        })
        .collect()
}

/// Builds newest-first custody events (`JointErrorLineage.lean` cons order) from chronological
/// completed Woland seat turns (`turn:{seq}:{seat_id}`) followed by optional `custody_log` entries.
pub fn build_bout_custody_log(
    recorded_turns: &[Map<String, Value>],
    spec_obj: &Map<String, Value>,
) -> Result<Vec<CustodyEvent>, Refusal> {
    let mut seen_tags = BTreeSet::new();
    let mut chronological = Vec::new();
    for turn in recorded_turns {
        if turn.get("outcome").and_then(Value::as_str) != Some("REPLY") {
            continue;
        }
        let Some(seq) = turn.get("sequence").and_then(Value::as_u64) else {
            continue;
        };
        let Some(seat_id) = turn
            .get("seat_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            continue;
        };
        let tag = format!("turn:{seq}:{seat_id}");
        if !seen_tags.insert(tag.clone()) {
            return Err(invalid_spec(format!("duplicate host turn tag `{tag}`")));
        }
        chronological.push(CustodyEvent::Emit {
            tag,
            origin_actor: seat_id.to_owned(),
        });
    }
    if let Some(extra) = spec_obj.get("custody_log") {
        let arr = extra
            .as_array()
            .ok_or_else(|| invalid_spec("`custody_log` must be an array"))?;
        for (idx, item) in arr.iter().enumerate() {
            let row = item
                .as_object()
                .ok_or_else(|| invalid_spec(format!("`custody_log[{idx}]` must be an object")))?;
            match req_str(row, "kind")? {
                "Emit" => {
                    let tag = req_str(row, "tag")?;
                    let origin_actor = req_str(row, "origin_actor")?;
                    if tag.starts_with("turn:") {
                        return Err(invalid_spec(format!(
                            "`custody_log[{idx}].tag` cannot use reserved `turn:` prefix; got `{tag}`"
                        )));
                    }
                    if !seen_tags.insert(tag.to_string()) {
                        return Err(invalid_spec(format!(
                            "duplicate custody tag `{tag}` in `custody_log[{idx}]`"
                        )));
                    }
                    if origin_actor.starts_with("seat_") {
                        return Err(invalid_spec(format!(
                            "`custody_log[{idx}].origin_actor` `{origin_actor}` is a seat actor and must originate from a recorded host turn, not caller custody_log"
                        )));
                    }
                    chronological.push(CustodyEvent::Emit {
                        tag: tag.to_owned(),
                        origin_actor: origin_actor.to_owned(),
                    });
                }
                "Forward" => {
                    let new_tag = req_str(row, "new_tag")?;
                    let parent_tag = req_str(row, "parent_tag")?;
                    let relay_actor = req_str(row, "relay_actor")?;
                    if new_tag.starts_with("turn:") {
                        return Err(invalid_spec(format!(
                            "`custody_log[{idx}].new_tag` cannot use reserved `turn:` prefix; got `{new_tag}`"
                        )));
                    }
                    if !seen_tags.insert(new_tag.to_string()) {
                        return Err(invalid_spec(format!(
                            "duplicate custody tag `{new_tag}` in `custody_log[{idx}]`"
                        )));
                    }
                    if !seen_tags.contains(parent_tag) {
                        return Err(invalid_spec(format!(
                            "`custody_log[{idx}].parent_tag` `{parent_tag}` has not been emitted or forwarded prior to this event"
                        )));
                    }
                    chronological.push(CustodyEvent::Forward {
                        new_tag: new_tag.to_owned(),
                        parent_tag: parent_tag.to_owned(),
                        relay_actor: relay_actor.to_owned(),
                    });
                }
                other => {
                    return Err(invalid_spec(format!(
                        "`custody_log[{idx}].kind` must be Emit or Forward; got `{other}`"
                    )))
                }
            }
        }
    }
    chronological.reverse();
    Ok(chronological)
}

fn parse_span(row: &Map<String, Value>, idx: usize) -> Result<Option<(u64, u64)>, Refusal> {
    match row.get("span") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Array(arr)) if arr.len() == 2 => {
            let a = arr[0]
                .as_u64()
                .ok_or_else(|| invalid_spec(format!("`reports[{idx}].span[0]` must be u64")))?;
            let b = arr[1]
                .as_u64()
                .ok_or_else(|| invalid_spec(format!("`reports[{idx}].span[1]` must be u64")))?;
            Ok(Some((a, b)))
        }
        Some(_) => Err(invalid_spec(format!(
            "`reports[{idx}].span` must be null or a [start, end] u64 pair"
        ))),
    }
}

fn parse_reports(obj: &Map<String, Value>) -> Result<Vec<ObservationReport>, Refusal> {
    let arr = obj
        .get("reports")
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec("missing array field `reports`"))?;
    arr.iter()
        .enumerate()
        .map(|(idx, item)| {
            let row = item
                .as_object()
                .ok_or_else(|| invalid_spec(format!("`reports[{idx}]` must be an object")))?;
            Ok(ObservationReport {
                tag: req_str(row, "tag")?.to_owned(),
                subject: req_str(row, "subject")?.to_owned(),
                predicate: req_str(row, "predicate")?.to_owned(),
                span: parse_span(row, idx)?,
                lineage: parse_string_list(row, "lineage")?,
            })
        })
        .collect()
}

fn parse_joint_error_table(obj: &Map<String, Value>) -> Result<JointErrorTable, Refusal> {
    let table = obj
        .get("joint_error_table")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_spec("missing object field `joint_error_table`"))?;
    Ok(JointErrorTable {
        p00: parse_rat_pair(table, "p00")?,
        p01: parse_rat_pair(table, "p01")?,
        p10: parse_rat_pair(table, "p10")?,
        p11: parse_rat_pair(table, "p11")?,
    })
}

fn parse_contexts(obj: &Map<String, Value>) -> Result<Vec<ClaimContext>, Refusal> {
    let arr = obj
        .get("contexts")
        .and_then(Value::as_array)
        .ok_or_else(|| invalid_spec("missing array field `contexts`"))?;
    arr.iter()
        .enumerate()
        .map(|(idx, item)| {
            let row = item
                .as_object()
                .ok_or_else(|| invalid_spec(format!("`contexts[{idx}]` must be an object")))?;
            let mask = row
                .get("accepted_mask")
                .and_then(Value::as_u64)
                .ok_or_else(|| invalid_spec(format!("`contexts[{idx}].accepted_mask` must be u64")))?;
            Ok(ClaimContext {
                name: req_str(row, "name")?.to_owned(),
                accepted_mask: mask,
            })
        })
        .collect()
}

/// Evaluates `"non_lying_solver_gate"` when present in `carrier_context`.
pub fn evaluate_optional_bout_solver_terms_gate(
    carrier_context: Option<&Map<String, Value>>,
    checks: &BTreeMap<String, CandidateCheck>,
    selected_candidate_id: &str,
    recorded_turns: &[Map<String, Value>],
) -> Result<Option<BoutSolverTermsGateOutcome>, Refusal> {
    let Some(spec_val) = carrier_context.and_then(|ctx| ctx.get(CARRIER_SOLVER_TERMS_GATE_KEY))
    else {
        return Ok(None);
    };
    if spec_val.is_null() {
        return Ok(None);
    }
    let spec = spec_val
        .as_object()
        .ok_or_else(|| invalid_spec("`non_lying_solver_gate` must be a JSON object"))?;
    evaluate_bout_solver_terms_gate(spec, checks, selected_candidate_id, recorded_turns).map(Some)
}

pub fn evaluate_bout_solver_terms_gate(
    spec: &Map<String, Value>,
    checks: &BTreeMap<String, CandidateCheck>,
    selected_candidate_id: &str,
    recorded_turns: &[Map<String, Value>],
) -> Result<BoutSolverTermsGateOutcome, Refusal> {
    let claim_id = req_str(spec, "claim_id")?.to_owned();
    let bucket_str = req_str(spec, "bucket")?;
    let bucket = parse_bucket(bucket_str, "bucket")?;
    let claim_bucket = match bucket {
        Bucket::Derived => "DERIVED",
        Bucket::Owed => "OWED",
        Bucket::Imagined => "IMAGINED",
    }
    .to_string();
    let receipt_check_status = if bucket == Bucket::Derived {
        "CHECKED".to_string()
    } else {
        "SKIPPED".to_string()
    };
    let gate_spec_sha256 = canonical_spec_sha256(spec)?;
    let holds_on = match spec.get("holds_on") {
        Some(Value::Array(arr)) if arr.is_empty() => Vec::new(),
        _ => parse_string_list(spec, "holds_on")?,
    };
    let supplies_terms = parse_supplies_terms(spec)?;
    let bind_checker = opt_bool(spec, "bind_selected_checker_receipt", true)?;
    let expected_checker_sha = match spec.get("expected_selected_checker_sha256") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(_) => {
            return Err(invalid_spec(
                "`expected_selected_checker_sha256` must be a non-empty string when supplied",
            ))
        }
    };
    let mut receipts = parse_extra_receipts(spec)?;
    if bind_checker {
        match checks.get(selected_candidate_id) {
            Some(check) => {
                let raw_expected = expected_checker_sha
                    .unwrap_or_else(|| check.receipt_sha256().unwrap_or("").to_owned());
                receipts.push(Receipt {
                    check_id: format!("selected_candidate:{selected_candidate_id}"),
                    expected_sha256: strip_sha256_prefix(&raw_expected).to_owned(),
                    actual_bytes: check.receipt_bytes().to_vec(),
                    passed: check.verdict() == CheckerVerdict::Accepted,
                });
            }
            None => {
                if !receipts.is_empty() {
                    receipts.push(Receipt {
                        check_id: format!("selected_candidate:{selected_candidate_id}"),
                        expected_sha256: String::new(),
                        actual_bytes: Vec::new(),
                        passed: false,
                    });
                }
            }
        }
    }

    let claim = Claim {
        claim_id: claim_id.clone(),
        bucket,
        holds_on,
        supplies_terms,
        receipts,
    };
    let custody_log = build_bout_custody_log(recorded_turns, spec)?;
    let subject = req_str(spec, "subject")?;
    let predicate = req_str(spec, "predicate")?;
    let reports = parse_reports(spec)?;
    let joint_error = parse_joint_error_table(spec)?;
    let required_witnesses = req_usize(spec, "required_witnesses")?;
    let n_vars = req_usize(spec, "n_vars")?;
    let contexts = parse_contexts(spec)?;
    let raw_domain_size = req_usize(spec, "raw_domain_size")?;
    let sigma_table = parse_usize_list(spec, "sigma_table")?;
    let query_table = parse_usize_list(spec, "query_table")?;
    let observed_summary = req_usize(spec, "observed_summary")?;

    if raw_domain_size == 0
        || sigma_table.len() != raw_domain_size
        || query_table.len() != raw_domain_size
    {
        return Err(invalid_spec(
            "`raw_domain_size` must be > 0 and equal to `sigma_table.len()` and `query_table.len()`",
        ));
    }

    let query_answer = run_non_lying_solver_gate(
        &claim,
        &custody_log,
        subject,
        predicate,
        &reports,
        &joint_error,
        required_witnesses,
        n_vars,
        &contexts,
        raw_domain_size,
        |raw| sigma_table[raw],
        |raw| query_table[raw],
        observed_summary,
    )
    .map_err(gate_refusal_to_woland)?;

    let effective_independent_witnesses =
        effective_witness_count(&custody_log, subject, predicate, &reports, &joint_error);
    let consistent_context_witness =
        check_context_book(n_vars, &contexts).map_err(gate_refusal_to_woland)?;

    Ok(BoutSolverTermsGateOutcome {
        claim_id,
        claim_bucket,
        receipt_check_status,
        gate_spec_sha256,
        query_answer,
        effective_independent_witnesses,
        consistent_context_witness,
        recorded_seat_turns: recorded_turns.len(),
    })
}

// Origin: omega_engine/crates_rs/omega_woland/src/bout_claim_terms_gate.rs
// Claim: urn:omega:crates_rs:omega-woland:bout-claim-terms-gate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
