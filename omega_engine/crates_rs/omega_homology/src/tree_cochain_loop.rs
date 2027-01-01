//! The simplicial retraction turn loop over a tree-cochain repair, and the
//! exact triad scaling and evidence digests of the PFP retraction turn.
//! AuthorityEffect: None.
//!
//! Ported from the PFP Python modules `cochain_gradient_hook.py` and
//! `retraction.py`. Evidence digests are `sha256:` over the bytes Python's
//! `json.dumps(sort_keys=True, indent=2, ensure_ascii=True)` wrote, plus a final
//! newline, so the Rust and the former Python digests agree.

use crate::tree_cochain::{
    python_ascii_string, solve_gradient, Cochain, CochainCarrier, CochainRefusal, CochainResult,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::Value;
use sha2::{Digest, Sha256};

/// Upper bound on loop turns, so one request cannot spin without end.
pub const MAX_LOOP_TURNS: i64 = 10_000;

/// Configuration and counters of the gradient injection hook.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hook {
    pub enabled: bool,
    pub stationary_loop_threshold: i64,
    pub inject_mode: String,
    pub stationary_loops: i64,
    pub turns_evaluated: i64,
    pub injections_count: i64,
}

impl Hook {
    /// The hook the loop builds when the caller passes none.
    pub fn default_for(mode: &str) -> Self {
        let hinted = mode == "hinted";
        Self {
            enabled: hinted,
            stationary_loop_threshold: 3,
            inject_mode: if hinted { "always" } else { "disabled" }.to_owned(),
            stationary_loops: 0,
            turns_evaluated: 0,
            injections_count: 0,
        }
    }

    fn should_inject(&self) -> bool {
        if !self.enabled || self.inject_mode == "disabled" {
            return false;
        }
        match self.inject_mode.as_str() {
            "always" => true,
            "on_stationary_loop" => self.stationary_loops >= self.stationary_loop_threshold,
            _ => false,
        }
    }

    fn record_turn_step(&mut self, prior: &BigRational, new: &BigRational, is_exact: bool) {
        self.turns_evaluated += 1;
        if is_exact || new < prior {
            self.stationary_loops = 0;
        } else {
            self.stationary_loops += 1;
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TurnRecord {
    pub turn_index: i64,
    pub move_type: &'static str,
    pub claims_snapshot: Vec<(String, String)>,
    pub holonomy_sum: BigRational,
    pub is_descent: bool,
    pub is_exact: bool,
    pub stationary_loop_detected: bool,
    pub hook_injected: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoopReceipt {
    pub task_id: String,
    pub mode: String,
    pub turns_count: i64,
    pub initial_holonomy_sum: BigRational,
    pub final_holonomy_sum: BigRational,
    pub stationary_loops: i64,
    pub terminal_verdict: &'static str,
    pub loop_prevented: bool,
    pub injections_count: i64,
    pub turns: Vec<TurnRecord>,
    pub evidence_sha256: String,
    pub claim_hygiene: Vec<(&'static str, String)>,
}

fn upsert<K: PartialEq, V>(entries: &mut Vec<(K, V)>, key: K, value: V) {
    match entries.iter_mut().find(|(k, _)| *k == key) {
        Some(slot) => slot.1 = value,
        None => entries.push((key, value)),
    }
}

fn snapshot(carrier: &CochainCarrier, cochain: &Cochain) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (u, v) in &carrier.edges {
        upsert(&mut out, format!("{u}->{v}"), cochain.get(u, v).to_string());
    }
    out
}

/// Run the turn loop: hinted turns apply the full chord repair, others cut the
/// first chord by one. The caller's hook counters carry over and are updated.
pub fn run_loop(
    task_id: &str,
    carrier: &CochainCarrier,
    claims: &Cochain,
    mode: &str,
    max_turns: i64,
    hook: &mut Hook,
) -> CochainResult<LoopReceipt> {
    if max_turns > MAX_LOOP_TURNS {
        return Err(CochainRefusal::new(
            "MAX_TURNS_EXCEEDED",
            format!("max_turns {max_turns} exceeds {MAX_LOOP_TURNS}"),
        ));
    }
    let mut current = claims.clone();
    let (tree, chords) = carrier.spanning_tree(None)?;
    let cycles = carrier.fundamental_cycles(&tree, &chords)?;
    let initial = current.holonomy_sum(&cycles);
    let mut current_phi = initial.clone();
    let mut turns: Vec<TurnRecord> = Vec::new();
    let mut turns_count = 0i64;
    let mut stationary = 0i64;
    while turns_count < max_turns {
        turns_count += 1;
        if current_phi.is_zero() {
            turns.push(TurnRecord {
                turn_index: turns_count,
                move_type: "VERIFY",
                claims_snapshot: snapshot(carrier, &current),
                holonomy_sum: BigRational::zero(),
                is_descent: false,
                is_exact: true,
                stationary_loop_detected: false,
                hook_injected: false,
            });
            break;
        }
        let injected = mode == "hinted" && hook.should_inject();
        let (candidate, move_type) = if injected {
            let gradient = solve_gradient(carrier, &current)?;
            hook.injections_count += 1;
            (gradient.repaired, "CUT_GRADIENT_INJECTED")
        } else {
            let mut cut = current.clone();
            if let Some((u, v)) = chords.first() {
                cut.set(
                    (u.clone(), v.clone()),
                    current.get(u, v) - BigRational::one(),
                );
            }
            (cut, "CUT_UNCOORDINATED")
        };
        let new_phi = candidate.holonomy_sum(&cycles);
        let is_descent = new_phi < current_phi;
        let is_exact = new_phi.is_zero();
        let loop_detected;
        if is_exact || is_descent {
            stationary = 0;
            loop_detected = false;
            current = candidate;
            current_phi = new_phi.clone();
        } else {
            stationary += 1;
            loop_detected = stationary >= hook.stationary_loop_threshold;
        }
        hook.record_turn_step(&current_phi, &new_phi, is_exact);
        turns.push(TurnRecord {
            turn_index: turns_count,
            move_type,
            claims_snapshot: snapshot(carrier, &current),
            holonomy_sum: new_phi,
            is_descent,
            is_exact,
            stationary_loop_detected: loop_detected,
            hook_injected: injected,
        });
        if is_exact {
            continue;
        }
        if loop_detected && turns_count >= 6 {
            break;
        }
    }
    let (verdict, prevented) = if current_phi.is_zero() {
        ("ACCEPTED_ZERO_DEFECT", stationary == 0)
    } else if stationary >= hook.stationary_loop_threshold {
        ("STATIONARY_LOOP_TRAP", false)
    } else {
        ("SURVIVOR_OBSTRUCTION", false)
    };
    let evidence = serde_json::json!({
        "task_id": task_id,
        "complex_id": carrier.complex_id,
        "mode": mode,
        "initial_holonomy_sum": initial.to_string(),
        "final_holonomy_sum": current_phi.to_string(),
        "turns_count": turns_count,
        "stationary_loops": stationary,
        "terminal_verdict": verdict,
    });
    let evidence_sha256 = indented_digest(&evidence)?;
    let (id, n, rank) = (
        &carrier.complex_id,
        carrier.vertices.len(),
        carrier.cycle_rank(),
    );
    let claim_hygiene = vec![
        ("supports", format!(
            "Demonstrates in this finite setting that the cochain gradient injection hook \
             prevents stationary loop deadlocks on {id} (N={n}, b_1={rank}). \
             Mode {mode} reached {verdict} in {turns_count} turns with final cycle holonomy sum {current_phi} \
             and {stationary} stationary loops."
        )),
        ("does_not_support", "Does not prove that arbitrary black-box neural networks will adhere to prompt guidance under all token regimes; \
             does not claim polynomial solvability of NP-hard combinatorial obstacles without declared structure.".to_owned()),
        ("narrowest_claim", format!(
            "For simplicial complex {id} with cycle rank {rank}, exact rational \
             cochain gradient injection extinguishes all {rank} cycle residuals in a single CUT turn, \
             reducing stationary loops from >= {} (unhinted) to 0 (hinted).",
            hook.stationary_loop_threshold
        )),
        ("next_test", "Deploy the cochain gradient injection hook into live multi-agent dialogue sessions with external language models.".to_owned()),
    ];
    Ok(LoopReceipt {
        task_id: task_id.to_owned(),
        mode: mode.to_owned(),
        turns_count,
        initial_holonomy_sum: initial,
        final_holonomy_sum: current_phi,
        stationary_loops: stationary,
        terminal_verdict: verdict,
        loop_prevented: prevented,
        injections_count: hook.injections_count,
        turns,
        evidence_sha256,
        claim_hygiene,
    })
}

fn lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let r = &x % &y;
        x = y;
        y = r;
    }
    (a / x) * b
}

/// Scale every `(gamma_2, phi_1)` pair by the least common denominator of all of
/// them, so the triads compare as integers. Returns the scale and the numerators.
pub fn scaled_triads(
    scores: &[(BigRational, BigRational)],
) -> CochainResult<(BigInt, Vec<(BigInt, BigInt)>)> {
    let mut scale = BigInt::one();
    for (gamma, phi) in scores {
        if gamma.is_negative() || phi.is_negative() {
            return Err(CochainRefusal::new(
                "TRIAD_NEGATIVE",
                "gamma_2 and phi_1 must be non-negative rationals",
            ));
        }
        scale = lcm(&lcm(&scale, gamma.denom()), phi.denom());
    }
    let factor = BigRational::from_integer(scale.clone());
    let mut out = Vec::with_capacity(scores.len());
    for (gamma, phi) in scores {
        let (g, p) = (gamma * &factor, phi * &factor);
        if !g.is_integer() || !p.is_integer() {
            return Err(CochainRefusal::new(
                "TRIAD_SCALE_INEXACT",
                format!("scale {scale} does not clear the triad"),
            ));
        }
        out.push((g.to_integer(), p.to_integer()));
    }
    Ok((scale, out))
}

fn integer_text(number: &serde_json::Number) -> Option<String> {
    let text = number.to_string();
    let digits = text.strip_prefix('-').unwrap_or(&text);
    (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())).then_some(text)
}

fn write_indented(value: &Value, depth: usize, out: &mut String) -> CochainResult<()> {
    let pad = |d: usize| "  ".repeat(d);
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => out.push_str(&integer_text(n).ok_or_else(|| {
            CochainRefusal::new("EVIDENCE_FLOAT", format!("non-integer number {n}"))
        })?),
        Value::String(s) => out.push_str(&python_ascii_string(s)),
        Value::Array(items) if items.is_empty() => out.push_str("[]"),
        Value::Object(map) if map.is_empty() => out.push_str("{}"),
        Value::Array(items) => {
            out.push_str("[\n");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&pad(depth + 1));
                write_indented(item, depth + 1, out)?;
            }
            out.push('\n');
            out.push_str(&pad(depth));
            out.push(']');
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push_str("{\n");
            for (i, key) in keys.iter().enumerate() {
                if i > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&pad(depth + 1));
                out.push_str(&python_ascii_string(key));
                out.push_str(": ");
                write_indented(&map[*key], depth + 1, out)?;
            }
            out.push('\n');
            out.push_str(&pad(depth));
            out.push('}');
        }
    }
    Ok(())
}

/// The bytes of the PFP solver canonical form: sorted keys, two-space indent,
/// ASCII escapes, final newline. Non-integer numbers are refused.
pub fn indented_bytes(value: &Value) -> CochainResult<Vec<u8>> {
    let mut out = String::new();
    write_indented(value, 0, &mut out)?;
    out.push('\n');
    Ok(out.into_bytes())
}

/// `sha256:` and the hex digest of [`indented_bytes`].
pub fn indented_digest(value: &Value) -> CochainResult<String> {
    let bytes = indented_bytes(value)?;
    let digest = Sha256::digest(&bytes);
    Ok(format!("sha256:{}", hex::encode(digest)))
}

const EVIDENCE_REQUIRED: [&str; 4] = ["task_id", "turn_index", "delta", "verdict"];
const EVIDENCE_OPTIONAL: [&str; 3] = ["prior_score", "new_score", "error"];

/// Digest one retraction turn evidence record after checking its fields.
pub fn retraction_evidence(record: &Value) -> CochainResult<String> {
    let map = record
        .as_object()
        .ok_or_else(|| CochainRefusal::new("EVIDENCE_SHAPE", "record must be an object"))?;
    if let Some(key) = map.keys().find(|k| {
        !EVIDENCE_REQUIRED.contains(&k.as_str()) && !EVIDENCE_OPTIONAL.contains(&k.as_str())
    }) {
        return Err(CochainRefusal::new(
            "EVIDENCE_SHAPE",
            format!("unknown field {key}"),
        ));
    }
    if let Some(key) = EVIDENCE_REQUIRED.iter().find(|k| !map.contains_key(**k)) {
        return Err(CochainRefusal::new(
            "EVIDENCE_SHAPE",
            format!("missing field {key}"),
        ));
    }
    indented_digest(record)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indented_bytes_match_python_layout() {
        let value = serde_json::json!({"b": [1, [], {}], "a": "é"});
        let text = String::from_utf8(indented_bytes(&value).unwrap()).unwrap();
        assert_eq!(
            text,
            "{\n  \"a\": \"\\u00e9\",\n  \"b\": [\n    1,\n    [],\n    {}\n  ]\n}\n"
        );
    }

    #[test]
    fn triads_share_one_scale() {
        let q = |n: i64, d: i64| BigRational::new(n.into(), d.into());
        let (scale, triads) = scaled_triads(&[(q(1, 2), q(3, 4)), (q(1, 3), q(0, 1))]).unwrap();
        assert_eq!(scale, BigInt::from(12));
        assert_eq!(triads[0], (BigInt::from(6), BigInt::from(9)));
        assert_eq!(triads[1], (BigInt::from(4), BigInt::from(0)));
        assert_eq!(
            scaled_triads(&[(q(-1, 2), q(0, 1))]).unwrap_err().code,
            "TRIAD_NEGATIVE"
        );
    }

    #[test]
    fn evidence_refuses_unknown_and_missing_fields() {
        let bad = serde_json::json!({"task_id": "t", "turn_index": 0, "delta": [], "verdict": "X", "extra": 1});
        assert_eq!(
            retraction_evidence(&bad).unwrap_err().code,
            "EVIDENCE_SHAPE"
        );
        let short = serde_json::json!({"task_id": "t"});
        assert_eq!(
            retraction_evidence(&short).unwrap_err().code,
            "EVIDENCE_SHAPE"
        );
    }
}
