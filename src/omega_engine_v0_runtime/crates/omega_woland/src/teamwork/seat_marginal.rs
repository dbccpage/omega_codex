//! Exact leave-one-out of host-reproduced findings per model seat.
//!
//! This is accounting on the statuses the caller already recorded. It does not
//! rerun a seat and it does not decide a status. AuthorityEffect: None.
use super::{array, field, refuse, render_exact, string, Out};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use omega_symbol_game_runtime::refusal::Refusal;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct MarginalRow {
    runs_present: u64,
    settled_runs: u64,
    reproduced_raised: u64,
    refuted_raised: u64,
    open_raised: u64,
    marginal_reproduced: u64,
}

fn marginal_floor(payload: &Value) -> Result<u64, Refusal> {
    let Some(value) = payload.get("min_settled_runs") else {
        return Err(refuse("SEAT_MARGINAL_FLOOR_REQUIRED", ""));
    };
    let Value::Number(number) = value else {
        return Err(refuse("SEAT_MARGINAL_FLOOR_REQUIRED", value));
    };
    let text = number.to_string();
    if text.contains(['.', 'e', 'E']) || text.starts_with('-') {
        return Err(refuse("SEAT_MARGINAL_FLOOR_REQUIRED", value));
    }
    let parsed = text.parse::<u64>().map_err(|_| refuse("SEAT_MARGINAL_FLOOR_REQUIRED", value))?;
    if parsed < 1 {
        return Err(refuse("SEAT_MARGINAL_FLOOR_REQUIRED", value));
    }
    Ok(parsed)
}

fn claim_identity(finding: &Value) -> Result<String, Refusal> {
    let text = finding.get("claim_sha256").and_then(Value::as_str).unwrap_or("");
    let hex = text.len() == 64
        && text.bytes().all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte));
    if hex {
        Ok(text.to_owned())
    } else {
        Err(refuse("SEAT_FINDING_IDENTITY_REQUIRED", ""))
    }
}

fn finding_status(finding: &Value) -> Result<String, Refusal> {
    match finding.get("adjudication").and_then(|item| item.get("status")).and_then(Value::as_str) {
        Some(status @ ("REPRODUCED" | "REFUTED" | "OPEN")) => Ok(status.to_owned()),
        _ => Err(refuse("SEAT_ADJUDICATION_UNKNOWN", "")),
    }
}

/// `(canonical scope JSON, candidate_sha256, claim_sha256)` plus the status.
fn marginal_finding(finding: &Value) -> Result<((String, String, String), String), Refusal> {
    let scope = field(finding, "scope")?;
    if !scope.is_object() {
        return Err(refuse("YARDSTICK_FIELD_NOT_MAPPING", "scope"));
    }
    let canonical = serde_json::to_string(scope).map_err(|err| refuse("YARDSTICK_FIELD_NOT_MAPPING", err))?;
    let key = (canonical, string(finding, "candidate_sha256")?, claim_identity(finding)?);
    Ok((key, finding_status(finding)?))
}

/// The caller passes `min_settled_runs` on every call. There is no default. A missing
/// floor, or a floor that is not a JSON integer `>= 1`, is refused
/// (`SEAT_MARGINAL_FLOOR_REQUIRED`).
///
/// Only `communication == "pfp"` contributions are seats. Any other contribution is
/// counted in `excluded_non_model_contributions` and does not enter the key space.
///
/// A key is the canonical scope JSON, `candidate_sha256`, and `claim_sha256`. The claim
/// digest must be 64 lowercase hex characters (`SEAT_FINDING_IDENTITY_REQUIRED`). A key
/// is reproduced when its adjudication status is `REPRODUCED`. Two different statuses for
/// one key in a run are refused (`SEAT_ADJUDICATION_CONFLICT`). An unknown or missing
/// status is refused (`SEAT_ADJUDICATION_UNKNOWN`); a missing status is never read as
/// `REFUTED` or `OPEN`. Different claims at one location are different keys.
///
/// A run is settled when no key in it is `OPEN`. A seat's marginal in a settled run is
/// the number of reproduced keys that seat raised and no other seat raised. Removing that
/// seat's contribution drops exactly those keys and nothing else changes
/// (`counterfactual`: `ACCOUNTING_ONLY`).
///
/// A row is `MEASURED` only when `settled_runs >= min_settled_runs`. Otherwise the status
/// is `INSUFFICIENT_EVIDENCE`, which means not measured, not that the seat has no value.
/// `marginal_per_settled_run` is exact rational text, or null when `settled_runs` is 0.
/// Rows are sorted by `role_id`.
pub(super) fn seat_marginal_op(payload: &Value) -> Out {
    let floor = marginal_floor(payload)?;
    let mut excluded = 0u64;
    let mut seats: BTreeMap<String, MarginalRow> = BTreeMap::new();
    for run in array(payload, "runs")? {
        let _run_id = string(run, "run_id")?;
        let mut keys: BTreeMap<(String, String, String), String> = BTreeMap::new();
        let mut by_seat: BTreeMap<String, BTreeSet<(String, String, String)>> = BTreeMap::new();
        let mut present: BTreeSet<String> = BTreeSet::new();
        for contrib in array(run, "contributions")? {
            let communication = string(contrib, "communication")?;
            let role = string(contrib, "role_id")?;
            let _worker = string(contrib, "worker")?;
            let _model = string(contrib, "model")?;
            let parsed = array(contrib, "findings")?
                .iter()
                .map(marginal_finding)
                .collect::<Result<Vec<_>, _>>()?;
            if communication != "pfp" {
                excluded += 1;
                continue;
            }
            present.insert(role.clone());
            let own = by_seat.entry(role).or_default();
            for (key, status) in parsed {
                if let Some(prior) = keys.get(&key) {
                    if prior != &status {
                        return Err(refuse("SEAT_ADJUDICATION_CONFLICT", ""));
                    }
                } else {
                    keys.insert(key.clone(), status);
                }
                own.insert(key);
            }
        }
        let settled = keys.values().all(|status| status != "OPEN");
        let mut owners: BTreeMap<(String, String, String), BTreeSet<String>> = BTreeMap::new();
        for (role, own) in &by_seat {
            for key in own {
                if keys.get(key).is_some_and(|status| status == "REPRODUCED") {
                    owners.entry(key.clone()).or_default().insert(role.clone());
                }
            }
        }
        for role in &present {
            let row = seats.entry(role.clone()).or_default();
            row.runs_present += 1;
            let own = by_seat.get(role);
            if let Some(own) = own {
                for key in own {
                    match keys.get(key).map(String::as_str) {
                        Some("REPRODUCED") => row.reproduced_raised += 1,
                        Some("REFUTED") => row.refuted_raised += 1,
                        Some("OPEN") => row.open_raised += 1,
                        _ => {}
                    }
                }
                if settled {
                    let marginal = own
                        .iter()
                        .filter(|key| {
                            owners.get(*key).is_some_and(|set| set.len() == 1 && set.contains(role))
                        })
                        .count();
                    row.marginal_reproduced += u64::try_from(marginal).unwrap_or(0);
                }
            }
            if settled {
                row.settled_runs += 1;
            }
        }
    }
    let rows: Vec<Value> = seats
        .iter()
        .map(|(role, row)| {
            let per = if row.settled_runs == 0 {
                Value::Null
            } else {
                Value::String(render_exact(&Q::new(
                    BigInt::from(row.marginal_reproduced),
                    BigInt::from(row.settled_runs),
                )))
            };
            let status = if row.settled_runs >= floor { "MEASURED" } else { "INSUFFICIENT_EVIDENCE" };
            json!({
                "role_id": role,
                "runs_present": row.runs_present,
                "settled_runs": row.settled_runs,
                "reproduced_raised": row.reproduced_raised,
                "refuted_raised": row.refuted_raised,
                "open_raised": row.open_raised,
                "marginal_reproduced": row.marginal_reproduced,
                "marginal_per_settled_run": per,
                "status": status,
            })
        })
        .collect();
    Ok(json!({
        "excluded_non_model_contributions": excluded,
        "counterfactual": "ACCOUNTING_ONLY",
        "seats": rows,
    }))
}
