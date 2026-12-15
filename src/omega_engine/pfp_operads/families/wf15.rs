//! WF15, adversary tribunal: prosecutor and defender commit before reveal; only the model check rules.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf15:v1

use std::collections::BTreeMap;

use crate::datum::Datum;

use super::layer4::commitment;
use super::layer678::{as_map, kripke_sat};
use super::{refused, require, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF15",
    name: "Adversary tribunal",
    host_check: "kripke_box_witness_check",
    validate,
    walk,
};

const ROLES: [&str; 2] = ["prosecutor", "defender"];

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    if task.get("relation").and_then(Datum::as_list).is_none()
        || task.get("valuation").and_then(as_map).is_none()
    {
        return Err("model required".to_owned());
    }
    let formula = task
        .get("formula")
        .and_then(Datum::as_list)
        .filter(|f| f.len() == 2 && f[0].as_text() == Some("box"))
        .ok_or_else(|| "the claim must be [box, psi]".to_owned())?;
    let _ = formula;
    let world = task.get("world");
    let in_worlds = task
        .get("worlds")
        .and_then(Datum::as_list)
        .is_some_and(|ws| world.is_some_and(|w| ws.contains(w)));
    if !in_worlds {
        return Err("world must be a model world".to_owned());
    }
    Ok(())
}

fn py_commit_display(v: Option<&Datum>) -> String {
    match v {
        None | Some(Datum::Null) => "None".to_owned(),
        Some(Datum::Text(s)) => s.clone(),
        Some(Datum::Bool(true)) => "True".to_owned(),
        Some(Datum::Bool(false)) => "False".to_owned(),
        Some(other) => other.canonical(),
    }
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let base_prompt = run.prompt();
    let mut commits: BTreeMap<&str, Option<Datum>> = BTreeMap::new();
    for role in ROLES {
        let reply = run.ask(
            &format!("{role}:commit"),
            format!("{base_prompt}\nRole: {role}. Send only a commitment."),
        )?;
        let Some(Datum::Map(map)) = reply else {
            return Err(Stop::Malformed(format!("{role} commitment missing")));
        };
        commits.insert(role, map.get("commitment").cloned());
    }

    let mut reveals: BTreeMap<&str, Datum> = BTreeMap::new();
    for role in ROLES {
        let c_opt = commits.get(role).and_then(Option::as_ref);
        let c_disp = py_commit_display(c_opt);
        let reply = run.ask(
            &format!("{role}:reveal"),
            format!("{base_prompt}\nRole: {role}. Open {c_disp}."),
        )?;
        let Some(Datum::Map(r)) = reply else {
            return Err(Stop::Malformed(format!("{role} opening missing")));
        };
        let Some(salt) = r.get("salt").and_then(Datum::as_text) else {
            return Err(Stop::Malformed("opening needs salt, claim".to_owned()));
        };
        let Some(claim) = r.get("claim").filter(|d| d.is_map()) else {
            return Err(Stop::Malformed("opening needs salt, claim".to_owned()));
        };
        let expected = commitment(salt, claim);
        let matched = c_opt.and_then(Datum::as_text) == Some(expected.as_str());
        if !checks.record(
            &format!("{role}_opening_matches_commitment"),
            matched,
            &Datum::text(c_disp),
        ) {
            return Ok(refused(
                "COMMITMENT_MISMATCH",
                Datum::map([("role", Datum::text(role))]),
            ));
        }
        reveals.insert(role, claim.clone());
    }

    let pros = &reveals["prosecutor"];
    let defn = &reveals["defender"];
    require(
        pros.get("holds") == Some(&Datum::Bool(false))
            && defn.get("holds") == Some(&Datum::Bool(true)),
        "prosecutor claims failure, defender claims truth",
    )?;

    let w_datum = run
        .task
        .get("world")
        .ok_or_else(|| Stop::Malformed("world required".to_owned()))?;
    let w_str = w_datum
        .as_text()
        .ok_or_else(|| Stop::Malformed("world must be a string".to_owned()))?;
    let formula = run
        .task
        .get("formula")
        .ok_or_else(|| Stop::Malformed("formula required".to_owned()))?;
    let psi = &formula.as_list().unwrap()[1];
    let witness = pros.get("witness").cloned().unwrap_or(Datum::Null);
    let rel = run.task.get("relation").and_then(Datum::as_list).unwrap();
    let edge_candidate = Datum::List(vec![w_datum.clone(), witness.clone()]);
    let is_succ = rel.contains(&edge_candidate);
    let confirmed = if is_succ {
        let wit_s = witness
            .as_text()
            .ok_or_else(|| Stop::Malformed("witness world must be a string".to_owned()))?;
        !kripke_sat(run.task, psi, wit_s).map_err(Stop::Malformed)?
    } else {
        false
    };
    let truth = kripke_sat(run.task, formula, w_str).map_err(Stop::Malformed)?;
    if confirmed {
        checks.record("prosecution_confirmed_by_failing_case", true, &witness);
        return Ok(checks.judge("PROSECUTION_UPHELD", Datum::map([("witness", witness)])));
    }
    if !checks.record("defence_holds_at_every_successor", truth, w_datum) {
        return Ok(refused(
            "UNCONFIRMED_PROSECUTION",
            Datum::map([("prosecution_witness", witness)]),
        ));
    }
    Ok(checks.judge(
        "DEFENCE_UPHELD",
        Datum::map([("prosecution_witness", witness)]),
    ))
}
