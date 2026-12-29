//! WF28, eight-role audit dialogue: eight roles in fixed order repair a potential; only the host defect decides.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf28:v1

use num_traits::{Signed, Zero};

use crate::datum::Datum;
use crate::exact::Rational;
use crate::graph::Graph;

use super::layer4::seal_chain;
use super::layer678::{as_map, datum_as_rational};
use super::{refused, require, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF28",
    name: "Eight-role audit dialogue",
    host_check: "strict_l1_defect_descent",
    validate,
    walk,
};

const ROLES: [&str; 8] = [
    "proposer",
    "adversary",
    "solver",
    "overconfidence_probe",
    "stabilizer",
    "schema_auditor",
    "truth_repair",
    "terminal_arbiter",
];
const STATE_ROLES: [&str; 4] = ["proposer", "solver", "stabilizer", "truth_repair"];

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    let edges = task
        .get("edges")
        .and_then(Datum::as_list)
        .ok_or_else(|| "edges and c required".to_owned())?;
    let c = task
        .get("c")
        .and_then(Datum::as_list)
        .ok_or_else(|| "edges and c required".to_owned())?;
    if edges.len() != c.len() {
        return Err("one value per edge".to_owned());
    }
    Ok(())
}

fn l1_defect(edges_raw: &[Datum], c: &[Rational], phi: &[Rational]) -> Result<Rational, String> {
    let mut total = Rational::zero();
    for (edge_d, ci) in edges_raw.iter().zip(c) {
        let [u_d, v_d] = edge_d
            .as_list()
            .ok_or_else(|| "edge must be [u, v]".to_owned())?
        else {
            return Err("edge must be [u, v]".to_owned());
        };
        let u = u_d
            .as_count()
            .filter(|&idx| idx < phi.len())
            .ok_or_else(|| "edge vertex out of range for phi".to_owned())?;
        let v = v_d
            .as_count()
            .filter(|&idx| idx < phi.len())
            .ok_or_else(|| "edge vertex out of range for phi".to_owned())?;
        let diff = ci - (&phi[v] - &phi[u]);
        total += diff.abs();
    }
    Ok(total)
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let edges_datum = run
        .task
        .get("edges")
        .ok_or_else(|| Stop::Malformed("edges required".to_owned()))?;
    let edges_raw = edges_datum
        .as_list()
        .ok_or_else(|| Stop::Malformed("edges must be a list".to_owned()))?;
    let g = Graph::read(edges_datum)
        .ok_or_else(|| Stop::Malformed("each edge must be [u, v]".to_owned()))?;
    let n = g.names().len();
    let c: Vec<Rational> = run
        .task
        .get("c")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("c required".to_owned()))?
        .iter()
        .map(|v| datum_as_rational(v, "c"))
        .collect::<Result<_, _>>()
        .map_err(Stop::Malformed)?;

    let base_prompt = run.prompt();
    let mut frozen: Vec<Datum> = Vec::new();
    let mut defects: Vec<Rational> = Vec::new();

    for role in ROLES {
        let head = seal_chain(run.task, &frozen)
            .last()
            .cloned()
            .unwrap_or_default();
        let frozen_json = Datum::List(frozen.clone()).canonical();
        let prompt = format!(
            "{base_prompt}\nRole: {role}\nFrozen outputs: {frozen_json}\nSeal head: {head}"
        );
        let Some(reply) = run.ask(role, prompt)? else {
            return Ok(refused(
                "NO_ADMISSIBLE_REPLY",
                Datum::map([("role", Datum::text(role))]),
            ));
        };
        let Some(content) = as_map(reply) else {
            return Err(Stop::Malformed(format!("{role}: reply must be an object")));
        };
        let seen_ok = content.get("seen").and_then(Datum::as_text) == Some(head.as_str());
        if !checks.record(
            &format!("{role}:sees_frozen_outputs"),
            seen_ok,
            &Datum::text(head),
        ) {
            return Ok(refused(
                "STALE_VIEW",
                Datum::map([("role", Datum::text(role))]),
            ));
        }
        let no_claim = !content.contains_key("accept") && !content.contains_key("certify");
        if !checks.record(
            &format!("{role}:no_acceptance_claim"),
            no_claim,
            &Datum::text(role),
        ) {
            return Ok(refused(
                "ROLE_CANNOT_ACCEPT",
                Datum::map([("role", Datum::text(role))]),
            ));
        }
        if STATE_ROLES.contains(&role) {
            let Some(phi_list) = content.get("phi").and_then(Datum::as_list) else {
                return Err(Stop::Malformed(format!("{role}: phi[n]")));
            };
            require(phi_list.len() == n, &format!("{role}: phi[n]"))?;
            let phi: Vec<Rational> = phi_list
                .iter()
                .map(|x| datum_as_rational(x, "phi"))
                .collect::<Result<_, _>>()
                .map_err(Stop::Malformed)?;
            let d = l1_defect(edges_raw, &c, &phi).map_err(Stop::Malformed)?;
            let descending = defects.last().is_none_or(|prev| &d < prev);
            let ev = Datum::text(format!("{}|{d}", defects.len()));
            if !checks.record(&format!("{role}:strict_l1_descent"), descending, &ev) {
                let mut all_defs: Vec<Datum> =
                    defects.iter().map(|x| Datum::text(x.to_string())).collect();
                all_defs.push(Datum::text(d.to_string()));
                return Ok(refused(
                    "DEFECT_NOT_DESCENDING",
                    Datum::map([
                        ("role", Datum::text(role)),
                        ("defects", Datum::List(all_defs)),
                    ]),
                ));
            }
            defects.push(d);
        } else {
            require(
                content.get("finding").and_then(Datum::as_text).is_some()
                    && !content.contains_key("phi"),
                &format!("{role}: finding only"),
            )?;
        }
        frozen.push(reply.clone());
    }

    let trace: Vec<Datum> = defects.iter().map(|x| Datum::text(x.to_string())).collect();
    let final_zero = defects.last().is_some_and(Zero::is_zero);
    checks.record("final_defect_zero", final_zero, &Datum::List(trace.clone()));
    Ok(checks.judge(
        "AUDIT_CLOSED",
        Datum::map([("defects", Datum::List(trace))]),
    ))
}
