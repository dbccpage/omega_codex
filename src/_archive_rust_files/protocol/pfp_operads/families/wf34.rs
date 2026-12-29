//! WF34, future-faithful compression and bounded context.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf34:v1

use std::collections::BTreeSet;

use num_bigint::BigInt;
use num_traits::{Euclid, Zero};

use crate::datum::Datum;
use crate::graph::Graph;

use super::layer4::sha256_bytes;
use super::layer5::ints;
use super::layer678::as_map;
use super::xor::flips;
use super::{no_reply, require, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF34",
    name: "Future-faithful compression and bounded context",
    host_check: "continuation_verdict_equality",
    validate,
    walk,
};

const COMPRESSED_KEYS: [&str; 4] = ["champion", "evidence", "recent", "root"];

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    if task
        .get("history")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .is_none()
    {
        return Err("history required".to_owned());
    }
    if task
        .get("continuations")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .is_none()
    {
        return Err("continuations required".to_owned());
    }
    Ok(())
}

fn odd_cycle_count(g: &Graph, labels: &[BigInt], flip_set: &BTreeSet<usize>) -> usize {
    let two = BigInt::from(2);
    let c: Vec<BigInt> = labels
        .iter()
        .enumerate()
        .map(|(i, x)| {
            let bit = if flip_set.contains(&i) {
                BigInt::from(1)
            } else {
                BigInt::zero()
            };
            (x + bit).rem_euclid(&two)
        })
        .collect();
    g.fundamental_cycles()
        .into_iter()
        .filter(|cyc| {
            let s = cyc.iter().fold(BigInt::zero(), |acc, &(i, sign)| {
                acc + BigInt::from(sign) * &c[i]
            });
            !s.rem_euclid(&two).is_zero()
        })
        .count()
}

struct StateView<'a> {
    champion: &'a Datum,
    recent: &'a [Datum],
    evidence: &'a [Datum],
}

fn cont_verdict(
    g: &Graph,
    labels: &[BigInt],
    m: usize,
    state: &StateView<'_>,
    cont: &Datum,
) -> Result<&'static str, String> {
    let cont_map = as_map(cont).ok_or_else(|| "continuation must be an object".to_owned())?;
    let f = flips(cont_map.get("flip"), m)?;
    let recent_sets: Vec<BTreeSet<usize>> = state
        .recent
        .iter()
        .map(|r| flips(Some(r), m))
        .collect::<Result<_, _>>()?;
    if recent_sets.contains(&f) {
        return Ok("REPEAT");
    }
    if let Some(cites) = cont_map.get("cites") {
        if !state.evidence.contains(cites) {
            return Ok("UNKNOWN_REFERENCE");
        }
    }
    let champ_f = flips(Some(state.champion), m)?;
    let champ_odd = odd_cycle_count(g, labels, &champ_f);
    let cont_odd = odd_cycle_count(g, labels, &f);
    Ok(if cont_odd < champ_odd {
        "IMPROVES"
    } else {
        "NO_PROGRESS"
    })
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let Some(reply) = run.ask("solve", run.prompt())? else {
        return Ok(no_reply());
    };
    let Some(content) = as_map(reply) else {
        return Err(Stop::Malformed("compressed state keys".to_owned()));
    };
    let keys: Vec<&str> = content.keys().map(String::as_str).collect();
    require(keys == COMPRESSED_KEYS, "compressed state keys")?;
    let Some(cand_recent) = content.get("recent").and_then(Datum::as_list) else {
        return Err(Stop::Malformed("lists required".to_owned()));
    };
    let Some(cand_evidence) = content.get("evidence").and_then(Datum::as_list) else {
        return Err(Stop::Malformed("lists required".to_owned()));
    };
    let cand_champ = content
        .get("champion")
        .ok_or_else(|| Stop::Malformed("champion required".to_owned()))?;
    let cand_root = content
        .get("root")
        .ok_or_else(|| Stop::Malformed("root required".to_owned()))?;

    let edges_d = run
        .task
        .get("edges")
        .ok_or_else(|| Stop::Malformed("edges required".to_owned()))?;
    let labels_d = run
        .task
        .get("labels")
        .ok_or_else(|| Stop::Malformed("labels required".to_owned()))?;
    let g = Graph::read(edges_d)
        .ok_or_else(|| Stop::Malformed("edges must be integer pairs".to_owned()))?;
    let m = g.edges().len();
    let labels = ints(Some(labels_d), "labels").map_err(Stop::Malformed)?;
    require(labels.len() == m, "one label per edge")?;

    let spec_datum = Datum::map([("edges", edges_d.clone()), ("labels", labels_d.clone())]);
    let full_root = sha256_bytes(spec_datum.canonical().as_bytes());

    let hist = run
        .task
        .get("history")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("history required".to_owned()))?;
    let mut best_idx = 0usize;
    let mut best_score = usize::MAX;
    let mut full_evidence: Vec<Datum> = Vec::with_capacity(hist.len());
    for (i, h) in hist.iter().enumerate() {
        let h_map = as_map(h)
            .ok_or_else(|| Stop::Malformed("history entry must be an object".to_owned()))?;
        let hf = flips(h_map.get("flip"), m).map_err(Stop::Malformed)?;
        let score = odd_cycle_count(&g, &labels, &hf);
        if score < best_score {
            best_score = score;
            best_idx = i;
        }
        let r = h_map
            .get("ref")
            .cloned()
            .ok_or_else(|| Stop::Malformed("history ref required".to_owned()))?;
        full_evidence.push(r);
    }
    let full_champ = hist[best_idx]
        .get("flip")
        .ok_or_else(|| Stop::Malformed("flip required".to_owned()))?;
    let full_recent: Vec<Datum> = hist[hist.len().saturating_sub(2)..]
        .iter()
        .map(|h| h.get("flip").cloned().unwrap_or(Datum::Null))
        .collect();

    checks.record(
        "root_bound_to_spec",
        cand_root.as_text() == Some(full_root.as_str()),
        cand_root,
    );
    checks.record(
        "bounded_context",
        cand_recent.len() <= 2,
        &Datum::from(cand_recent.len()),
    );
    let refs_subset = cand_evidence.iter().all(|ev| full_evidence.contains(ev));
    checks.record(
        "references_retained_not_invented",
        refs_subset,
        &Datum::List(cand_evidence.to_vec()),
    );

    let full_view = StateView {
        champion: full_champ,
        recent: &full_recent,
        evidence: &full_evidence,
    };
    let cand_view = StateView {
        champion: cand_champ,
        recent: cand_recent,
        evidence: cand_evidence,
    };
    let conts = run
        .task
        .get("continuations")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("continuations required".to_owned()))?;

    let mut verdicts: Vec<Datum> = Vec::with_capacity(conts.len());
    let mut diverged: Vec<Datum> = Vec::new();
    let mut rows_datum_vec: Vec<Datum> = Vec::with_capacity(conts.len());
    for (i, k) in conts.iter().enumerate() {
        let va = cont_verdict(&g, &labels, m, &full_view, k).map_err(Stop::Malformed)?;
        let vb = cont_verdict(&g, &labels, m, &cand_view, k).map_err(Stop::Malformed)?;
        verdicts.push(Datum::text(va));
        if va != vb {
            diverged.push(Datum::from(i));
        }
        rows_datum_vec.push(Datum::List(vec![Datum::text(va), Datum::text(vb)]));
    }
    checks.record(
        "identical_verdicts_on_every_continuation",
        diverged.is_empty(),
        &Datum::List(rows_datum_vec),
    );
    Ok(checks.judge(
        "COMPRESSION_FAITHFUL",
        Datum::map([
            ("verdicts", Datum::List(verdicts)),
            ("diverged", Datum::List(diverged)),
        ]),
    ))
}
