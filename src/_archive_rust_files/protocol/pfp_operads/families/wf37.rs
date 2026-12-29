//! WF37, evidence-bound harness evolution: taint, 4-axis Pareto front, and paired sign tests.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf37:v1

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::datum::Datum;
use crate::exact::Rational;

use super::layer678::{as_map, datum_as_rational, propagate_lineage_taint};
use super::{no_reply, require, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF37",
    name: "Evidence-bound harness evolution",
    host_check: "taint_pareto_sign_test_confirmation",
    validate,
    walk,
};

#[derive(Debug, Clone)]
struct Candidate {
    genome_id: String,
    passed: BigInt,
    attempted: BigInt,
    spent_microusd: BigInt,
    total_tokens: BigInt,
    wall_ms: BigInt,
    measured: bool,
    is_baseline: bool,
}

impl Candidate {
    fn pass_rate(&self) -> Rational {
        if self.attempted.is_zero() {
            Rational::zero()
        } else {
            Rational::new(self.passed.clone(), self.attempted.clone())
        }
    }
}

fn nonneg_int(map: &BTreeMap<String, Datum>, key: &str) -> Result<BigInt, String> {
    let v = map
        .get(key)
        .and_then(Datum::as_int)
        .filter(|x| !x.is_negative())
        .cloned()
        .ok_or_else(|| format!("{key} must be a nonnegative int"))?;
    Ok(v)
}

fn parse_candidate(d: &Datum) -> Result<Candidate, String> {
    let m = as_map(d).ok_or_else(|| "candidate must be an object".to_owned())?;
    let genome_id = m
        .get("genome_id")
        .and_then(Datum::as_text)
        .ok_or_else(|| "genome_id required".to_owned())?
        .to_owned();
    let passed = nonneg_int(m, "passed")?;
    let attempted = nonneg_int(m, "attempted")?;
    if passed > attempted {
        return Err("passed cannot exceed attempted".to_owned());
    }
    let spent_microusd = nonneg_int(m, "spent_microusd")?;
    let total_tokens = nonneg_int(m, "total_tokens")?;
    let wall_ms = nonneg_int(m, "wall_ms")?;
    let measured = match m.get("measured") {
        None => true,
        Some(Datum::Bool(b)) => *b,
        _ => return Err("measured must be bool".to_owned()),
    };
    let is_baseline = match m.get("is_baseline") {
        None => false,
        Some(Datum::Bool(b)) => *b,
        _ => return Err("is_baseline must be bool".to_owned()),
    };
    for k in m.keys() {
        if !matches!(
            k.as_str(),
            "genome_id"
                | "passed"
                | "attempted"
                | "spent_microusd"
                | "total_tokens"
                | "wall_ms"
                | "measured"
                | "is_baseline"
        ) {
            return Err(format!("unexpected candidate field {k}"));
        }
    }
    Ok(Candidate {
        genome_id,
        passed,
        attempted,
        spent_microusd,
        total_tokens,
        wall_ms,
        measured,
        is_baseline,
    })
}

fn dominates(a: &Candidate, b: &Candidate) -> bool {
    let pa = a.pass_rate();
    let pb = b.pass_rate();
    let no_worse = pa >= pb
        && a.spent_microusd <= b.spent_microusd
        && a.total_tokens <= b.total_tokens
        && a.wall_ms <= b.wall_ms;
    let better = pa > pb
        || a.spent_microusd < b.spent_microusd
        || a.total_tokens < b.total_tokens
        || a.wall_ms < b.wall_ms;
    no_worse && better
}

fn select_front(
    candidates: &[Candidate],
    front_cap: usize,
    tainted: &BTreeSet<String>,
) -> Vec<String> {
    let baseline: Vec<&Candidate> = candidates.iter().filter(|c| c.is_baseline).collect();
    let measured: Vec<&Candidate> = candidates
        .iter()
        .filter(|c| c.measured && !c.is_baseline && !tainted.contains(&c.genome_id))
        .collect();
    let mut all_pool: Vec<&Candidate> = measured.clone();
    all_pool.extend(baseline.iter().copied());

    let mut front: Vec<&Candidate> = measured
        .into_iter()
        .filter(|c| {
            if c.pass_rate().is_zero() {
                return false;
            }
            if baseline.iter().any(|b| dominates(b, c)) {
                return false;
            }
            if all_pool
                .iter()
                .any(|o| !std::ptr::eq(*o, *c) && dominates(o, c))
            {
                return false;
            }
            true
        })
        .collect();

    front.sort_by(|a, b| {
        b.pass_rate()
            .cmp(&a.pass_rate())
            .then_with(|| a.spent_microusd.cmp(&b.spent_microusd))
            .then_with(|| a.total_tokens.cmp(&b.total_tokens))
            .then_with(|| a.wall_ms.cmp(&b.wall_ms))
            .then_with(|| a.genome_id.cmp(&b.genome_id))
    });
    front
        .into_iter()
        .take(front_cap)
        .map(|c| c.genome_id.clone())
        .collect()
}

fn binom(n: usize, k: usize) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut acc = BigInt::from(1);
    for i in 0..k {
        acc = (acc * BigInt::from(n - i)) / BigInt::from(i + 1);
    }
    acc
}

fn sign_test_p(wins: usize, losses: usize) -> Rational {
    let n = wins + losses;
    let mut numer = BigInt::zero();
    for k in wins..=n {
        numer += binom(n, k);
    }
    let denom = BigInt::from(1u32) << n;
    Rational::new(numer, denom)
}

fn is_truthy(d: &Datum) -> bool {
    match d {
        Datum::Null => false,
        Datum::Bool(b) => *b,
        Datum::Int(i) => !i.is_zero(),
        Datum::Decimal(s) => s != "0" && s != "-0" && s != "0.0" && s != "-0.0",
        Datum::Text(s) => !s.is_empty(),
        Datum::List(xs) => !xs.is_empty(),
        Datum::Map(m) => !m.is_empty(),
    }
}

fn paired(challenger: &[Datum], incumbent: &[Datum]) -> Result<(usize, usize), Stop> {
    require(
        challenger.len() == incumbent.len(),
        "paired panels must align",
    )?;
    let mut wins = 0usize;
    let mut losses = 0usize;
    for (a, b) in challenger.iter().zip(incumbent) {
        let ta = is_truthy(a);
        let tb = is_truthy(b);
        if ta && !tb {
            wins += 1;
        } else if tb && !ta {
            losses += 1;
        }
    }
    Ok((wins, losses))
}

fn id_set(list_d: Option<&Datum>, name: &str) -> Result<BTreeSet<String>, Stop> {
    let xs = list_d
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed(format!("{name} ids required")))?;
    xs.iter()
        .map(|x| {
            x.as_text()
                .map(ToOwned::to_owned)
                .ok_or_else(|| Stop::Malformed(format!("{name} id must be text")))
        })
        .collect()
}

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    if task.get("candidates").and_then(Datum::as_list).is_none()
        || task.get("lineage").and_then(Datum::as_list).is_none()
    {
        return Err("population".to_owned());
    }
    let alpha_d = task
        .get("alpha")
        .ok_or_else(|| "alpha required".to_owned())?;
    datum_as_rational(alpha_d, "alpha")?;
    Ok(())
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let Some(reply) = run.ask("solve", run.prompt())? else {
        return Ok(no_reply());
    };
    let Some(gid) = reply.get("replace_with").and_then(Datum::as_text) else {
        return Err(Stop::Malformed("replace_with".to_owned()));
    };
    let inc = run
        .task
        .get("incumbent")
        .and_then(Datum::as_text)
        .ok_or_else(|| Stop::Malformed("incumbent required".to_owned()))?;

    let cand_list = run
        .task
        .get("candidates")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("candidates required".to_owned()))?;
    let pop_vec: Vec<Candidate> = cand_list
        .iter()
        .map(parse_candidate)
        .collect::<Result<_, _>>()
        .map_err(Stop::Malformed)?;
    let genomes: BTreeSet<String> = pop_vec.iter().map(|c| c.genome_id.clone()).collect();
    require(
        genomes.contains(gid) && gid != inc,
        "challenger must be a listed non-incumbent genome",
    )?;

    let raw_edges = run
        .task
        .get("lineage")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("lineage required".to_owned()))?;
    let mut edges: Vec<(String, String)> = Vec::with_capacity(raw_edges.len());
    for pair in raw_edges {
        let Some([p, c]) = pair.as_list() else {
            return Err(Stop::Malformed(
                "lineage edge must be [parent, child]".to_owned(),
            ));
        };
        let ps = p
            .as_text()
            .ok_or_else(|| Stop::Malformed("parent must be text".to_owned()))?;
        let cs = c
            .as_text()
            .ok_or_else(|| Stop::Malformed("child must be text".to_owned()))?;
        edges.push((ps.to_owned(), cs.to_owned()));
    }
    let seeds: BTreeSet<String> = match run.task.get("contaminated") {
        None => BTreeSet::new(),
        Some(d) => id_set(Some(d), "contaminated")?,
    };
    let tainted = propagate_lineage_taint(&genomes, &edges, &seeds).map_err(Stop::Malformed)?;
    let front = select_front(&pop_vec, 6, &tainted);
    let alpha = datum_as_rational(run.task.get("alpha").unwrap_or(&Datum::Null), "alpha")
        .map_err(Stop::Malformed)?;

    let tainted_datum = Datum::List(tainted.iter().cloned().map(Datum::text).collect());
    let front_datum = Datum::List(front.iter().cloned().map(Datum::text).collect());
    checks.record(
        "challenger_untainted",
        !tainted.contains(gid),
        &tainted_datum,
    );
    checks.record(
        "challenger_on_front",
        front.iter().any(|x| x == gid),
        &front_datum,
    );

    let pub_ids = id_set(run.task.get("public_ids"), "public")?;
    let priv_panel = run
        .sealed
        .get("private")
        .ok_or_else(|| Stop::Malformed("private panel required".to_owned()))?;
    let fresh_panel = run
        .sealed
        .get("fresh")
        .ok_or_else(|| Stop::Malformed("fresh panel required".to_owned()))?;
    let priv_ids = id_set(priv_panel.get("ids"), "private")?;
    let fresh_ids = id_set(fresh_panel.get("ids"), "fresh")?;
    let disjoint = pub_ids.is_disjoint(&priv_ids)
        && pub_ids.is_disjoint(&fresh_ids)
        && priv_ids.is_disjoint(&fresh_ids);
    checks.record("grading_splits_disjoint", disjoint, &Datum::text(""));

    let mut p_values_map = BTreeMap::new();
    for (panel_name, panel_d) in [("private", priv_panel), ("fresh", fresh_panel)] {
        let results = panel_d
            .get("results")
            .and_then(as_map)
            .ok_or_else(|| Stop::Malformed("panel results required".to_owned()))?;
        let chal_res = results.get(gid).and_then(Datum::as_list).unwrap_or(&[]);
        let inc_res = results
            .get(inc)
            .and_then(Datum::as_list)
            .ok_or_else(|| Stop::Malformed("incumbent results required".to_owned()))?;
        let (w, lo) = paired(chal_res, inc_res)?;
        let pv = sign_test_p(w, lo);
        checks.record(
            &format!("{panel_name}_sign_test"),
            w > lo && pv <= alpha,
            &Datum::text(format!("{w}-{lo} p={pv}")),
        );
        p_values_map.insert(panel_name.to_owned(), Datum::text(pv.to_string()));
    }

    Ok(checks.judge(
        "INCUMBENT_REPLACED",
        Datum::map([
            ("challenger", Datum::text(gid)),
            ("front", front_datum),
            ("p_values", Datum::Map(p_values_map)),
            ("tainted", tainted_datum),
        ]),
    ))
}
