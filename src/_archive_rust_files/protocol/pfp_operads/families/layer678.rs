//! Shared exact primitives for Layers 6–8 workflow families (`WF15`, `WF18`, `WF22`, `WF28`,
//! `WF34`, `WF35`, `WF37`, `WF49`).
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-layer678:v1

use std::collections::{BTreeMap, BTreeSet};

use crate::datum::Datum;
use crate::exact::{rational, rationals, Rational};

/// SHA-256 over LF-normalized source of `duality.rs` (delegates to [`super::duality::pin`]).
pub fn grade_cycle_duality_pin() -> String {
    super::duality::pin()
}

pub fn as_map(d: &Datum) -> Option<&BTreeMap<String, Datum>> {
    match d {
        Datum::Map(m) => Some(m),
        _ => None,
    }
}

pub fn datum_as_rational(v: &Datum, name: &str) -> Result<Rational, String> {
    rational(v).ok_or_else(|| format!("{name} must be an exact rational"))
}

/// Weighted-digraph Farkas duality grader (`WF18` and `WF35`), delegating to `super::duality`.
pub fn grade_cycle_duality(item: &Datum, raw: &str) -> Result<&'static str, String> {
    let parsed = super::duality::Item::read(item)?;
    Ok(super::duality::grade(&parsed, raw).name())
}

/// Finite Kripke modal satisfaction `M, world |= formula` (`WF15`).
pub fn kripke_sat(model: &Datum, formula: &Datum, world: &str) -> Result<bool, String> {
    let rel = model
        .get("relation")
        .and_then(Datum::as_list)
        .ok_or_else(|| "model relation required".to_owned())?;
    let mut succ: Vec<String> = Vec::new();
    for pair in rel {
        let [u, v] = pair
            .as_list()
            .ok_or_else(|| "relation entries must be [u, v]".to_owned())?
        else {
            return Err("relation entries must be [u, v]".to_owned());
        };
        let u_s = u
            .as_text()
            .ok_or_else(|| "world names must be strings".to_owned())?;
        let v_s = v
            .as_text()
            .ok_or_else(|| "world names must be strings".to_owned())?;
        if u_s == world {
            succ.push(v_s.to_owned());
        }
    }
    if let Some(atom) = formula.as_text() {
        let val_map = model
            .get("valuation")
            .and_then(as_map)
            .ok_or_else(|| "valuation required".to_owned())?;
        let held = val_map
            .get(world)
            .and_then(Datum::as_list)
            .is_some_and(|atoms| atoms.iter().any(|a| a.as_text() == Some(atom)));
        return Ok(held);
    }
    let items = formula
        .as_list()
        .filter(|xs| !xs.is_empty())
        .ok_or_else(|| "formula must be an atom or [op, ...]".to_owned())?;
    let op = items[0]
        .as_text()
        .filter(|s| matches!(*s, "not" | "and" | "or" | "box" | "dia"))
        .ok_or_else(|| "formula must be an atom or [op, ...]".to_owned())?;
    let args = &items[1..];
    let expected_arity = if matches!(op, "and" | "or") { 2 } else { 1 };
    if args.len() != expected_arity {
        return Err(format!("{op} has the wrong arity"));
    }
    match op {
        "not" => Ok(!kripke_sat(model, &args[0], world)?),
        "and" | "or" => {
            let v0 = kripke_sat(model, &args[0], world)?;
            let v1 = kripke_sat(model, &args[1], world)?;
            Ok(if op == "and" { v0 && v1 } else { v0 || v1 })
        }
        "box" | "dia" => {
            let mut vals = Vec::with_capacity(succ.len());
            for v in &succ {
                vals.push(kripke_sat(model, &args[0], v)?);
            }
            Ok(if op == "box" {
                vals.into_iter().all(|b| b)
            } else {
                vals.into_iter().any(|b| b)
            })
        }
        _ => unreachable!(),
    }
}

fn py_isupper(code: &str) -> bool {
    let mut has_upper = false;
    for ch in code.chars() {
        if ch.is_lowercase() {
            return false;
        }
        if ch.is_uppercase() {
            has_upper = true;
        }
    }
    has_upper
}

/// Parse canonical `ANSWER: ...` line for `WF22`.
pub fn parse_answer_line(reply: &Datum) -> Result<Datum, String> {
    let text = reply
        .as_text()
        .ok_or_else(|| "arm reply must be text".to_owned())?;
    let lines: Vec<&str> = text
        .trim()
        .lines()
        .filter(|line| !line.trim().is_empty())
        .collect();
    let answers: Vec<&str> = lines
        .iter()
        .copied()
        .filter(|line| line.starts_with("ANSWER:"))
        .collect();
    if answers.len() != 1
        || lines.last().copied() != Some(answers[0])
        || !answers[0].starts_with("ANSWER: ")
    {
        return Err("exactly one final canonical ANSWER line required".to_owned());
    }
    let payload = &answers[0]["ANSWER: ".len()..];
    if let Some(code) = payload.strip_prefix("UNRESOLVED ") {
        if !py_isupper(code) || code.contains(' ') {
            return Err("UNRESOLVED needs one upper-case code".to_owned());
        }
        return Ok(Datum::map([(
            "refusal",
            Datum::text(format!("UNRESOLVED_{code}")),
        )]));
    }
    let parts: Vec<Datum> = payload
        .split(',')
        .map(|piece| Datum::text(piece.trim()))
        .collect();
    Ok(Datum::map([("answer", Datum::List(parts))]))
}

pub type LinearQuery = (Vec<Vec<Rational>>, Vec<Rational>);

/// Independent per-dialect linear query decoder for `WF49`.
pub fn decode_query(mode: &str, packet: &Datum) -> Result<LinearQuery, String> {
    let map = as_map(packet).ok_or_else(|| "packet must be an object".to_owned())?;
    match mode {
        "json" => {
            let rows_d = map
                .get("A")
                .and_then(Datum::as_list)
                .ok_or_else(|| "A required".to_owned())?;
            let a: Vec<Vec<Rational>> = rows_d
                .iter()
                .map(|r| rationals(r).ok_or_else(|| "entry must be rational".to_owned()))
                .collect::<Result<_, _>>()?;
            let b = map
                .get("b")
                .and_then(rationals)
                .ok_or_else(|| "b must be rational list".to_owned())?;
            Ok((a, b))
        }
        "augmented" => {
            let lines = map
                .get("rows")
                .and_then(Datum::as_list)
                .ok_or_else(|| "rows required".to_owned())?;
            let mut a = Vec::with_capacity(lines.len());
            let mut b = Vec::with_capacity(lines.len());
            for line_d in lines {
                let line = line_d
                    .as_text()
                    .ok_or_else(|| "rows are \"a b | c\" strings".to_owned())?;
                if line.matches('|').count() != 1 {
                    return Err("rows are \"a b | c\" strings".to_owned());
                }
                let (lhs, rhs) = line.split_once('|').unwrap();
                let row: Vec<Rational> = lhs
                    .split_whitespace()
                    .map(|tok| {
                        rational(&Datum::text(tok))
                            .ok_or_else(|| "entry must be rational".to_owned())
                    })
                    .collect::<Result<_, _>>()?;
                let bi = rational(&Datum::text(rhs.trim()))
                    .ok_or_else(|| "rhs must be rational".to_owned())?;
                a.push(row);
                b.push(bi);
            }
            Ok((a, b))
        }
        "columns" => {
            let cols_d = map
                .get("cols")
                .and_then(Datum::as_list)
                .filter(|c| !c.is_empty())
                .ok_or_else(|| "cols required".to_owned())?;
            let cols: Vec<Vec<Rational>> = cols_d
                .iter()
                .map(|c| rationals(c).ok_or_else(|| "entry must be rational".to_owned()))
                .collect::<Result<_, _>>()?;
            let m = cols[0].len();
            if cols.iter().any(|c| c.len() != m) {
                return Err("columns must have equal length".to_owned());
            }
            let a: Vec<Vec<Rational>> = (0..m)
                .map(|r| cols.iter().map(|col| col[r].clone()).collect())
                .collect();
            let b = map
                .get("rhs")
                .and_then(rationals)
                .ok_or_else(|| "rhs must be rational list".to_owned())?;
            Ok((a, b))
        }
        _ => Err("unknown lane dialect".to_owned()),
    }
}

/// Transitive lineage taint propagation with cycle refusal (`WF37`).
pub fn propagate_lineage_taint(
    genomes: &BTreeSet<String>,
    edges: &[(String, String)],
    seeds: &BTreeSet<String>,
) -> Result<BTreeSet<String>, String> {
    let mut children: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for g in genomes {
        children.entry(g.clone()).or_default();
    }
    for (p, c) in edges {
        if !genomes.contains(p) || !genomes.contains(c) {
            return Err("lineage edge references unknown genome".to_owned());
        }
        if p == c {
            return Err("lineage self-loop refused".to_owned());
        }
        children.entry(p.clone()).or_default().insert(c.clone());
    }
    let mut color: BTreeMap<&str, u8> = BTreeMap::new();
    fn dfs<'a>(
        u: &'a str,
        adj: &'a BTreeMap<String, BTreeSet<String>>,
        color: &mut BTreeMap<&'a str, u8>,
    ) -> bool {
        color.insert(u, 1);
        if let Some(nexts) = adj.get(u) {
            for v in nexts {
                match color.get(v.as_str()).copied().unwrap_or(0) {
                    1 => return true,
                    0 if dfs(v.as_str(), adj, color) => return true,
                    _ => {}
                }
            }
        }
        color.insert(u, 2);
        false
    }
    for g in genomes {
        if color.get(g.as_str()).copied().unwrap_or(0) == 0
            && dfs(g.as_str(), &children, &mut color)
        {
            return Err("LINEAGE_CYCLE_REFUSED".to_owned());
        }
    }

    let mut tainted = seeds.clone();
    loop {
        let mut grown = tainted.clone();
        for t in &tainted {
            if let Some(cs) = children.get(t) {
                for c in cs {
                    grown.insert(c.clone());
                }
            }
        }
        if grown.len() == tainted.len() {
            return Ok(tainted);
        }
        tainted = grown;
    }
}
