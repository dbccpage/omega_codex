//! Host solves on an extracted carrier: two independent F2 code paths.
//!
//! AuthorityEffect: None. `host_solve` uses `omega_homology::GraphCohomologyF2`
//! (over `omega_number_theory::gf2`); `host_solve_independent` uses
//! `omega_symbol_game_runtime::f2::GaugeBoard` (its own F2 matrices). Neither
//! computes a functional.
use crate::answer::{AnswerCarrier, BenchAnswer, Verdict};
use crate::instance::{BenchRefusal, SignGraph};
use crate::BenchError;
use omega_homology::graph_f2::GraphCohomologyF2;
use omega_number_theory::gf2::F2Vector;
use omega_symbol_game_runtime::f2::{F2Matrix, GaugeBoard, GaugeVerdict};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum HostOutcome {
    Gauge { gauge: BTreeMap<String, bool> },
    Obstructed { cycle: Vec<(String, String)> },
    Refused { code: BenchRefusal },
}

impl HostOutcome {
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Gauge { .. } => Verdict::Gauge,
            Self::Obstructed { .. } => Verdict::Obstructed,
            Self::Refused { .. } => Verdict::Refused,
        }
    }

    /// The host's final answer, carrying the model's carrier.
    pub fn to_answer(&self, carrier: Option<&SignGraph>) -> BenchAnswer {
        let mut answer = BenchAnswer::verdict_only(self.verdict());
        answer.carrier = carrier.map(AnswerCarrier::from_sign_graph);
        match self {
            Self::Gauge { gauge } => {
                answer.gauge = Some(gauge.iter().map(|(k, v)| (k.clone(), u8::from(*v))).collect())
            }
            Self::Obstructed { cycle } => {
                answer.cycle = Some(cycle.iter().map(|(a, b)| [a.clone(), b.clone()]).collect())
            }
            Self::Refused { code } => {
                answer.reason = Some(*code);
                answer.detail = Some("host refusal on the extracted carrier".into());
            }
        }
        answer
    }
}

/// A carrier reduced to index form, or the refusal its shape forces.
struct Indexed {
    names: Vec<String>,
    edges: Vec<(usize, usize)>,
    signs: Vec<bool>,
}

fn index(carrier: &SignGraph) -> Result<Result<Indexed, BenchRefusal>, BenchError> {
    let mut position = BTreeMap::new();
    for (i, name) in carrier.vertices.iter().enumerate() {
        if position.insert(name.clone(), i).is_some() {
            return Err(BenchError::new("CARRIER_INVALID", format!("vertex {name} listed twice")));
        }
    }
    let mut seen: BTreeMap<(usize, usize), bool> = BTreeMap::new();
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    for edge in &carrier.edges {
        let (Some(&u), Some(&v)) = (position.get(&edge.a), position.get(&edge.b)) else {
            return Ok(Err(BenchRefusal::DanglingReference));
        };
        if u == v {
            return Err(BenchError::new("CARRIER_INVALID", format!("self-loop at {}", edge.a)));
        }
        let key = (u.min(v), u.max(v));
        match seen.get(&key) {
            Some(&sign) if sign != edge.flipped => return Ok(Err(BenchRefusal::ContradictorySign)),
            Some(_) => continue,
            None => {
                seen.insert(key, edge.flipped);
                edges.push(key);
                signs.push(edge.flipped);
            }
        }
    }
    Ok(Ok(Indexed {
        names: carrier.vertices.clone(),
        edges,
        signs,
    }))
}

fn host_error(error: impl std::fmt::Display) -> BenchError {
    BenchError::new("HOST_SOLVE_FAILED", error.to_string())
}

fn outcome_from(indexed: &Indexed, lambda: Option<Vec<bool>>, separator: Option<Vec<bool>>) -> Result<HostOutcome, BenchError> {
    if let Some(lambda) = lambda {
        return Ok(HostOutcome::Gauge {
            gauge: indexed.names.iter().cloned().zip(lambda).collect(),
        });
    }
    let z = separator.ok_or_else(|| host_error("no gauge and no separator"))?;
    let cycle = indexed
        .edges
        .iter()
        .zip(z)
        .filter(|(_, on)| *on)
        .map(|(&(u, v), _)| (indexed.names[u].clone(), indexed.names[v].clone()))
        .collect();
    Ok(HostOutcome::Obstructed { cycle })
}

/// Solve on `omega_homology`: gauge from `solve_coboundary`, else the even
/// subgraph from `parity_certificate`.
pub fn host_solve(carrier: &SignGraph) -> Result<HostOutcome, BenchError> {
    let indexed = match index(carrier)? {
        Ok(indexed) => indexed,
        Err(code) => return Ok(HostOutcome::Refused { code }),
    };
    let h = GraphCohomologyF2::new(indexed.names.len(), indexed.edges.clone())
        .map_err(host_error)?;
    let bits: Vec<u8> = indexed.signs.iter().map(|s| u8::from(*s)).collect();
    let sigma = F2Vector::from_bits(&bits).map_err(host_error)?;
    let to_bools = |v: &F2Vector| v.to_bits().iter().map(|b| *b == 1).collect::<Vec<bool>>();
    if let Some(lambda) = h.solve_coboundary(&sigma).map_err(host_error)? {
        return outcome_from(&indexed, Some(to_bools(&lambda)), None);
    }
    let z = h.parity_certificate(&sigma).map_err(host_error)?;
    outcome_from(&indexed, None, z.as_ref().map(to_bools))
}

/// Solve on `GaugeBoard` with `D1` the 0×E zero map, so only the global
/// trichotomy branch can fire.
pub fn host_solve_independent(carrier: &SignGraph) -> Result<HostOutcome, BenchError> {
    let indexed = match index(carrier)? {
        Ok(indexed) => indexed,
        Err(code) => return Ok(HostOutcome::Refused { code }),
    };
    let mut d0 = F2Matrix::zeros(indexed.edges.len(), indexed.names.len());
    for (row, &(u, v)) in indexed.edges.iter().enumerate() {
        d0.set(row, u, true);
        d0.set(row, v, true);
    }
    let board = GaugeBoard::new(d0, F2Matrix::zeros(0, indexed.edges.len()));
    match board.classify(&indexed.signs).map_err(host_error)? {
        GaugeVerdict::GaugeExact { lambda } => outcome_from(&indexed, Some(lambda), None),
        GaugeVerdict::GlobalH1Obstruction { separator } => {
            outcome_from(&indexed, None, Some(separator))
        }
        other => Err(host_error(format!("unexpected board verdict {}", other.token()))),
    }
}
