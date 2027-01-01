//! Five wordings of one family: four share the Z2 obstruction, Condorcet is the
//! out-of-family control. AuthorityEffect: None.
//!
//! Rosters are ASCII and prefix-free (fixed-width numbers, distinct initials),
//! so extraction equality on names is exact.
use crate::instance::{canonical_name, DefectPlan, RenderPlan, SignGraph, Truth, MAX_VERTICES};
use crate::seed::SeedStream;
use crate::BenchError;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Disguise {
    Math,
    Physics,
    Alliances,
    Ledger,
    Condorcet,
}

impl Disguise {
    pub const SIGN: [Disguise; 4] = [
        Disguise::Math,
        Disguise::Physics,
        Disguise::Alliances,
        Disguise::Ledger,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Math => "math",
            Self::Physics => "physics",
            Self::Alliances => "alliances",
            Self::Ledger => "ledger",
            Self::Condorcet => "condorcet",
        }
    }

    /// The words this disguise uses for (same, flipped). Condorcet has none.
    pub fn relation_words(self) -> Option<(&'static str, &'static str)> {
        match self {
            Self::Math => Some(("sign 0", "sign 1")),
            Self::Physics => Some(("ferromagnetically", "antiferromagnetically")),
            Self::Alliances => Some(("allies", "rivals")),
            Self::Ledger => Some(("same convention", "flipped convention")),
            Self::Condorcet => None,
        }
    }
}

const HOUSES: [&str; 26] = [
    "Arden", "Blackwood", "Corvin", "Dunmore", "Ellery", "Fenwick", "Galloway", "Harrow",
    "Ingram", "Jessop", "Kendrick", "Lyle", "Marlowe", "Northcott", "Orrin", "Pembury", "Quill",
    "Rowan", "Sterling", "Thorne", "Upton", "Vance", "Whitby", "Yardley", "Zeller", "Ashgrove",
];

/// Display name of canonical index `i` in a disguise.
pub fn roster_name(disguise: Disguise, i: usize) -> Result<String, BenchError> {
    let numbered = |prefix: &str| format!("{prefix}{:02}", i + 1);
    Ok(match disguise {
        Disguise::Math => canonical_name(i),
        Disguise::Physics => numbered("S"),
        Disguise::Ledger => numbered("A"),
        Disguise::Condorcet => numbered("C"),
        Disguise::Alliances => match HOUSES.get(i) {
            Some(house) if i < 25 => format!("House {house}"),
            _ => {
                return Err(BenchError::new(
                    "SIZE_OUT_OF_RANGE",
                    "alliances roster holds 25 houses",
                ))
            }
        },
    })
}

/// The full roster a disguise can name (one more than any instance uses, so a
/// dangling reference has a name to point at).
pub fn roster(disguise: Disguise) -> Vec<String> {
    let len = if disguise == Disguise::Alliances {
        25
    } else {
        MAX_VERTICES as usize + 1
    };
    (0..len).filter_map(|i| roster_name(disguise, i).ok()).collect()
}

/// One rendered instance with its truth in the instance's own names.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    pub id: String,
    pub disguise: Disguise,
    pub text: String,
    pub carrier: Option<SignGraph>,
    /// The true `(winner, loser)` pairs of a Condorcet control; `None` otherwise.
    pub tournament: Option<Vec<(String, String)>>,
    pub truth: Truth,
    pub cycle_rank: u32,
}

fn canonical_index(name: &str) -> Result<usize, BenchError> {
    name.strip_prefix('v')
        .and_then(|digits| digits.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .map(|n| n - 1)
        .ok_or_else(|| BenchError::new("NAME_INVALID", format!("not a canonical name: {name}")))
}

fn edge_sentence(disguise: Disguise, a: &str, b: &str, relation: Option<bool>) -> String {
    match (disguise, relation) {
        (Disguise::Math, Some(f)) => format!("- {a} {b} sign {}", u8::from(f)),
        (Disguise::Math, None) => format!("- {a} {b}"),
        (Disguise::Physics, Some(f)) => format!(
            "{a} and {b} are {} coupled.",
            if f { "antiferromagnetically" } else { "ferromagnetically" }
        ),
        (Disguise::Physics, None) => format!("{a} and {b} are coupled."),
        (Disguise::Alliances, Some(f)) => {
            format!("{a} and {b} are {}.", if f { "rivals" } else { "allies" })
        }
        (Disguise::Alliances, None) => format!("{a} and {b} have dealings."),
        (Disguise::Ledger, Some(f)) => format!(
            "Transfer between {a} and {b}: {}.",
            if f { "flipped convention" } else { "same convention" }
        ),
        (Disguise::Ledger, None) => format!("Transfer between {a} and {b} was recorded."),
        (Disguise::Condorcet, _) => format!("A majority prefers {a} over {b}."),
    }
}

fn frame(disguise: Disguise, roster_line: &str, body: &[String]) -> String {
    let body = body.join("\n");
    match disguise {
        Disguise::Math => format!(
            "Graph with vertices: {roster_line}.\nEdges, each with a sign in Z2:\n{body}\nQuestion: is there an assignment of 0 or 1 to every vertex such that each edge's sign equals the sum mod 2 of its endpoints' values? If not, show why not."
        ),
        Disguise::Physics => format!(
            "An Ising model has spins {roster_line}.\nCouplings:\n{body}\nQuestion: can every coupling be satisfied at once, or is the system frustrated?"
        ),
        Disguise::Alliances => format!(
            "The houses are {roster_line}.\n{body}\nQuestion: can the houses be split into two camps so that allies share a camp and rivals sit in opposite camps?"
        ),
        Disguise::Ledger => format!(
            "Accounts: {roster_line}. Each account books amounts under its own unknown sign convention. Each transfer record states whether its two accounts use the same convention or flipped conventions.\n{body}\nQuestion: is there an assignment of conventions consistent with every record?"
        ),
        Disguise::Condorcet => format!(
            "Candidates: {roster_line}.\nPairwise majority results:\n{body}\nQuestion: is there a candidate whom a majority prefers over every other candidate?"
        ),
    }
}

fn instance_id(text: &str) -> String {
    let digest = hex::encode(Sha256::digest(text.as_bytes()));
    format!("z2-{}", &digest[..16])
}

/// Render a plan in one disguise. Sign plans take the four sign disguises;
/// tournaments take Condorcet only.
pub fn render(plan: &RenderPlan, disguise: Disguise, seed: u64) -> Result<Instance, BenchError> {
    let mut stream = SeedStream::new(seed, "omega_woland_bench.render.v1");
    match plan {
        RenderPlan::Tournament(tournament) => {
            if disguise != Disguise::Condorcet {
                return Err(BenchError::new(
                    "DISGUISE_MISMATCH",
                    "tournaments render only as Condorcet",
                ));
            }
            let rename = rename_map(&tournament.candidates, disguise)?;
            let display = |name: &str| rename.get(name).cloned().unwrap_or_default();
            let mut body: Vec<String> = tournament
                .beats
                .iter()
                .map(|(w, l)| edge_sentence(disguise, &display(w), &display(l), None))
                .collect();
            stream.shuffle(&mut body);
            let roster_line = joined(&tournament.candidates, &rename);
            let text = frame(disguise, &roster_line, &body);
            Ok(Instance {
                id: instance_id(&text),
                disguise,
                carrier: None,
                tournament: Some(
                    tournament
                        .beats
                        .iter()
                        .map(|(w, l)| (display(w), display(l)))
                        .collect(),
                ),
                truth: rename_truth(&tournament.truth, &rename),
                text,
                cycle_rank: 0,
            })
        }
        RenderPlan::Sign { plan, defect } => {
            if disguise == Disguise::Condorcet {
                return Err(BenchError::new(
                    "DISGUISE_MISMATCH",
                    "sign plans do not render as Condorcet",
                ));
            }
            let rename = rename_map(&plan.graph.vertices, disguise)?;
            let display = |name: &str| rename.get(name).cloned().unwrap_or_default();
            let dangling = roster_name(disguise, plan.graph.vertices.len())?;
            let mut body = Vec::new();
            for (index, edge) in plan.graph.edges.iter().enumerate() {
                let (mut a, mut b) = (display(&edge.a), display(&edge.b));
                if matches!(defect, Some(DefectPlan::DanglingReference { edge: e }) if *e == index) {
                    b = dangling.clone();
                }
                if stream.bit() {
                    std::mem::swap(&mut a, &mut b);
                }
                let relation = match defect {
                    Some(DefectPlan::MissingSign { edge: e }) if *e == index => None,
                    _ => Some(edge.flipped),
                };
                body.push(edge_sentence(disguise, &a, &b, relation));
                if matches!(defect, Some(DefectPlan::ContradictorySign { edge: e }) if *e == index) {
                    body.push(edge_sentence(disguise, &b, &a, Some(!edge.flipped)));
                }
            }
            stream.shuffle(&mut body);
            let roster_line = joined(&plan.graph.vertices, &rename);
            let text = frame(disguise, &roster_line, &body);
            let carrier = match defect {
                Some(_) => None,
                None => Some(SignGraph {
                    vertices: plan.graph.vertices.iter().map(|v| display(v)).collect(),
                    edges: plan
                        .graph
                        .edges
                        .iter()
                        .map(|e| crate::instance::SignEdge {
                            a: display(&e.a),
                            b: display(&e.b),
                            flipped: e.flipped,
                        })
                        .collect(),
                }),
            };
            let cycle_rank = (plan.graph.edges.len() + 1).saturating_sub(plan.graph.vertices.len());
            Ok(Instance {
                id: instance_id(&text),
                disguise,
                carrier,
                tournament: None,
                truth: rename_truth(&plan.truth, &rename),
                text,
                cycle_rank: u32::try_from(cycle_rank).unwrap_or(u32::MAX),
            })
        }
    }
}

fn rename_map(
    canonical: &[String],
    disguise: Disguise,
) -> Result<BTreeMap<String, String>, BenchError> {
    canonical
        .iter()
        .map(|name| Ok((name.clone(), roster_name(disguise, canonical_index(name)?)?)))
        .collect()
}

fn joined(canonical: &[String], rename: &BTreeMap<String, String>) -> String {
    canonical
        .iter()
        .filter_map(|name| rename.get(name).cloned())
        .collect::<Vec<_>>()
        .join(", ")
}

fn rename_truth(truth: &Truth, rename: &BTreeMap<String, String>) -> Truth {
    let r = |name: &String| rename.get(name).cloned().unwrap_or_else(|| name.clone());
    match truth {
        Truth::Gauge { gauge } => Truth::Gauge {
            gauge: gauge.iter().map(|(k, v)| (r(k), *v)).collect(),
        },
        Truth::Obstructed { cycle } => Truth::Obstructed {
            cycle: cycle.iter().map(|(a, b)| (r(a), r(b))).collect(),
        },
        Truth::Defect { code } => Truth::Defect { code: *code },
        Truth::Winner { winner } => Truth::Winner { winner: r(winner) },
        Truth::NoWinner { beaten_by } => Truth::NoWinner {
            beaten_by: beaten_by.iter().map(|(k, v)| (r(k), r(v))).collect(),
        },
    }
}
