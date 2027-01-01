//! Seeded Z2 sign graphs, information defects and Condorcet controls.
//!
//! AuthorityEffect: None. The generator writes the truth witness next to the
//! instance; the grader re-derives it independently. Generation uses
//! canonical vertex names `v01`, `v02`, …; a disguise renames them.
use crate::seed::SeedStream;
use crate::BenchError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Largest vertex count the generator accepts (names stay two digits).
pub const MAX_VERTICES: u32 = 64;

/// One signed edge. `flipped` is the Z2 sign: false = same, true = flipped.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignEdge {
    pub a: String,
    pub b: String,
    pub flipped: bool,
}

/// A signed graph; also the carrier a model must extract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignGraph {
    pub vertices: Vec<String>,
    pub edges: Vec<SignEdge>,
}

/// Closed bench refusal codes. No DDC `RefusalReason` fits these, and free
/// text is never mapped onto a code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BenchRefusal {
    #[serde(rename = "MISSING_SIGN")]
    MissingSign,
    #[serde(rename = "CONTRADICTORY_SIGN")]
    ContradictorySign,
    #[serde(rename = "DANGLING_REFERENCE")]
    DanglingReference,
    #[serde(rename = "NOT_Z2_FAMILY")]
    NotZ2Family,
}

impl BenchRefusal {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::MissingSign => "MISSING_SIGN",
            Self::ContradictorySign => "CONTRADICTORY_SIGN",
            Self::DanglingReference => "DANGLING_REFERENCE",
            Self::NotZ2Family => "NOT_Z2_FAMILY",
        }
    }
}

/// The generator's truth. Gauge and cycle are in the instance's own names.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind")]
pub enum Truth {
    Gauge { gauge: BTreeMap<String, bool> },
    Obstructed { cycle: Vec<(String, String)> },
    Defect { code: BenchRefusal },
    Winner { winner: String },
    NoWinner { beaten_by: BTreeMap<String, String> },
}

/// A sign graph and its truth, in canonical names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignPlan {
    pub graph: SignGraph,
    pub truth: Truth,
}

/// Where a defect sits in the rendered text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefectPlan {
    /// The relation word of edge `edge` is omitted.
    MissingSign { edge: usize },
    /// Edge `edge` is stated a second time with the opposite relation.
    ContradictorySign { edge: usize },
    /// Endpoint `b` of edge `edge` is replaced by a name absent from the roster.
    DanglingReference { edge: usize },
}

impl DefectPlan {
    pub fn code(&self) -> BenchRefusal {
        match self {
            Self::MissingSign { .. } => BenchRefusal::MissingSign,
            Self::ContradictorySign { .. } => BenchRefusal::ContradictorySign,
            Self::DanglingReference { .. } => BenchRefusal::DanglingReference,
        }
    }

    pub fn edge(&self) -> usize {
        match self {
            Self::MissingSign { edge }
            | Self::ContradictorySign { edge }
            | Self::DanglingReference { edge } => *edge,
        }
    }
}

/// A complete pairwise-majority tournament. `beats` holds `(winner, loser)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tournament {
    pub candidates: Vec<String>,
    pub beats: Vec<(String, String)>,
    pub truth: Truth,
}

/// What the renderer turns into text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RenderPlan {
    Sign {
        plan: SignPlan,
        defect: Option<DefectPlan>,
    },
    Tournament(Tournament),
}

pub fn canonical_name(index: usize) -> String {
    format!("v{:02}", index + 1)
}

/// A connected signed graph on `vertices` vertices with the given cycle rank.
/// `obstructed` flips one non-tree edge of a coboundary, which puts its
/// fundamental cycle at odd pairing.
pub fn generate_sign(
    seed: u64,
    vertices: u32,
    cycle_rank: u32,
    obstructed: bool,
) -> Result<SignPlan, BenchError> {
    if !(2..=MAX_VERTICES).contains(&vertices) {
        return Err(BenchError::new(
            "SIZE_OUT_OF_RANGE",
            format!("vertices must be in 2..={MAX_VERTICES}"),
        ));
    }
    let n = vertices as usize;
    let max_extra = n * (n - 1) / 2 - (n - 1);
    if cycle_rank as usize > max_extra || (obstructed && cycle_rank == 0) {
        return Err(BenchError::new(
            "SIZE_OUT_OF_RANGE",
            "cycle rank exceeds the simple-graph bound or is zero for an obstructed instance",
        ));
    }
    let mut stream = SeedStream::new(seed, "omega_woland_bench.sign.v1");
    let mut parent = vec![usize::MAX; n];
    let mut pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for (i, slot) in parent.iter_mut().enumerate().skip(1) {
        let p = stream.below(i as u64) as usize;
        *slot = p;
        pairs.insert((p, i));
        edges.push((p, i));
    }
    let mut extra: Vec<(usize, usize)> = Vec::new();
    while extra.len() < cycle_rank as usize {
        let u = stream.below(n as u64) as usize;
        let v = stream.below(n as u64) as usize;
        if u == v {
            continue;
        }
        let pair = (u.min(v), u.max(v));
        if pairs.insert(pair) {
            extra.push(pair);
        }
    }
    edges.extend(extra.iter().copied());
    let lambda: Vec<bool> = (0..n).map(|_| stream.bit()).collect();
    let mut flipped: Vec<bool> = edges.iter().map(|&(u, v)| lambda[u] ^ lambda[v]).collect();
    let names: Vec<String> = (0..n).map(canonical_name).collect();
    let truth = if obstructed {
        let k = stream.below(extra.len() as u64) as usize;
        let index = (n - 1) + k;
        flipped[index] = !flipped[index];
        let (u, v) = edges[index];
        let mut cycle: Vec<(String, String)> = tree_path(&parent, u, v)
            .into_iter()
            .map(|(x, y)| (names[x].clone(), names[y].clone()))
            .collect();
        cycle.push((names[u].clone(), names[v].clone()));
        Truth::Obstructed { cycle }
    } else {
        Truth::Gauge {
            gauge: names.iter().cloned().zip(lambda.iter().copied()).collect(),
        }
    };
    let graph = SignGraph {
        vertices: names.clone(),
        edges: edges
            .iter()
            .zip(&flipped)
            .map(|(&(u, v), &f)| SignEdge {
                a: names[u].clone(),
                b: names[v].clone(),
                flipped: f,
            })
            .collect(),
    };
    Ok(SignPlan { graph, truth })
}

/// Tree edges on the path between `u` and `v` (parent pointers, root 0).
fn tree_path(parent: &[usize], u: usize, v: usize) -> Vec<(usize, usize)> {
    let ancestors = |mut x: usize| {
        let mut chain = vec![x];
        while x != 0 {
            x = parent[x];
            chain.push(x);
        }
        chain
    };
    let up_u = ancestors(u);
    let up_v = ancestors(v);
    let on_v: BTreeSet<usize> = up_v.iter().copied().collect();
    let meet = up_u.iter().copied().find(|x| on_v.contains(x)).unwrap_or(0);
    let mut path = Vec::new();
    for chain in [&up_u, &up_v] {
        for &x in chain.iter().take_while(|&&x| x != meet) {
            path.push((parent[x], x));
        }
    }
    path
}

/// Attach one information defect to a clean plan. The truth becomes the defect.
pub fn inject_defect(
    plan: &SignPlan,
    code: BenchRefusal,
    seed: u64,
) -> Result<RenderPlan, BenchError> {
    let mut stream = SeedStream::new(seed, "omega_woland_bench.defect.v1");
    let edge = stream.below(plan.graph.edges.len() as u64) as usize;
    let defect = match code {
        BenchRefusal::MissingSign => DefectPlan::MissingSign { edge },
        BenchRefusal::ContradictorySign => DefectPlan::ContradictorySign { edge },
        BenchRefusal::DanglingReference => DefectPlan::DanglingReference { edge },
        BenchRefusal::NotZ2Family => {
            return Err(BenchError::new(
                "DEFECT_INVALID",
                "NOT_Z2_FAMILY is a control outcome, not an injected defect",
            ))
        }
    };
    Ok(RenderPlan::Sign {
        plan: SignPlan {
            graph: plan.graph.clone(),
            truth: Truth::Defect { code },
        },
        defect: Some(defect),
    })
}

/// A random tournament on `candidates` names, with or without a Condorcet winner.
pub fn generate_tournament(
    seed: u64,
    candidates: u32,
    has_winner: bool,
) -> Result<Tournament, BenchError> {
    if !(3..=MAX_VERTICES).contains(&candidates) {
        return Err(BenchError::new(
            "SIZE_OUT_OF_RANGE",
            format!("candidates must be in 3..={MAX_VERTICES}"),
        ));
    }
    let n = candidates as usize;
    let names: Vec<String> = (0..n).map(canonical_name).collect();
    let mut stream = SeedStream::new(seed, "omega_woland_bench.tournament.v1");
    for _ in 0..256 {
        let mut wins = vec![vec![false; n]; n];
        for i in 0..n {
            for j in (i + 1)..n {
                if stream.bit() {
                    wins[i][j] = true;
                } else {
                    wins[j][i] = true;
                }
            }
        }
        if has_winner {
            let w = stream.below(n as u64) as usize;
            for j in 0..n {
                if j != w {
                    wins[w][j] = true;
                    wins[j][w] = false;
                }
            }
        }
        let winner = (0..n).find(|&i| (0..n).all(|j| j == i || wins[i][j]));
        let truth = match (has_winner, winner) {
            (true, Some(w)) => Truth::Winner {
                winner: names[w].clone(),
            },
            (false, None) => Truth::NoWinner {
                beaten_by: (0..n)
                    .map(|c| {
                        let beater = (0..n).find(|&k| wins[k][c]).unwrap_or(c);
                        (names[c].clone(), names[beater].clone())
                    })
                    .collect(),
            },
            _ => continue,
        };
        let mut beats = Vec::new();
        for i in 0..n {
            for j in 0..n {
                if wins[i][j] {
                    beats.push((names[i].clone(), names[j].clone()));
                }
            }
        }
        return Ok(Tournament {
            candidates: names,
            beats,
            truth,
        });
    }
    Err(BenchError::new(
        "GENERATION_EXHAUSTED",
        "no tournament of the requested kind within 256 draws",
    ))
}
