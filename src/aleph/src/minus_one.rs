//! Mirrors `Aleph.MinusOne` (`fm/lean/Aleph/0.0.0.0.0.MinusOne.lean`).

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Role {
    Adm,
    Dem,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Polarity {
    Hit,
    Miss,
}

impl Polarity {
    pub fn flip(self) -> Self {
        match self {
            Polarity::Hit => Polarity::Miss,
            Polarity::Miss => Polarity::Hit,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Port {
    pub tok: usize,
    pub role: Role,
}

impl Port {
    fn index(self) -> usize {
        match self.role {
            Role::Adm => 2 * self.tok,
            Role::Dem => 2 * self.tok + 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MinusOneVerdict {
    pub unlinked: bool,
    pub role_preserving: bool,
    pub irrefl_hit: bool,
    pub coherent: bool,
    pub num_loci: usize,
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            if ra < rb {
                self.parent[rb] = ra;
            } else {
                self.parent[ra] = rb;
            }
        }
    }
}

/// Evaluates the 4 gluing tiers (`Unlinked`, `RolePreserving`, `IrreflHit`, `Coherent`)
/// and locus count over `LocusEq`, the reflexive-symmetric-transitive closure of `glue`.
pub fn check_confrontation(
    verdicts: &[Polarity],
    glue: &[(Port, Port)],
) -> Result<MinusOneVerdict, AlephError> {
    let n = verdicts.len();
    for &(p, q) in glue {
        if p.tok >= n || q.tok >= n {
            return Err(AlephError::OutOfRange {
                field: "glue.tok".to_string(),
                detail: format!("port token out of bounds: ({}, {}) for num_toks={n}", p.tok, q.tok),
            });
        }
    }
    let total_ports = 2 * n;
    let mut uf = UnionFind::new(total_ports);
    for &(p, q) in glue {
        uf.union(p.index(), q.index());
    }
    let mut roots = Vec::with_capacity(total_ports);
    for i in 0..total_ports {
        roots.push(uf.find(i));
    }
    let mut unique = roots.clone();
    unique.sort_unstable();
    unique.dedup();

    let unlinked = glue.is_empty();
    let role_preserving = glue.iter().all(|(p, q)| p.role == q.role);

    let mut irrefl_hit = true;
    for (t, &v) in verdicts.iter().enumerate() {
        if v == Polarity::Hit && roots[2 * t] == roots[2 * t + 1] {
            irrefl_hit = false;
            break;
        }
    }

    let mut coherent = true;
    'outer: for t1 in 0..n {
        for t2 in (t1 + 1)..n {
            if roots[2 * t1] == roots[2 * t2]
                && roots[2 * t1 + 1] == roots[2 * t2 + 1]
                && verdicts[t1] != verdicts[t2]
            {
                coherent = false;
                break 'outer;
            }
        }
    }

    Ok(MinusOneVerdict {
        unlinked,
        role_preserving,
        irrefl_hit,
        coherent,
        num_loci: unique.len(),
    })
}

