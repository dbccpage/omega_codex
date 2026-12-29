//! DER-600 (OmegaCodex.Presentation): sameness of two finite pointed presentations,
//! decided by Moore refinement on the n x m product table.
//!
//! Mirrors the Lean definitions `rel`, `refineRel`, `rounds`, `decideSame`,
//! `readoutComparisons` and `lookupBudget`, and is checked against the Lean theorems
//! `decideSame_correct`, `price_rounds`, `distinguishing_word_lt`,
//! `readoutComparisons_eq` and `price_total` on finite instances only
//! (tests/presentation/observers.rs, `der_600_*`). Provenance: new.
//!
//! The counts below are what this Rust implementation performs. They are an
//! instrumented count of this code, not a Lean theorem about any implementation; the
//! Lean `price_total` is an inequality about the stated expression `lookupBudget`.
//!
//! Assumptions, as in Lean: finite carriers `0..n` and `0..m`, a finite context list
//! `0..k` that the words range over, and decidable (here `u64`) readout equality.

/// A finite presentation: carrier `0..n`, action `act[c][x]` for contexts `0..k`,
/// readout `obs[x]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinPres {
    pub n: usize,
    pub act: Vec<Vec<usize>>,
    pub obs: Vec<u64>,
}

impl FinPres {
    /// Refuses empty carriers, ragged tables and out-of-range targets.
    pub fn new(n: usize, act: Vec<Vec<usize>>, obs: Vec<u64>) -> Result<Self, &'static str> {
        if n == 0 {
            return Err("empty carrier refused");
        }
        if obs.len() != n {
            return Err("readout table length mismatch");
        }
        for row in &act {
            if row.len() != n {
                return Err("action table length mismatch");
            }
            if row.iter().any(|&y| y >= n) {
                return Err("action target out of range");
            }
        }
        Ok(Self { n, act, obs })
    }

    pub fn contexts(&self) -> usize {
        self.act.len()
    }

    /// Emission: run `word` (head first) from `x` and read out.
    pub fn emit(&self, x: usize, word: &[usize]) -> u64 {
        let mut s = x;
        for &c in word {
            s = self.act[c][s];
        }
        self.obs[s]
    }
}

/// The result of one run of the procedure, with its instrumented counts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SamenessRun {
    /// `decideSame` at the requested pair.
    pub same: bool,
    /// Rounds executed: always `rounds(n, m) = n*m - 1`, as in Lean.
    pub rounds_executed: usize,
    /// First round `k` with `rel (k+1) = rel k` on every pair (a finite observation).
    pub first_stable_round: usize,
    /// Readout comparisons made by this code (round 0 only).
    pub readout_comparisons: usize,
    /// Table lookups made by this code, evaluating every conjunct (no short-circuit).
    pub table_lookups: usize,
    /// The final table `rel (n*m - 1)`.
    pub table: Vec<Vec<bool>>,
}

/// Lean `rounds n m := n * m - 1`.
pub fn rounds(n: usize, m: usize) -> usize {
    (n * m).saturating_sub(1)
}

/// Lean `lookupBudget n m c := rounds n m * (n * m * (1 + c))`.
pub fn lookup_budget(n: usize, m: usize, c: usize) -> usize {
    rounds(n, m) * (n * m * (1 + c))
}

/// Moore refinement on the product table, mirroring Lean `rel` / `decideSame`.
pub fn decide_same(a: &FinPres, b: &FinPres, x: usize, y: usize) -> Result<SamenessRun, &'static str> {
    if a.contexts() != b.contexts() {
        return Err("presentations over different context lists refused");
    }
    if x >= a.n || y >= b.n {
        return Err("start state out of range");
    }
    let (n, m, k) = (a.n, b.n, a.contexts());
    let mut comparisons = 0usize;
    let mut table: Vec<Vec<bool>> = (0..n)
        .map(|i| {
            (0..m)
                .map(|j| {
                    comparisons += 1;
                    a.obs[i] == b.obs[j]
                })
                .collect()
        })
        .collect();
    let mut lookups = 0usize;
    let mut first_stable: Option<usize> = None;
    let r = rounds(n, m);
    for round in 0..r {
        let mut next = vec![vec![false; m]; n];
        for i in 0..n {
            for j in 0..m {
                lookups += 1;
                let mut v = table[i][j];
                for c in 0..k {
                    lookups += 1;
                    let t = table[a.act[c][i]][b.act[c][j]];
                    v = v & t;
                }
                next[i][j] = v;
            }
        }
        if first_stable.is_none() && next == table {
            first_stable = Some(round);
        }
        table = next;
    }
    Ok(SamenessRun {
        same: table[x][y],
        rounds_executed: r,
        first_stable_round: first_stable.unwrap_or(r),
        readout_comparisons: comparisons,
        table_lookups: lookups,
        table,
    })
}

/// Brute force: equal emission on every word over `0..k` of length `<= max_len`.
/// Returns a shortest distinguishing word if one exists within the bound.
pub fn brute_force_distinguish(a: &FinPres, b: &FinPres, x: usize, y: usize, max_len: usize) -> Option<Vec<usize>> {
    let k = a.contexts();
    // Breadth-first over pair states gives a shortest word.
    let mut frontier: Vec<(usize, usize, Vec<usize>)> = vec![(x, y, vec![])];
    let mut seen = vec![vec![false; b.n]; a.n];
    seen[x][y] = true;
    for len in 0..=max_len {
        let mut next = Vec::new();
        for (i, j, w) in frontier {
            if a.obs[i] != b.obs[j] {
                return Some(w);
            }
            if len == max_len {
                continue;
            }
            for c in 0..k {
                let (i2, j2) = (a.act[c][i], b.act[c][j]);
                if !seen[i2][j2] {
                    seen[i2][j2] = true;
                    let mut w2 = w.clone();
                    w2.push(c);
                    next.push((i2, j2, w2));
                }
            }
        }
        frontier = next;
    }
    None
}

/// All words over `0..k` of length `<= max_len`, compared literally (no pair-state pruning).
pub fn all_words_agree(a: &FinPres, b: &FinPres, x: usize, y: usize, max_len: usize) -> bool {
    let k = a.contexts();
    let mut words: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..=max_len {
        for w in &words {
            if a.emit(x, w) != b.emit(y, w) {
                return false;
            }
        }
        let mut next = Vec::new();
        for w in &words {
            for c in 0..k {
                let mut w2 = w.clone();
                w2.push(c);
                next.push(w2);
            }
        }
        words = next;
    }
    true
}
