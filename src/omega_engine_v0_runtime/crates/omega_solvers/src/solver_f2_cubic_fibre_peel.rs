//! Exact search over F2 for a linear map that lowers a cubic to degree two on every fibre.
//!
//! The input is the list of cubic monomials of a Boolean polynomial `p` on at most
//! 64 variables. Terms of degree two or less do not change the answer and are not
//! part of the input. A linear map `L` of rank `k` leaves `p` of degree at most two
//! on every fibre `L x = t` exactly when the third-difference form `T(u, v, w)` of
//! `p` is zero on `ker L` in all three slots. `solve` returns a basis of such a
//! kernel of codimension `k`, or reports that the search found none.
//!
//! Method: peel one form at a time. If `K` is such a kernel and `v` is a point of
//! `K` whose contraction `T(v, ., .)` is not zero, some row of that contraction is
//! zero on `K`. Cut by a candidate row, then repeat with `k - 1`. Candidate points
//! are the nonzero members of the span of `k + 1` coordinate vectors independent
//! modulo the radical; contractions of rank above `2 k` are skipped.
//!
//! What is checked where. A returned kernel is replayed by `check_kernel`, which
//! evaluates `T` on the returned basis and does not use the search. That peeling by
//! rows misses no kernel is checked in Lean in the omega_codex repository
//! (`Computation.PeelOneForm`, node DER-11000). The two pruning steps (the span of
//! `k + 1` vectors, the rank cut) are argued by hand and recorded open there as
//! OWE-9000, so `NoMap` carries `NoMapScope::ConditionalOnCandidateCount`.
//!
//! One caller-owned branch budget covers the whole search. Exhaustion is refused,
//! never reported as `NoMap`. All arithmetic is on `u64` masks: no floating point.
//! No lower bound on cost is stated, and nothing is stated for `k` growing with the
//! number of variables. AuthorityEffect: None.

use omega_types::authority::AuthorityEffect;
use std::collections::BTreeSet;

/// Vectors and forms are `u64` masks, so the carrier has at most 64 variables.
pub const MAX_VARIABLES: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CubicFibreError {
    #[error("variable count {0} is above the supported carrier of 64")]
    VariableCount(usize),
    #[error("monomial index {index} is outside the carrier of size {variables}")]
    MonomialIndex { index: usize, variables: usize },
    #[error("a cubic monomial repeats a variable")]
    RepeatedVariable,
    #[error("a kernel vector has a bit outside the carrier")]
    KernelVector,
    #[error("the kernel has {found} independent vectors among {given}, expected {expected}")]
    KernelDimension {
        expected: usize,
        found: usize,
        given: usize,
    },
    #[error("the third-difference form is not zero on the proposed kernel")]
    KernelNotNull,
    #[error("the search exhausted its branch budget {budget}")]
    BranchBudget { budget: u64 },
    #[error("an internal search step produced an invalid cut")]
    SearchInvariant,
}

/// What a `NoMap` answer rests on: the candidate count argued by hand
/// (omega_codex OWE-9000), not on a machine-checked statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NoMapScope {
    ConditionalOnCandidateCount,
}

/// A kernel that passed `check_kernel`. Fields are private: the only constructor is replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NullKernelReceipt {
    variables: usize,
    forms: usize,
    kernel: Vec<u64>,
    branches: u64,
    authority_effect: AuthorityEffect,
}

impl NullKernelReceipt {
    /// Number of forms asked for; the kernel has codimension `min(forms, variables)`.
    pub fn forms(&self) -> usize {
        self.forms
    }

    /// A basis of the kernel, as masks over the variables.
    pub fn kernel(&self) -> &[u64] {
        &self.kernel
    }

    /// Independent linear forms whose common zero set is the kernel: the rows of `L`.
    pub fn cutting_forms(&self) -> Vec<u64> {
        annihilator(&self.kernel, self.variables)
    }

    /// Candidate forms tried by the search; zero for a kernel proposed by the caller.
    pub fn branches(&self) -> u64 {
        self.branches
    }

    pub fn authority_effect(&self) -> &AuthorityEffect {
        &self.authority_effect
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CubicFibreOutcome {
    /// Boxed: the receipt is much larger than the other variant.
    Kernel(Box<NullKernelReceipt>),
    NoMap {
        forms: usize,
        branches: u64,
        scope: NoMapScope,
    },
}

/// The cubic part of a Boolean polynomial, with its third-difference form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CubicFibreProblem {
    variables: usize,
    monomials: Vec<(usize, usize, usize)>,
    form: Form3,
}

impl CubicFibreProblem {
    /// Monomials `x_i x_j x_k` with pairwise distinct indices below `variables`.
    /// Order inside a monomial is ignored and a monomial listed twice cancels.
    pub fn new(
        variables: usize,
        monomials: &[(usize, usize, usize)],
    ) -> Result<Self, CubicFibreError> {
        if variables > MAX_VARIABLES {
            return Err(CubicFibreError::VariableCount(variables));
        }
        let mut kept: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
        for &(i, j, k) in monomials {
            for index in [i, j, k] {
                if index >= variables {
                    return Err(CubicFibreError::MonomialIndex { index, variables });
                }
            }
            if i == j || j == k || i == k {
                return Err(CubicFibreError::RepeatedVariable);
            }
            let mut sorted = [i, j, k];
            sorted.sort_unstable();
            let key = (sorted[0], sorted[1], sorted[2]);
            if !kept.remove(&key) {
                kept.insert(key);
            }
        }
        let monomials: Vec<(usize, usize, usize)> = kept.into_iter().collect();
        let form = Form3::from_sorted_monomials(variables, &monomials);
        Ok(Self {
            variables,
            monomials,
            form,
        })
    }

    pub fn variables(&self) -> usize {
        self.variables
    }

    /// The monomials after cancellation, each with increasing indices, in increasing order.
    pub fn monomials(&self) -> &[(usize, usize, usize)] {
        &self.monomials
    }

    /// `T(u, v, w)`; bits at or above the carrier are ignored.
    pub fn third_difference(&self, u: u64, v: u64, w: u64) -> bool {
        self.form.eval(u, v, w)
    }

    /// Replay a proposed kernel for `forms` forms: every vector inside the carrier, the
    /// vectors independent, their number `variables - min(forms, variables)`, and `T` zero
    /// on their span. This does not use the search.
    pub fn check_kernel(
        &self,
        forms: usize,
        kernel: &[u64],
    ) -> Result<NullKernelReceipt, CubicFibreError> {
        self.replay(forms, kernel, 0)
    }

    fn replay(
        &self,
        forms: usize,
        kernel: &[u64],
        branches: u64,
    ) -> Result<NullKernelReceipt, CubicFibreError> {
        let carrier = carrier_mask(self.variables);
        if kernel.iter().any(|&y| y & !carrier != 0) {
            return Err(CubicFibreError::KernelVector);
        }
        let expected = self.variables - forms.min(self.variables);
        let found = row_basis(kernel).len();
        if found != expected || kernel.len() != expected {
            return Err(CubicFibreError::KernelDimension {
                expected,
                found,
                given: kernel.len(),
            });
        }
        if !self.form.is_null_on(kernel) {
            return Err(CubicFibreError::KernelNotNull);
        }
        Ok(NullKernelReceipt {
            variables: self.variables,
            forms,
            kernel: kernel.to_vec(),
            branches,
            authority_effect: AuthorityEffect::None,
        })
    }

    /// Complete search for `forms` forms within `branch_budget` candidate forms.
    pub fn solve(
        &self,
        forms: usize,
        branch_budget: u64,
    ) -> Result<CubicFibreOutcome, CubicFibreError> {
        let mut budget = BranchBudget::new(branch_budget);
        self.solve_with(forms, &mut budget)
    }

    fn solve_with(
        &self,
        forms: usize,
        budget: &mut BranchBudget,
    ) -> Result<CubicFibreOutcome, CubicFibreError> {
        match self.form.search(forms, budget)? {
            Some(kernel) => {
                let receipt = self.replay(forms, &kernel, budget.used)?;
                Ok(CubicFibreOutcome::Kernel(Box::new(receipt)))
            }
            None => Ok(CubicFibreOutcome::NoMap {
                forms,
                branches: budget.used,
                scope: NoMapScope::ConditionalOnCandidateCount,
            }),
        }
    }

    /// The least number of forms, up to `max_forms`, for which the search finds a kernel.
    /// One budget is shared by all counts tried. `NoMap` reports `max_forms`.
    pub fn minimum_forms(
        &self,
        max_forms: usize,
        branch_budget: u64,
    ) -> Result<CubicFibreOutcome, CubicFibreError> {
        let mut budget = BranchBudget::new(branch_budget);
        for forms in 0..max_forms {
            if let CubicFibreOutcome::Kernel(receipt) = self.solve_with(forms, &mut budget)? {
                return Ok(CubicFibreOutcome::Kernel(receipt));
            }
        }
        self.solve_with(max_forms, &mut budget)
    }

    /// Sampling shortcut for instances where a random point of the kernel has a contraction
    /// of rank exactly `2 * forms`. The row space of such a contraction contains every form
    /// that is zero on the kernel, so row spaces are intersected down to `forms` rows and
    /// the result is replayed. `Ok(None)` says nothing about existence. `seed` drives a
    /// splitmix64 stream, so a run is reproducible.
    pub fn sample(
        &self,
        forms: usize,
        samples: usize,
        seed: u64,
    ) -> Result<Option<NullKernelReceipt>, CubicFibreError> {
        match self.form.sample(forms, samples, seed) {
            Some(kernel) => self.replay(forms, &kernel, 0).map(Some),
            None => Ok(None),
        }
    }
}

/// The number of candidate forms the search may try for `forms` forms: the product over
/// `j = 1..forms` of `(2^(j+1) - 1) (2^(2 j) - 1)`. `None` when it does not fit in `u128`.
pub fn branch_bound(forms: u32) -> Option<u128> {
    let mut acc: u128 = 1;
    for j in 1..=forms {
        let points = 1u128.checked_shl(j + 1)?.checked_sub(1)?;
        let rows = 1u128.checked_shl(2 * j)?.checked_sub(1)?;
        acc = acc.checked_mul(points)?.checked_mul(rows)?;
    }
    Some(acc)
}

struct BranchBudget {
    used: u64,
    limit: u64,
}

impl BranchBudget {
    fn new(limit: u64) -> Self {
        Self { used: 0, limit }
    }

    fn spend(&mut self) -> Result<(), CubicFibreError> {
        if self.used >= self.limit {
            return Err(CubicFibreError::BranchBudget { budget: self.limit });
        }
        self.used += 1;
        Ok(())
    }
}

fn carrier_mask(m: usize) -> u64 {
    if m >= 64 {
        u64::MAX
    } else {
        (1u64 << m) - 1
    }
}

fn parity(x: u64) -> bool {
    x.count_ones() & 1 == 1
}

fn top_bit(x: u64) -> usize {
    63 - x.leading_zeros() as usize
}

/// The combination of `rows` selected by the bits of `selector`.
fn combine(rows: &[u64], selector: u64) -> u64 {
    rows.iter()
        .enumerate()
        .filter(|(i, _)| (selector >> i) & 1 == 1)
        .fold(0u64, |acc, (_, &row)| acc ^ row)
}

/// Reduced row basis of a list of masks, largest leading bit first.
fn row_basis(rows: &[u64]) -> Vec<u64> {
    let mut pivots: Vec<u64> = Vec::new();
    for &row in rows {
        let mut v = row;
        for &p in &pivots {
            if v ^ p < v {
                v ^= p;
            }
        }
        if v != 0 {
            pivots.push(v);
            pivots.sort_unstable_by(|a, b| b.cmp(a));
        }
    }
    pivots
}

/// A basis of `{ y in F2^m : parity(l & y) = 0 for every l in forms }`.
fn annihilator(forms: &[u64], m: usize) -> Vec<u64> {
    let mut rows: Vec<u64> = Vec::new();
    let mut pivots: Vec<usize> = Vec::new();
    for &f in forms {
        let mut v = f;
        for (r, &p) in rows.iter().zip(&pivots) {
            if (v >> p) & 1 == 1 {
                v ^= r;
            }
        }
        if v != 0 {
            let p = top_bit(v);
            for r in rows.iter_mut() {
                if (*r >> p) & 1 == 1 {
                    *r ^= v;
                }
            }
            rows.push(v);
            pivots.push(p);
        }
    }
    let mut out = Vec::new();
    for c in 0..m {
        if pivots.contains(&c) {
            continue;
        }
        let mut y = 1u64 << c;
        for (r, &p) in rows.iter().zip(&pivots) {
            if (r >> c) & 1 == 1 {
                y |= 1u64 << p;
            }
        }
        out.push(y);
    }
    out
}

/// Remove bit `p` from a mask, shifting the higher bits down.
fn drop_bit(x: u64, p: usize) -> u64 {
    let low = x & ((1u64 << p) - 1);
    let high = if p == 63 { 0 } else { (x >> (p + 1)) << p };
    low | high
}

/// A symmetric trilinear form on `F2^m`: `t[i * m + j]` is the mask over `k` of
/// `T(e_i, e_j, e_k)`. `basis[i]` is the vector of the original carrier that the
/// current coordinate `i` stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Form3 {
    m: usize,
    t: Vec<u64>,
    basis: Vec<u64>,
}

impl Form3 {
    /// Indices are already validated: below `n` and pairwise distinct.
    fn from_sorted_monomials(n: usize, monomials: &[(usize, usize, usize)]) -> Self {
        let mut t = vec![0u64; n * n];
        for &(i, j, k) in monomials {
            for (a, b, c) in [
                (i, j, k),
                (i, k, j),
                (j, i, k),
                (j, k, i),
                (k, i, j),
                (k, j, i),
            ] {
                t[a * n + b] ^= 1u64 << c;
            }
        }
        let basis = (0..n).map(|i| 1u64 << i).collect();
        Self { m: n, t, basis }
    }

    /// The row `w -> T(u, v, w)` as a mask.
    fn row(&self, u: u64, v: u64) -> u64 {
        let mut acc = 0u64;
        for i in 0..self.m {
            if (u >> i) & 1 == 1 {
                for j in 0..self.m {
                    if (v >> j) & 1 == 1 {
                        acc ^= self.t[i * self.m + j];
                    }
                }
            }
        }
        acc
    }

    fn eval(&self, u: u64, v: u64, w: u64) -> bool {
        parity(self.row(u, v) & w)
    }

    fn is_zero(&self) -> bool {
        self.t.iter().all(|&x| x == 0)
    }

    /// `T` is zero on the span of `vectors`. By trilinearity and symmetry it is enough to
    /// test the triples of listed vectors, repeats included.
    fn is_null_on(&self, vectors: &[u64]) -> bool {
        for (a, &u) in vectors.iter().enumerate() {
            for (b, &v) in vectors.iter().enumerate().skip(a) {
                let row = self.row(u, v);
                if vectors[b..].iter().any(|&w| parity(row & w)) {
                    return false;
                }
            }
        }
        true
    }

    /// The contraction `T(v, ., .)` as `m` row masks.
    fn contraction(&self, v: u64) -> Vec<u64> {
        let mut rows = vec![0u64; self.m];
        for i in 0..self.m {
            if (v >> i) & 1 == 1 {
                for (j, row) in rows.iter_mut().enumerate() {
                    *row ^= self.t[i * self.m + j];
                }
            }
        }
        rows
    }

    /// A basis of the radical `{ v : T(v, ., .) = 0 }`: the left null space of the
    /// `m x (m * m)` matrix whose row `i` is `t[i * m ..][.. m]`.
    fn radical(&self) -> Vec<u64> {
        let m = self.m;
        let lead = |row: &[u64]| {
            row.iter()
                .position(|&x| x != 0)
                .map(|word| (word, top_bit(row[word])))
        };
        let mut pivots: Vec<((usize, usize), Vec<u64>, u64)> = Vec::new();
        let mut null = Vec::new();
        for i in 0..m {
            let mut row: Vec<u64> = self.t[i * m..(i + 1) * m].to_vec();
            let mut combo = 1u64 << i;
            loop {
                let Some(at) = lead(&row) else {
                    null.push(combo);
                    break;
                };
                match pivots.iter().find(|(p, _, _)| *p == at) {
                    Some((_, other, c)) => {
                        for (x, y) in row.iter_mut().zip(other) {
                            *x ^= *y;
                        }
                        combo ^= *c;
                    }
                    None => {
                        pivots.push((at, row, combo));
                        break;
                    }
                }
            }
        }
        null
    }

    /// `T` restricted to `ker l`, in the basis `y_i = e_i + l_i e_p` for `i != p`, with `p`
    /// the lowest set bit of `l`. `None` if `l` is zero or leaves the current space.
    fn restrict_to_kernel(&self, l: u64) -> Option<Form3> {
        let m = self.m;
        if l == 0 || l & !carrier_mask(m) != 0 {
            return None;
        }
        let p = l.trailing_zeros() as usize;
        let tp: Vec<u64> = self.t[p * m..(p + 1) * m].to_vec();
        let mut t = Vec::with_capacity((m - 1) * (m - 1));
        let mut basis = Vec::with_capacity(m - 1);
        for a in 0..m {
            if a == p {
                continue;
            }
            let la = (l >> a) & 1 == 1;
            for b in 0..m {
                if b == p {
                    continue;
                }
                // T(y_a, y_b, y_c) = t_abc + l_a t_pbc + l_b t_apc + l_c t_abp
                let mut row = self.t[a * m + b];
                if la {
                    row ^= tp[b];
                }
                if (l >> b) & 1 == 1 {
                    row ^= tp[a];
                }
                if (tp[a] >> b) & 1 == 1 {
                    row ^= l;
                }
                t.push(drop_bit(row, p));
            }
            basis.push(if la {
                self.basis[a] ^ self.basis[p]
            } else {
                self.basis[a]
            });
        }
        Some(Form3 { m: m - 1, t, basis })
    }

    /// The vector of the original carrier with current coordinates `y`.
    fn lift(&self, y: u64) -> u64 {
        combine(&self.basis, y)
    }

    /// `k + 1` coordinate vectors independent modulo the span of `radical`, or as many as
    /// exist.
    fn points_off_radical(&self, radical: &[u64], k: usize) -> Vec<u64> {
        let mut span = row_basis(radical);
        let mut chosen: Vec<u64> = Vec::new();
        for i in 0..self.m {
            let mut candidate = span.clone();
            candidate.push(1u64 << i);
            let reduced = row_basis(&candidate);
            if reduced.len() > span.len() {
                span = reduced;
                chosen.push(1u64 << i);
                if chosen.len() == k + 1 {
                    break;
                }
            }
        }
        chosen
    }

    /// A basis, in the original carrier, of a subspace of codimension `min(k, m)` of the
    /// current space on which `T` is zero, or `None` when the search finds none.
    fn search(
        &self,
        k: usize,
        budget: &mut BranchBudget,
    ) -> Result<Option<Vec<u64>>, CubicFibreError> {
        let m = self.m;
        if k >= m {
            return Ok(Some(Vec::new()));
        }
        if self.is_zero() {
            return Ok(Some(self.basis[..m - k].to_vec()));
        }
        if k == 0 {
            return Ok(None);
        }
        let radical = self.radical();
        if m - radical.len() <= k {
            // T factors through at most k forms: a codimension-k subspace of the radical.
            return Ok(Some(
                radical[..m - k].iter().map(|&y| self.lift(y)).collect(),
            ));
        }
        let points = self.points_off_radical(&radical, k);
        let mut tried: BTreeSet<u64> = BTreeSet::new();
        for selector in 1u64..(1u64 << points.len()) {
            let v = combine(&points, selector);
            let rows = row_basis(&self.contraction(v));
            if rows.is_empty() || rows.len() > 2 * k {
                continue;
            }
            for row_selector in 1u64..(1u64 << rows.len()) {
                let l = combine(&rows, row_selector);
                if !tried.insert(l) {
                    continue;
                }
                budget.spend()?;
                let cut = self
                    .restrict_to_kernel(l)
                    .ok_or(CubicFibreError::SearchInvariant)?;
                if let Some(found) = cut.search(k - 1, budget)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    fn sample(&self, k: usize, samples: usize, seed: u64) -> Option<Vec<u64>> {
        let m = self.m;
        if k == 0 || 2 * k > m {
            return None;
        }
        let mut state = seed;
        let mut next = || {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mask = carrier_mask(m);
        let mut forms: Option<Vec<u64>> = None;
        for _ in 0..samples {
            let rows = row_basis(&self.contraction(next() & mask));
            if rows.len() != 2 * k {
                continue;
            }
            let current = match forms.take() {
                None => rows,
                Some(previous) => {
                    // The intersection of two row spaces is the annihilator of the sum of
                    // their annihilators.
                    let mut sum = annihilator(&previous, m);
                    sum.extend(annihilator(&rows, m));
                    row_basis(&annihilator(&sum, m))
                }
            };
            if current.len() > k {
                forms = Some(current);
            } else if current.len() == k {
                let kernel = annihilator(&current, m);
                if self.is_null_on(&kernel) {
                    return Some(kernel.iter().map(|&y| self.lift(y)).collect());
                }
            }
            // Fewer than k rows, or a failed test: a sampled point outside the kernel
            // spoiled the intersection, so the next sample starts again.
        }
        None
    }
}

// Origin: omega_engine/crates_rs/omega_solvers/src/solver_f2_cubic_fibre_peel.rs
// Claim: urn:omega:crates_rs:omega-solvers:solver-f2-cubic-fibre-peel:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=10, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (ten source mutants against the unit tests and tests/omega_solvers/f2_cubic_fibre_peel.rs)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_inputs_are_refused_with_their_reason() {
        assert_eq!(
            CubicFibreProblem::new(65, &[]),
            Err(CubicFibreError::VariableCount(65))
        );
        assert_eq!(
            CubicFibreProblem::new(3, &[(0, 1, 3)]),
            Err(CubicFibreError::MonomialIndex {
                index: 3,
                variables: 3
            })
        );
        assert_eq!(
            CubicFibreProblem::new(3, &[(0, 1, 1)]),
            Err(CubicFibreError::RepeatedVariable)
        );
    }

    #[test]
    fn a_monomial_listed_twice_cancels_whatever_its_order() {
        let p = CubicFibreProblem::new(4, &[(2, 0, 1), (1, 2, 3), (0, 1, 2)]).unwrap();
        assert_eq!(p.monomials(), &[(1, 2, 3)]);
    }

    #[test]
    fn restriction_agrees_with_evaluation_on_the_lifted_basis() {
        let p = CubicFibreProblem::new(5, &[(0, 1, 2), (1, 3, 4), (0, 2, 4)]).unwrap();
        for l in 1u64..32 {
            let cut = p.form.restrict_to_kernel(l).unwrap();
            assert!(cut.basis.iter().all(|&y| !parity(l & y)));
            assert_eq!(row_basis(&cut.basis).len(), 4);
            for a in 0..4 {
                for b in 0..4 {
                    for c in 0..4 {
                        assert_eq!(
                            cut.eval(1 << a, 1 << b, 1 << c),
                            p.form.eval(cut.basis[a], cut.basis[b], cut.basis[c])
                        );
                    }
                }
            }
        }
        assert!(p.form.restrict_to_kernel(0).is_none());
        assert!(p.form.restrict_to_kernel(1 << 5).is_none());
    }

    #[test]
    fn branch_bound_values() {
        assert_eq!(branch_bound(0), Some(1));
        assert_eq!(branch_bound(1), Some(9));
        assert_eq!(branch_bound(2), Some(945));
        assert_eq!(branch_bound(3), Some(893_025));
        assert_eq!(branch_bound(4), Some(7_059_362_625));
        assert_eq!(branch_bound(40), None);
    }
}
