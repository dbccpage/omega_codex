//! Component completion by dyadic bisection, distinct-image completion counts,
//! and the completion-relative 2-adic obstruction (TFQ-0658, TFQ-0666, DER-163).

use crate::ExactRat;

// ---------------------------------------------------------------------------
// TFQ-0658  WitnessedDifference.ComponentCompletion
// Lean: `qabs`, `Bracket`, `Bracket.mid`, `Bracket.width`, `step`, `iter`, `Inv`,
//       `start`, `inv_start`, `inv_step`, `inv_iter`, `width_step`, `step_nested`,
//       `width_iter`, `root_in_bracket`, `mid_close`, `negative_endpoint_control`,
//       `step_of_le`, `step_of_gt`, `table_row1..6`, `table_iter6`, `start_two`,
//       `sq_mod_two`, `nat_sq_two_descent`, `no_rational_sqrt_two`.
// Provenance: new (written from the Lean module; no legacy Rust source).
// The bracket is `[l/s, u/s]` with cleared denominators; nothing here constructs
// a real number or a limit.
// ---------------------------------------------------------------------------

/// `qabs`.
pub fn qabs(x: i128) -> Result<i128, &'static str> {
    x.checked_abs().ok_or("absolute value overflow refused")
}

/// A dyadic bracket `[l / s, u / s]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bracket {
    pub l: i128,
    pub u: i128,
    pub s: i128,
}

fn mul3(a: i128, b: i128, c: i128) -> Result<i128, &'static str> {
    a.checked_mul(b)
        .and_then(|ab| ab.checked_mul(c))
        .ok_or("bracket arithmetic overflow refused")
}

impl Bracket {
    pub const fn new(l: i128, u: i128, s: i128) -> Self {
        Self { l, u, s }
    }

    /// `Bracket.mid`: `l + u`, twice the midpoint numerator.
    pub fn mid(self) -> Result<i128, &'static str> {
        self.l.checked_add(self.u).ok_or("bracket arithmetic overflow refused")
    }

    /// `Bracket.width`: `u - l`.
    pub fn width(self) -> Result<i128, &'static str> {
        self.u.checked_sub(self.l).ok_or("bracket arithmetic overflow refused")
    }

    /// The endpoints as reduced exact rationals `(l/s, u/s)`.
    pub fn endpoints(self) -> Result<(ExactRat, ExactRat), &'static str> {
        Ok((ExactRat::new(self.l, self.s)?, ExactRat::new(self.u, self.s)?))
    }

    /// `Inv a b`: `0 <= l <= u` and `l*l <= a*s*s <= u*u`.
    pub fn inv(self, a: i128) -> Result<bool, &'static str> {
        let target = mul3(a, self.s, self.s)?;
        Ok(0 <= self.l
            && self.l <= self.u
            && mul3(self.l, self.l, 1)? <= target
            && target <= mul3(self.u, self.u, 1)?)
    }

    /// `step a b`: bisect at `l + u` after doubling the scale.
    pub fn step(self, a: i128) -> Result<Self, &'static str> {
        let mid = self.mid()?;
        let s2 = self.s.checked_mul(2).ok_or("bracket arithmetic overflow refused")?;
        if mul3(mid, mid, 1)? <= mul3(a, s2, s2)? {
            Ok(Self { l: mid, u: self.u.checked_mul(2).ok_or("bracket arithmetic overflow refused")?, s: s2 })
        } else {
            Ok(Self { l: self.l.checked_mul(2).ok_or("bracket arithmetic overflow refused")?, u: mid, s: s2 })
        }
    }

    /// `iter a n b`.
    pub fn iter(self, a: i128, n: u32) -> Result<Self, &'static str> {
        let mut b = self;
        for _ in 0..n {
            b = b.step(a)?;
        }
        Ok(b)
    }

    /// `root_in_bracket` on an instance: when `Inv a b`, `0 <= r` and
    /// `r*r = a*s*s` hold, reports whether `l <= r <= u`. Refused when a
    /// hypothesis fails.
    pub fn contains_scaled_root(self, a: i128, r: i128) -> Result<bool, &'static str> {
        if !self.inv(a)? {
            return Err("bracket invariant fails");
        }
        if r < 0 || mul3(r, r, 1)? != mul3(a, self.s, self.s)? {
            return Err("not a nonnegative scaled root");
        }
        Ok(self.l <= r && r <= self.u)
    }

    /// `mid_close` on an instance: for `l <= x <= u`, `|2x - mid| <= width`.
    /// Refused when `x` lies outside the bracket numerators.
    pub fn mid_close(self, x: i128) -> Result<bool, &'static str> {
        if x < self.l || x > self.u {
            return Err("point outside the bracket");
        }
        let doubled = x.checked_mul(2).ok_or("bracket arithmetic overflow refused")?;
        let gap = doubled.checked_sub(self.mid()?).ok_or("bracket arithmetic overflow refused")?;
        Ok(qabs(gap)? <= self.width()?)
    }
}

/// `start a = (0, max 1 a)` at scale `1`.
pub fn start(a: i128) -> Bracket {
    Bracket { l: 0, u: if a <= 1 { 1 } else { a }, s: 1 }
}

/// `no_rational_sqrt_two` searched on a box: the pairs `(n, d)` with
/// `1 <= d <= bound`, `n <= 2 * bound` and `n*n = 2*d*d`. The Lean theorem says
/// the list is empty for every bound.
pub fn rational_sqrt_two_candidates(bound: u64) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for d in 1..=bound {
        let target = 2 * (d as u128) * (d as u128);
        for n in 0..=2 * bound {
            if (n as u128) * (n as u128) == target {
                out.push((n, d));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// TFQ-0666  WitnessedDifference.DistinctImageCompletion
// Lean: `q3`, `rawPair`, `quotientRow`, `inRepairLine`, `inRealizablePlane`,
//       `both_rows_leave_only_zero`, `quotient_row_kernel_lies_in_repair`,
//       `quotient_row_hides_realizable_defect`, `joint_count_on_reverse_inclusion`,
//       `separate_sum_exceeds_joint_on_reverse_inclusion`,
//       `excess_is_the_visible_realizable_complement`, `proper_inclusion_counts`,
//       `neither_inclusion_gap`, `annihilator_of_repair_line`,
//       `every_repair_annihilator_misses_e1`, `full_space_repair_is_quotient_trivial`,
//       `admissible_preimage_realizes_defect`.
// Provenance: ported from theory_of_finite_quantum_mechanics@e45ed2e133920aa3790af8c5e072ee9829898490
//   :code/rust/src/wdp/distinct_image_completion.rs (`DistinctImageProblem`,
//   `subspaces`, `analyze`, `raw_holds`, `quotient_holds`,
//   `realizable_quotient_holds`, `report`), adapted: `ExactRat` and a local exact
//   elimination instead of `BigRational` and the legacy linear-algebra crate.
// Difference from the legacy claim, kept explicit: the legacy `DimensionFacts`
// names its counts `*_minimum`. Here they are `*_count`: the dimension formulas
// are computed, and no minimality over any class of observer suites is checked
// or claimed (the Lean header says the general dimension theorem is a written
// proof, and its numeric theorems are evaluations of the formulas).
// Not ported: `produce_completion`, `check_completion`, `check_repair_operation`,
// `annihilator_status`, `produce_shelf`, `check_shelf`.
// ---------------------------------------------------------------------------

pub type Vector = Vec<ExactRat>;

/// Integer vector as exact rationals.
pub fn int_vector(entries: &[i128]) -> Vector {
    entries.iter().map(|&e| ExactRat::from_int(e)).collect()
}

fn is_zero(v: &ExactRat) -> bool {
    *v == ExactRat::zero()
}

/// Reduced row echelon form: the nonzero rows and their pivot columns.
fn rref(mut rows: Vec<Vector>, ncols: usize) -> Result<(Vec<Vector>, Vec<usize>), &'static str> {
    let mut pivots = Vec::new();
    let mut rank = 0usize;
    for col in 0..ncols {
        let Some(found) = (rank..rows.len()).find(|&r| !is_zero(&rows[r][col])) else {
            continue;
        };
        rows.swap(rank, found);
        let pivot = rows[rank][col];
        for c in 0..ncols {
            rows[rank][c] = rows[rank][c].checked_div(pivot)?;
        }
        for r in 0..rows.len() {
            if r != rank && !is_zero(&rows[r][col]) {
                let factor = rows[r][col];
                for c in 0..ncols {
                    let delta = factor.checked_mul(rows[rank][c])?;
                    rows[r][c] = rows[r][c].checked_sub(delta)?;
                }
            }
        }
        pivots.push(col);
        rank += 1;
    }
    rows.truncate(rank);
    Ok((rows, pivots))
}

/// A basis of the span of the listed vectors.
fn span(vectors: &[Vector], n: usize) -> Result<Vec<Vector>, &'static str> {
    Ok(rref(vectors.to_vec(), n)?.0)
}

/// A basis of `{ v : row . v = 0 for every row }`.
fn null_space(rows: &[Vector], n: usize) -> Result<Vec<Vector>, &'static str> {
    let (reduced, pivots) = rref(rows.to_vec(), n)?;
    let mut basis = Vec::new();
    for free in (0..n).filter(|c| !pivots.contains(c)) {
        let mut v = vec![ExactRat::zero(); n];
        v[free] = ExactRat::one();
        for (r, &p) in pivots.iter().enumerate() {
            v[p] = ExactRat::zero().checked_sub(reduced[r][free])?;
        }
        basis.push(v);
    }
    Ok(basis)
}

/// A basis of the intersection of two spans.
fn intersect(x: &[Vector], y: &[Vector], n: usize) -> Result<Vec<Vector>, &'static str> {
    if x.is_empty() || y.is_empty() {
        return Ok(Vec::new());
    }
    // Rows indexed by coordinate; columns are the x vectors then the negated y vectors.
    let mut system = Vec::with_capacity(n);
    for i in 0..n {
        let mut row: Vector = x.iter().map(|v| v[i]).collect();
        for v in y {
            row.push(ExactRat::zero().checked_sub(v[i])?);
        }
        system.push(row);
    }
    let mut vectors = Vec::new();
    for coeffs in null_space(&system, x.len() + y.len())? {
        let mut v = vec![ExactRat::zero(); n];
        for (col, c) in x.iter().zip(&coeffs) {
            for i in 0..n {
                v[i] = v[i].checked_add(col[i].checked_mul(*c)?)?;
            }
        }
        vectors.push(v);
    }
    span(&vectors, n)
}

fn contained(sub: &[Vector], sup: &[Vector], n: usize) -> Result<bool, &'static str> {
    let mut joined = sup.to_vec();
    joined.extend_from_slice(sub);
    Ok(span(&joined, n)?.len() == span(sup, n)?.len())
}

/// `report`: the values of the rows on a vector.
pub fn report(rows: &[Vector], v: &Vector) -> Result<Vector, &'static str> {
    rows.iter()
        .map(|r| {
            if r.len() != v.len() {
                return Err("vector shape mismatch refused");
            }
            let mut acc = ExactRat::zero();
            for (a, b) in r.iter().zip(v) {
                acc = acc.checked_add(a.checked_mul(*b)?)?;
            }
            Ok(acc)
        })
        .collect()
}

/// Realization image `R` (span of `source_columns`), repair image `B` (span of
/// `repair_columns`) and an existing observer with kernel `K`, in a rational
/// space of dimension `ambient`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DistinctImageProblem {
    ambient: usize,
    source_columns: Vec<Vector>,
    repair_columns: Vec<Vector>,
    observer_rows: Vec<Vector>,
}

/// Dimensions of `R`, `B`, `K`, `R∩K`, `K∩B`, `T = R∩K∩B`, and the row counts
/// computed from them (see the section header: counts, not claimed minima).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DimensionFacts {
    pub dim_r: usize,
    pub dim_b: usize,
    pub dim_k: usize,
    pub dim_rk: usize,
    pub dim_kb: usize,
    pub dim_t: usize,
    /// `dim(R∩K)`.
    pub raw_count: usize,
    /// `dim K - dim(K∩B)`.
    pub quotient_count: usize,
    /// `dim K - dim(K∩B) + dim(R∩K∩B)`.
    pub joint_count: usize,
    /// `dim(R∩K) - dim(R∩K∩B)`.
    pub realizable_quotient_count: usize,
    /// `raw_count + quotient_count`.
    pub separate_sum: usize,
}

impl DistinctImageProblem {
    pub fn new(
        ambient: usize,
        source_columns: Vec<Vector>,
        repair_columns: Vec<Vector>,
        observer_rows: Vec<Vector>,
    ) -> Result<Self, &'static str> {
        if ambient == 0 {
            return Err("ambient dimension must be positive");
        }
        if source_columns
            .iter()
            .chain(&repair_columns)
            .chain(&observer_rows)
            .any(|v| v.len() != ambient)
        {
            return Err("vector shape mismatch refused");
        }
        Ok(Self { ambient, source_columns, repair_columns, observer_rows })
    }

    fn check_rows(&self, rows: &[Vector]) -> Result<(), &'static str> {
        if rows.iter().any(|v| v.len() != self.ambient) {
            return Err("vector shape mismatch refused");
        }
        Ok(())
    }

    pub fn analyze(&self) -> Result<DimensionFacts, &'static str> {
        let n = self.ambient;
        let r = span(&self.source_columns, n)?;
        let b = span(&self.repair_columns, n)?;
        let k = null_space(&self.observer_rows, n)?;
        let rk = intersect(&r, &k, n)?;
        let kb = intersect(&k, &b, n)?;
        let t = intersect(&rk, &b, n)?;
        let quotient = k.len() - kb.len();
        Ok(DimensionFacts {
            dim_r: r.len(),
            dim_b: b.len(),
            dim_k: k.len(),
            dim_rk: rk.len(),
            dim_kb: kb.len(),
            dim_t: t.len(),
            raw_count: rk.len(),
            quotient_count: quotient,
            joint_count: quotient + t.len(),
            realizable_quotient_count: rk.len() - t.len(),
            separate_sum: rk.len() + quotient,
        })
    }

    /// A basis of the common kernel of the existing observer and the added rows.
    pub fn joint_kernel(&self, rows: &[Vector]) -> Result<Vec<Vector>, &'static str> {
        self.check_rows(rows)?;
        let mut all = self.observer_rows.clone();
        all.extend_from_slice(rows);
        null_space(&all, self.ambient)
    }

    /// Raw completion: no nonzero realizable vector is hidden from the joint observer.
    pub fn raw_holds(&self, rows: &[Vector]) -> Result<bool, &'static str> {
        let n = self.ambient;
        Ok(intersect(&span(&self.source_columns, n)?, &self.joint_kernel(rows)?, n)?.is_empty())
    }

    /// Quotient completion: everything hidden from the joint observer lies in `B`.
    pub fn quotient_holds(&self, rows: &[Vector]) -> Result<bool, &'static str> {
        contained(&self.joint_kernel(rows)?, &span(&self.repair_columns, self.ambient)?, self.ambient)
    }

    /// Realizable quotient completion: every hidden realizable vector lies in `B`.
    pub fn realizable_quotient_holds(&self, rows: &[Vector]) -> Result<bool, &'static str> {
        let n = self.ambient;
        let hidden = intersect(&span(&self.source_columns, n)?, &self.joint_kernel(rows)?, n)?;
        contained(&hidden, &span(&self.repair_columns, n)?, n)
    }

    /// `annihilator_of_repair_line`, hypothesis: the row vanishes on every repair column.
    pub fn annihilates_repair(&self, row: &Vector) -> Result<bool, &'static str> {
        for column in &self.repair_columns {
            if !is_zero(&report(std::slice::from_ref(row), column)?[0]) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

// ---------------------------------------------------------------------------
// DER-163  WitnessedDifference.CompletionRelativeObstruction
// Lean: `x`, `geoSum`, `x_eq_neg_sum`, `thread_identity`, `two_pow_dvd_neg_two_pow`,
//       `stage_solvable`, `stage_compatible`, `no_integral_solution`,
//       `local_solvable_global_unsolvable`, `shifted_equation_has_solution`,
//       `Factors`, `DescBelow`, `FinDesc`, `decode`, `findIn`, `firstCol`,
//       `decode_agrees`, `stage_factors_iff`, `moving_witness_below`,
//       `moving_witness_all`, `collision_blocks_factor`, `finStates`,
//       `fin_states_complete`, `small_descent_stage_zero`, `small_descent_stage_one`,
//       `all_stages_collide_not_descent`, `incomplete_list_needs_complete`.
// Provenance: new (written from the Lean module, which is itself a
// reconstruction of LGGR@0b026fac77076df047bcc77f2dfd6533d9e91f11; that
// repository was not read for this port).
// Layer, as in Lean: structural obstruction, stage by stage. The 2-adic limit
// `-1/3` is not constructed; `moving_witness_all` over every stage `i : Nat` is
// only available here in the bounded form `moving_witness_below`.
// ---------------------------------------------------------------------------

/// Largest stage supported by `i128` arithmetic.
pub const MAX_STAGE: u32 = 120;

fn neg_two_pow(n: u32) -> Result<i128, &'static str> {
    if n > MAX_STAGE {
        return Err("stage exceeds the native word");
    }
    Ok(if n % 2 == 0 { 1i128 << n } else { -(1i128 << n) })
}

fn two_pow(n: u32) -> Result<i128, &'static str> {
    if n > MAX_STAGE {
        return Err("stage exceeds the native word");
    }
    Ok(1i128 << n)
}

/// `geoSum n`: the sum of `(-2)^k` over `k < n`.
pub fn geo_sum(n: u32) -> Result<i128, &'static str> {
    let mut acc = 0i128;
    for k in 0..n {
        acc = acc.checked_add(neg_two_pow(k)?).ok_or("thread overflow refused")?;
    }
    Ok(acc)
}

/// The thread `x 0 = 0`, `x (n+1) = x n - (-2)^n`.
pub fn thread_x(n: u32) -> Result<i128, &'static str> {
    let mut x = 0i128;
    for k in 0..n {
        x = x.checked_sub(neg_two_pow(k)?).ok_or("thread overflow refused")?;
    }
    Ok(x)
}

fn stage_value(z: i128) -> Result<i128, &'static str> {
    z.checked_mul(3).and_then(|t| t.checked_add(1)).ok_or("stage arithmetic overflow refused")
}

/// `thread_identity`: `3 * x n + 1 = (-2)^n`.
pub fn thread_identity_holds(n: u32) -> Result<bool, &'static str> {
    Ok(stage_value(thread_x(n)?)? == neg_two_pow(n)?)
}

/// Stage `n` of the congruence: `2^n` divides `3 z + 1` (`stage_solvable` at `z = x n`).
pub fn solves_stage(z: i128, n: u32) -> Result<bool, &'static str> {
    Ok(stage_value(z)? % two_pow(n)? == 0)
}

/// `stage_compatible`: `2^n` divides `x (n+1) - x n`.
pub fn stage_compatible(n: u32) -> Result<bool, &'static str> {
    let diff = thread_x(n + 1)?.checked_sub(thread_x(n)?).ok_or("thread overflow refused")?;
    Ok(diff % two_pow(n)? == 0)
}

/// `no_integral_solution` with its witness: the least stage `n` at which `2^n`
/// does not divide `3 z + 1`.
pub fn first_failing_stage(z: i128) -> Result<u32, &'static str> {
    for n in 0..=MAX_STAGE {
        if !solves_stage(z, n)? {
            return Ok(n);
        }
    }
    Err("no failing stage within the native word")
}

/// `shifted_equation_has_solution`, stage `n`: `2^n` divides `3 z + 3`.
pub fn solves_shifted_stage(z: i128, n: u32) -> Result<bool, &'static str> {
    let value = z.checked_mul(3).and_then(|t| t.checked_add(3)).ok_or("stage arithmetic overflow refused")?;
    Ok(value % two_pow(n)? == 0)
}

/// `firstCol` on one list: the first pair of listed states with equal stage
/// value and different defect.
pub fn stage_collision<X, Y: PartialEq>(
    xs: &[X],
    p: impl Fn(&X) -> u64,
    d: impl Fn(&X) -> Y,
) -> Option<(usize, usize)> {
    for a in 0..xs.len() {
        for b in 0..xs.len() {
            if p(&xs[a]) == p(&xs[b]) && d(&xs[a]) != d(&xs[b]) {
                return Some((a, b));
            }
        }
    }
    None
}

/// `decode p D y0 xs n`: the defect of the first listed state whose stage value
/// is `n`, and `y0` when there is none.
pub fn decode<X, Y>(xs: &[X], p: impl Fn(&X) -> u64, d: impl Fn(&X) -> Y, y0: Y, n: u64) -> Y {
    match xs.iter().find(|s| p(s) == n) {
        Some(s) => d(s),
        None => y0,
    }
}

/// `Factors p D` checked against the search decoder on the listed states:
/// `D s = decode (p s)` for every listed `s`. On a complete list this decides
/// `Factors` (`stage_factors_iff`); on an incomplete list it does not
/// (`incomplete_list_needs_complete`).
pub fn decoder_agrees_on<X, Y: PartialEq + Clone>(
    xs: &[X],
    p: impl Fn(&X) -> u64,
    d: impl Fn(&X) -> Y,
    y0: Y,
) -> bool {
    xs.iter().all(|s| d(s) == decode(xs, &p, &d, y0.clone(), p(s)))
}

/// `moving_witness_below`: for the stages `i < m`, the collision at each stage
/// (`None` where the stage has none). `DescBelow m` fails on a complete list
/// exactly when every entry is `Some`.
pub fn moving_witnesses<X, Y: PartialEq>(
    xs: &[X],
    m: u32,
    proj: impl Fn(u32, &X) -> u64,
    d: impl Fn(&X) -> Y,
) -> Vec<Option<(usize, usize)>> {
    (0..m).map(|i| stage_collision(xs, |s| proj(i, s), &d)).collect()
}

/// `DescBelow m proj D` on a complete list, decided through the decoders.
pub fn desc_below<X, Y: PartialEq + Clone>(
    xs: &[X],
    m: u32,
    proj: impl Fn(u32, &X) -> u64,
    d: impl Fn(&X) -> Y,
    y0: Y,
) -> bool {
    (0..m).any(|i| decoder_agrees_on(xs, |s| proj(i, s), &d, y0.clone()))
}
