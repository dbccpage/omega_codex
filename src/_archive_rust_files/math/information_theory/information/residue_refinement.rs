//! DER-15020, DER-15021, and DER-15022. Test 1c (`H_refinement` Reasoning leg +
//! exploratory `H_participation`): fixed-record residue monotonicity and optimal
//! decreasing-multiplicity binary coding (`DER-15020`), fixed-population sample
//! coverage vs row-preserving drift stalls (`DER-15021`), and finite operational
//! continuation recovery (`DER-15022`, keeping `OWE-11004` open).
//!
//! Lean module mirrored:
//! - `WitnessedDifference.ResidueRefinement`
//!   (`fm/lean/WitnessedDifference/ResidueRefinement.lean`)
//!
//! Exact integers and arbitrary-precision rationals (`BigInt` / `BigRational`)
//! only; zero floats; 100% checked arithmetic, `try_from` conversions, and
//! bounds-checked slice lookups returning typed [`Refused`] values.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Maximum record count accepted by finite table audits.
pub const MAX_RECORDS: usize = 256;
/// Maximum channel count accepted by finite table audits.
pub const MAX_CHANNELS: usize = 64;
/// Maximum sample draw count accepted by exact rational power checks.
pub const MAX_SAMPLE_DRAWS: usize = 64;
/// Maximum binomial parameter `n` accepted by exact without-replacement checks.
pub const MAX_BINOM_N: usize = 64;

/// Typed refusal returned whenever arithmetic overflows, division by zero is
/// requested, a parameter exceeds its declared cap, or a finite table violates
/// structural invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        op: &'static str,
    },
    DivisionByZero {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
}

pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_sub_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_get<'a, T>(slice: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    slice.get(idx).ok_or(Refused::InvalidModel { reason })
}

pub fn ck_get_mut<'a, T>(
    slice: &'a mut [T],
    idx: usize,
    reason: &'static str,
) -> Result<&'a mut T, Refused> {
    slice.get_mut(idx).ok_or(Refused::InvalidModel { reason })
}

pub fn rat_from_i128(num: i128, den: i128) -> Result<BigRational, Refused> {
    if den == 0 {
        return Err(Refused::DivisionByZero { op: "rat_from_i128" });
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

pub fn rat_from_usize(v: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

pub fn rat_pow(base: &BigRational, exp: usize) -> Result<BigRational, Refused> {
    if exp > MAX_SAMPLE_DRAWS {
        return Err(Refused::DomainBound {
            param: "exp",
            given: exp,
            max: MAX_SAMPLE_DRAWS,
        });
    }
    let mut acc = BigRational::one();
    for _ in 0..exp {
        acc *= base;
    }
    Ok(acc)
}

pub fn rat_div_checked(lhs: &BigRational, rhs: &BigRational, op: &'static str) -> Result<BigRational, Refused> {
    if rhs.is_zero() {
        return Err(Refused::DivisionByZero { op });
    }
    Ok(lhs / rhs)
}

pub fn rat_min(a: &BigRational, b: &BigRational) -> BigRational {
    if a <= b {
        a.clone()
    } else {
        b.clone()
    }
}

// ============================================================================
// 1. Regime A (DER-15020): Fixed Records, Appended Channels, Optimal Coding
// ============================================================================

/// Finite report family `F : Fin f -> Fin n -> Fin r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamTable {
    pub n: usize,
    pub r: usize,
    pub reports: Vec<Vec<usize>>,
}

impl FamTable {
    pub fn empty(n: usize, r: usize) -> Result<Self, Refused> {
        if n > MAX_RECORDS {
            return Err(Refused::DomainBound {
                param: "n",
                given: n,
                max: MAX_RECORDS,
            });
        }
        Ok(Self {
            n,
            r,
            reports: Vec::new(),
        })
    }

    pub fn validate(&self) -> Result<(), Refused> {
        if self.n > MAX_RECORDS {
            return Err(Refused::DomainBound {
                param: "n",
                given: self.n,
                max: MAX_RECORDS,
            });
        }
        if self.reports.len() > MAX_CHANNELS {
            return Err(Refused::DomainBound {
                param: "f",
                given: self.reports.len(),
                max: MAX_CHANNELS,
            });
        }
        for rep in &self.reports {
            if rep.len() != self.n {
                return Err(Refused::InvalidModel {
                    reason: "report_len_mismatch",
                });
            }
            for &val in rep {
                if val >= self.r {
                    return Err(Refused::InvalidModel {
                        reason: "report_value_out_of_range",
                    });
                }
            }
        }
        Ok(())
    }

    pub fn append(&self, q: Vec<usize>) -> Result<Self, Refused> {
        self.validate()?;
        if self.reports.len() >= MAX_CHANNELS {
            return Err(Refused::DomainBound {
                param: "f",
                given: ck_add_usize(self.reports.len(), 1, "append_f")?,
                max: MAX_CHANNELS,
            });
        }
        if q.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "append_channel_len_mismatch",
            });
        }
        for &val in &q {
            if val >= self.r {
                return Err(Refused::InvalidModel {
                    reason: "append_value_out_of_range",
                });
            }
        }
        let mut next = self.reports.clone();
        next.push(q);
        Ok(Self {
            n: self.n,
            r: self.r,
            reports: next,
        })
    }

    pub fn same(&self, x: usize, y: usize) -> Result<bool, Refused> {
        if x >= self.n || y >= self.n {
            return Err(Refused::InvalidModel {
                reason: "record_index_out_of_range",
            });
        }
        for rep in &self.reports {
            if *ck_get(rep, x, "same_x")? != *ck_get(rep, y, "same_y")? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Constructive count of inhabited joint signatures via least-index representatives.
    pub fn class_count(&self) -> Result<usize, Refused> {
        self.validate()?;
        let mut count = 0usize;
        for x in 0..self.n {
            let mut is_min = true;
            for y in 0..x {
                if self.same(x, y)? {
                    is_min = false;
                    break;
                }
            }
            if is_min {
                count = ck_add_usize(count, 1, "class_count_inc")?;
            }
        }
        Ok(count)
    }

    /// Ordered conflicting pairs `(x, y)` with `Same F x y && a[x] != a[y]`.
    pub fn residue_count(&self, readout: &[i128]) -> Result<usize, Refused> {
        self.validate()?;
        if readout.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "readout_len_mismatch",
            });
        }
        let mut count = 0usize;
        for x in 0..self.n {
            let ax = *ck_get(readout, x, "res_ax")?;
            for y in 0..self.n {
                let ay = *ck_get(readout, y, "res_ay")?;
                if self.same(x, y)? && ax != ay {
                    count = ck_add_usize(count, 1, "residue_inc")?;
                }
            }
        }
        Ok(count)
    }

    /// Unordered conflicting pairs `{x, y}` (`x < y`): always equals `residue_count / 2`.
    pub fn unordered_residue_pairs(&self, readout: &[i128]) -> Result<usize, Refused> {
        self.validate()?;
        if readout.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "readout_len_mismatch",
            });
        }
        let mut count = 0usize;
        for x in 0..self.n {
            let ax = *ck_get(readout, x, "ures_ax")?;
            let start_y = ck_add_usize(x, 1, "ures_next")?;
            for y in start_y..self.n {
                let ay = *ck_get(readout, y, "ures_ay")?;
                if self.same(x, y)? && ax != ay {
                    count = ck_add_usize(count, 1, "ures_inc")?;
                }
            }
        }
        Ok(count)
    }

    pub fn is_recoverable(&self, readout: &[i128]) -> Result<bool, Refused> {
        Ok(self.residue_count(readout)? == 0)
    }

    pub fn is_separating_step(&self, readout: &[i128], q: &[usize]) -> Result<bool, Refused> {
        self.validate()?;
        if readout.len() != self.n || q.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "sep_len_mismatch",
            });
        }
        for &sym in q {
            if sym >= self.r {
                return Err(Refused::InvalidModel {
                    reason: "sep_channel_symbol_out_of_range",
                });
            }
        }
        for x in 0..self.n {
            let ax = *ck_get(readout, x, "sep_ax")?;
            let qx = *ck_get(q, x, "sep_qx")?;
            for y in 0..self.n {
                let ay = *ck_get(readout, y, "sep_ay")?;
                let qy = *ck_get(q, y, "sep_qy")?;
                if self.same(x, y)? && ax != ay && qx != qy {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub fn fibre_of(&self, x: usize) -> Result<Vec<usize>, Refused> {
        self.validate()?;
        if x >= self.n {
            return Err(Refused::InvalidModel {
                reason: "fibre_x_out_of_range",
            });
        }
        let mut fib = Vec::new();
        for y in 0..self.n {
            if self.same(x, y)? {
                fib.push(y);
            }
        }
        Ok(fib)
    }

    /// Maximum number of distinct readout values occurring inside any single fibre (`0` at `n = 0`).
    pub fn max_fibre_values(&self, readout: &[i128]) -> Result<usize, Refused> {
        self.validate()?;
        if readout.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "max_fib_readout_len",
            });
        }
        let mut best = 0usize;
        for x in 0..self.n {
            let fib = self.fibre_of(x)?;
            let mut distinct = BTreeSet::new();
            for y in fib {
                distinct.insert(*ck_get(readout, y, "max_fib_val")?);
            }
            if distinct.len() > best {
                best = distinct.len();
            }
        }
        Ok(best)
    }

    /// Constructive decreasing-multiplicity `alternatingBit` binary channel (mirroring
    /// `ResidueRefinement.alternatingBit` with exact first-appearance insertion-sort tie break).
    /// Partitions records into fibres once and caches per-fibre multiplicities.
    pub fn alternating_bit_channel(&self, readout: &[i128]) -> Result<Vec<usize>, Refused> {
        self.validate()?;
        if self.r < 2 {
            return Err(Refused::InvalidModel {
                reason: "alternating_requires_r_ge_2",
            });
        }
        if readout.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "alt_readout_len",
            });
        }
        let mut out = vec![0usize; self.n];
        let mut visited = vec![false; self.n];
        for rep in 0..self.n {
            if *ck_get(&visited, rep, "alt_vis_rep")? {
                continue;
            }
            let mut fib = Vec::new();
            for y in rep..self.n {
                if self.same(rep, y)? {
                    *ck_get_mut(&mut visited, y, "alt_mark_y")? = true;
                    fib.push(y);
                }
            }
            // Distinct values in first-appearance order, with exact cached multiplicities.
            let mut vals: Vec<i128> = Vec::new();
            let mut weights: BTreeMap<i128, usize> = BTreeMap::new();
            for &y in &fib {
                let v = *ck_get(readout, y, "alt_val_y")?;
                if let Some(w) = weights.get_mut(&v) {
                    *w = ck_add_usize(*w, 1, "alt_w_inc")?;
                } else {
                    vals.push(v);
                    weights.insert(v, 1);
                }
            }
            // Mirror Lean's `sortByDesc` (right-fold insertion sort by strict `w u < w v`).
            let mut sorted: Vec<(i128, usize)> = Vec::with_capacity(vals.len());
            for &v in vals.iter().rev() {
                let wv = *weights.get(&v).ok_or(Refused::InvalidModel {
                    reason: "alt_weight_missing",
                })?;
                let mut pos = sorted.len();
                for idx in 0..sorted.len() {
                    let &(_, wu) = ck_get(&sorted, idx, "alt_sort_u")?;
                    if wu < wv {
                        pos = idx;
                        break;
                    }
                }
                sorted.insert(pos, (v, wv));
            }
            let mut bit_of: BTreeMap<i128, usize> = BTreeMap::new();
            for (idx, &(v, _)) in sorted.iter().enumerate() {
                bit_of.insert(v, idx % 2);
            }
            for &y in &fib {
                let ay = *ck_get(readout, y, "alt_ay")?;
                let bit = *bit_of.get(&ay).ok_or(Refused::InvalidModel {
                    reason: "alt_ay_not_in_sorted",
                })?;
                *ck_get_mut(&mut out, y, "alt_out_y")? = bit;
            }
        }
        Ok(out)
    }

    /// Constructive first-conflict indicator channel (`1` on first conflicting `x`, `0` elsewhere).
    pub fn first_conflict_indicator(&self, readout: &[i128]) -> Result<Option<Vec<usize>>, Refused> {
        self.validate()?;
        if self.r < 2 {
            return Err(Refused::InvalidModel {
                reason: "indicator_requires_r_ge_2",
            });
        }
        if readout.len() != self.n {
            return Err(Refused::InvalidModel {
                reason: "ind_readout_len",
            });
        }
        for x in 0..self.n {
            let ax = *ck_get(readout, x, "ind_ax")?;
            for y in 0..self.n {
                let ay = *ck_get(readout, y, "ind_ay")?;
                if self.same(x, y)? && ax != ay {
                    let mut q = vec![0usize; self.n];
                    *ck_get_mut(&mut q, x, "ind_set_x")? = 1;
                    return Ok(Some(q));
                }
            }
        }
        Ok(None)
    }
}

/// Exact bounded binary transcript optimum `B(d) = min {b : d <= 2^b}`.
pub fn min_bits(d: usize) -> Result<usize, Refused> {
    let mut b = 0usize;
    let mut cap = 1usize;
    while cap < d {
        b = ck_add_usize(b, 1, "min_bits_b")?;
        cap = ck_mul_usize(cap, 2, "min_bits_cap")?;
    }
    Ok(b)
}

/// Step-by-step trace of running `alternating_bit_channel` for `steps` rounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlternatingTrace {
    pub initial_residue: usize,
    pub initial_max_values: usize,
    pub min_bits_bound: usize,
    pub residues: Vec<usize>,
    pub max_values: Vec<usize>,
    pub every_step_halved_residue: bool,
    pub every_step_halved_values: bool,
    pub terminal_recoverable: bool,
}

pub fn run_alternating_schedule(
    init: &FamTable,
    readout: &[i128],
    steps: usize,
) -> Result<AlternatingTrace, Refused> {
    init.validate()?;
    let initial_residue = init.residue_count(readout)?;
    let initial_max_values = init.max_fibre_values(readout)?;
    let min_bits_bound = min_bits(initial_max_values)?;

    let mut cur = init.clone();
    let mut residues = vec![initial_residue];
    let mut max_values = vec![initial_max_values];
    let mut every_step_halved_residue = true;
    let mut every_step_halved_values = true;

    for _ in 0..steps {
        let prev_r = cur.residue_count(readout)?;
        let prev_d = cur.max_fibre_values(readout)?;
        let q = cur.alternating_bit_channel(readout)?;
        cur = cur.append(q)?;
        let next_r = cur.residue_count(readout)?;
        let next_d = cur.max_fibre_values(readout)?;
        if ck_mul_usize(2, next_r, "trace_2r")? > prev_r {
            every_step_halved_residue = false;
        }
        if ck_mul_usize(2, next_d, "trace_2d")? > ck_add_usize(prev_d, 1, "trace_d1")? {
            every_step_halved_values = false;
        }
        residues.push(next_r);
        max_values.push(next_d);
    }

    let terminal_recoverable = cur.is_recoverable(readout)?;
    Ok(AlternatingTrace {
        initial_residue,
        initial_max_values,
        min_bits_bound,
        residues,
        max_values,
        every_step_halved_residue,
        every_step_halved_values,
        terminal_recoverable,
    })
}

/// Replay summary of the `(4, 4, 4, 4, 1, 1, 1, 1)` multiplicity countercheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mult20Audit {
    pub initial_residue: usize,
    pub naive_heavy_light_residue: usize,
    pub alternating_step1_residue: usize,
    pub alternating_trace: AlternatingTrace,
}

pub fn audit_mult20_countercheck() -> Result<Mult20Audit, Refused> {
    let readout: Vec<i128> = vec![
        0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 5, 6, 7,
    ];
    let init = FamTable::empty(20, 2)?;
    let initial_residue = init.residue_count(&readout)?;
    let naive_bit: Vec<usize> = readout.iter().map(|&v| if v < 4 { 0 } else { 1 }).collect();
    let naive_fam = init.append(naive_bit)?;
    let naive_heavy_light_residue = naive_fam.residue_count(&readout)?;

    let alternating_trace = run_alternating_schedule(&init, &readout, 3)?;
    let alternating_step1_residue = *ck_get(&alternating_trace.residues, 1, "mult20_step1")?;
    Ok(Mult20Audit {
        initial_residue,
        naive_heavy_light_residue,
        alternating_step1_residue,
        alternating_trace,
    })
}

// ============================================================================
// 2. Regime B & Regime C (DER-15021): Sample Coverage vs Drift Stalls
// ============================================================================

/// Sampled `Option<i128>` decoder on fixed population `q` and readout `a`.
pub fn sample_decode(
    q: &[usize],
    readout: &[i128],
    samples: &[usize],
    report_key: usize,
) -> Result<Option<i128>, Refused> {
    if q.len() != readout.len() {
        return Err(Refused::InvalidModel {
            reason: "sample_decode_len_mismatch",
        });
    }
    for &y in samples {
        if *ck_get(q, y, "sample_idx_out_of_range")? == report_key {
            return Ok(Some(*ck_get(readout, y, "sample_readout_y")?));
        }
    }
    Ok(None)
}

/// Number of population records whose fibre has not been visited by `samples`.
pub fn unvisited_record_count(q: &[usize], samples: &[usize]) -> Result<usize, Refused> {
    let mut visited_keys = BTreeSet::new();
    for &y in samples {
        visited_keys.insert(*ck_get(q, y, "unvis_sample_y")?);
    }
    let mut count = 0usize;
    for &k in q {
        if !visited_keys.contains(&k) {
            count = ck_add_usize(count, 1, "unvis_inc")?;
        }
    }
    Ok(count)
}

/// Exact worst-case distinct-draw sharpness witness mirroring
/// `ResidueRefinement.distinct_draws_worst_case_sharp` (`2 * w_min <= n`) and
/// `ResidueRefinement.distinct_draws_single_fibre_sharp` (`w_min == n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DistinctDrawsSharpnessWitness {
    pub n: usize,
    pub w_min: usize,
    pub q: Vec<usize>,
    pub samples: Vec<usize>,
    pub draw_count: usize,
    pub unvisited_count: usize,
    pub min_fibre_size: usize,
    pub every_fibre_ge_w_min: bool,
}

/// Construct and verify a finite report table `q` whose EVERY non-empty fibre has
/// size at least `w_min` (`0 < w_min <= n`) together with `n - w_min` pairwise
/// distinct draws leaving an entire fibre of size `w_min` unvisited.
///
/// Refuses infeasible intermediate parameters (`w_min < n` with `2 * w_min > n`,
/// such as `(n = 3, w_min = 2)`), where no two-or-more-fibre partition of `n`
/// elements can give every fibre size `>= w_min`.
pub fn audit_distinct_draws_sharpness(
    n: usize,
    w_min: usize,
) -> Result<DistinctDrawsSharpnessWitness, Refused> {
    if n > MAX_RECORDS {
        return Err(Refused::DomainBound {
            param: "n",
            given: n,
            max: MAX_RECORDS,
        });
    }
    if w_min == 0 {
        return Err(Refused::InvalidModel {
            reason: "min_fibre_size_zero",
        });
    }
    if w_min > n {
        return Err(Refused::InvalidModel {
            reason: "min_fibre_size_exceeds_n",
        });
    }
    let draw_count = ck_sub_usize(n, w_min, "sharp_draw_count")?;
    let (q, samples) = if w_min == n {
        // Single-fibre sharp regime: 0 draws leave all n = w_min records unvisited.
        (vec![0usize; n], Vec::new())
    } else {
        let two_w = ck_mul_usize(2, w_min, "sharp_two_w")?;
        if two_w > n {
            return Err(Refused::InvalidModel {
                reason: "infeasible_min_fibre_size",
            });
        }
        // Two-fibre sharp regime: fibre 0 has size w_min, fibre 1 has size n - w_min >= w_min.
        let mut q = Vec::with_capacity(n);
        for i in 0..n {
            q.push(if i < w_min { 0 } else { 1 });
        }
        let samples: Vec<usize> = (w_min..n).collect();
        (q, samples)
    };
    let mut fibre_sizes: BTreeMap<usize, usize> = BTreeMap::new();
    for &sym in &q {
        let entry = fibre_sizes.entry(sym).or_insert(0);
        *entry = ck_add_usize(*entry, 1, "sharp_fibre_sz")?;
    }
    let min_fibre_size = fibre_sizes
        .values()
        .copied()
        .min()
        .ok_or(Refused::InvalidModel {
            reason: "sharp_no_fibres",
        })?;
    let every_fibre_ge_w_min = min_fibre_size >= w_min;
    let unvisited_count = unvisited_record_count(&q, &samples)?;
    Ok(DistinctDrawsSharpnessWitness {
        n,
        w_min,
        q,
        samples,
        draw_count,
        unvisited_count,
        min_fibre_size,
        every_fibre_ge_w_min,
    })
}

/// Exact binomial coefficient `C(n, k)` in arbitrary-precision `BigInt`.
pub fn binomial_bigint(n: usize, k: usize) -> Result<BigInt, Refused> {
    if n > MAX_BINOM_N {
        return Err(Refused::DomainBound {
            param: "binom_n",
            given: n,
            max: MAX_BINOM_N,
        });
    }
    if k > n {
        return Ok(BigInt::zero());
    }
    let m = k.min(ck_sub_usize(n, k, "binom_sym")?);
    let mut num = BigInt::one();
    let mut den = BigInt::one();
    for i in 0..m {
        let factor = ck_sub_usize(n, i, "binom_num_factor")?;
        num *= BigInt::from(factor);
        den *= BigInt::from(ck_add_usize(i, 1, "binom_den_factor")?);
    }
    Ok(num / den)
}

/// Exact probabilistic miss measures on positive rational fibre masses `ps` after `draws` i.i.d. draws.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProbabilisticCoverageAudit {
    pub p_min: BigRational,
    pub fibre_count: usize,
    pub draws: usize,
    pub max_named_fibre_miss: BigRational,
    pub expected_missing_mass: BigRational,
    pub all_fibre_union_miss: BigRational,
    pub single_fibre_inv_bound: BigRational,
    pub all_fibre_scaled_bound: BigRational,
    pub all_bounds_hold: bool,
}

pub fn audit_probabilistic_coverage(
    ps: &[BigRational],
    draws: usize,
) -> Result<ProbabilisticCoverageAudit, Refused> {
    if ps.is_empty() {
        return Err(Refused::InvalidModel {
            reason: "empty_fibre_distribution",
        });
    }
    if draws > MAX_SAMPLE_DRAWS {
        return Err(Refused::DomainBound {
            param: "draws",
            given: draws,
            max: MAX_SAMPLE_DRAWS,
        });
    }
    let one = BigRational::one();
    let zero = BigRational::zero();
    let mut sum_p = BigRational::zero();
    let mut p_min = ck_get(ps, 0, "ps_first")?.clone();
    for p in ps {
        if *p <= zero || *p > one {
            return Err(Refused::InvalidModel {
                reason: "fibre_mass_out_of_unit_open_closed",
            });
        }
        if *p < p_min {
            p_min = p.clone();
        }
        sum_p += p;
    }
    if sum_p != one {
        return Err(Refused::InvalidModel {
            reason: "fibre_masses_do_not_sum_to_one",
        });
    }

    let mut max_named = BigRational::zero();
    let mut expected_missing = BigRational::zero();
    let mut union_sum = BigRational::zero();
    for p in ps {
        let miss = rat_pow(&(one.clone() - p), draws)?;
        if miss > max_named {
            max_named = miss.clone();
        }
        expected_missing += p * &miss;
        union_sum += miss;
    }
    let all_fibre_union_miss = rat_min(&one, &union_sum);

    let denom = one.clone() + rat_from_usize(draws) * &p_min;
    let single_fibre_inv_bound = rat_div_checked(&one, &denom, "cov_single_bound")?;
    let scaled_raw = rat_div_checked(&rat_from_usize(ps.len()), &denom, "cov_scaled_bound")?;
    let all_fibre_scaled_bound = rat_min(&one, &scaled_raw);

    let worst_pmin_pow = rat_pow(&(one - &p_min), draws)?;
    let all_bounds_hold = max_named <= worst_pmin_pow
        && worst_pmin_pow <= single_fibre_inv_bound
        && expected_missing <= worst_pmin_pow
        && all_fibre_union_miss <= all_fibre_scaled_bound;

    Ok(ProbabilisticCoverageAudit {
        p_min,
        fibre_count: ps.len(),
        draws,
        max_named_fibre_miss: max_named,
        expected_missing_mass: expected_missing,
        all_fibre_union_miss,
        single_fibre_inv_bound,
        all_fibre_scaled_bound,
        all_bounds_hold,
    })
}

/// Check the exact without-replacement binomial domination
/// `C(n - w, draws) / C(n, draws) <= (1 - w / n)^draws` across `0 <= w <= n` and `0 <= draws <= n`.
pub fn verify_without_replacement_grid(max_n: usize) -> Result<usize, Refused> {
    if max_n == 0 || max_n > MAX_BINOM_N {
        return Err(Refused::DomainBound {
            param: "max_n",
            given: max_n,
            max: MAX_BINOM_N,
        });
    }
    let mut checked = 0usize;
    for n in 1..=max_n {
        let n_rat = rat_from_usize(n);
        for w in 0..=n {
            let rem = ck_sub_usize(n, w, "wr_rem")?;
            let one_minus = BigRational::one() - rat_div_checked(&rat_from_usize(w), &n_rat, "wr_p")?;
            for draws in 0..=n {
                let c_rem = binomial_bigint(rem, draws)?;
                let c_all = binomial_bigint(n, draws)?;
                let wr_ratio = rat_div_checked(
                    &BigRational::from_integer(c_rem),
                    &BigRational::from_integer(c_all),
                    "wr_ratio",
                )?;
                let iid_pow = rat_pow(&one_minus, draws)?;
                if wr_ratio > iid_pow {
                    return Err(Refused::InvalidModel {
                        reason: "without_replacement_violated",
                    });
                }
                checked = ck_add_usize(checked, 1, "wr_checked_inc")?;
            }
        }
    }
    Ok(checked)
}

/// Exact Regime C drift return family check: constant report with `a(i) = a0 + i * delta` (`delta != 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftFamilyAudit {
    pub n: usize,
    pub residue: usize,
    pub expected_quadratic: usize,
    pub normalized_residue: Option<BigRational>,
    pub ge_half_when_n_ge_2: bool,
}

pub fn audit_drift_return_family(n: usize, a0: i128, delta: i128) -> Result<DriftFamilyAudit, Refused> {
    if delta == 0 {
        return Err(Refused::InvalidModel {
            reason: "drift_delta_zero",
        });
    }
    let fam = FamTable::empty(n, 2)?.append(vec![0usize; n])?;
    let mut readout = Vec::with_capacity(n);
    for i in 0..n {
        let i_128 = i128::try_from(i).map_err(|_| Refused::Overflow { op: "drift_i_128" })?;
        let term = ck_mul_i128(i_128, delta, "drift_mul")?;
        readout.push(ck_add_i128(a0, term, "drift_add")?);
    }
    let residue = fam.residue_count(&readout)?;
    let expected_quadratic = if n == 0 {
        0
    } else {
        ck_mul_usize(n, ck_sub_usize(n, 1, "drift_n_sub_1")?, "drift_n_n1")?
    };
    let (normalized_residue, ge_half_when_n_ge_2) = if n == 0 {
        (None, true)
    } else {
        let n_sq = ck_mul_usize(n, n, "drift_n_sq")?;
        let ratio = rat_div_checked(&rat_from_usize(residue), &rat_from_usize(n_sq), "drift_ratio")?;
        let half = rat_from_i128(1, 2)?;
        let ok = n < 2 || ratio >= half;
        (Some(ratio), ok)
    };
    Ok(DriftFamilyAudit {
        n,
        residue,
        expected_quadratic,
        normalized_residue,
        ge_half_when_n_ge_2,
    })
}

// ============================================================================
// 3. Exploratory H_participation (DER-15022): Finite Continuation Recovery
// ============================================================================

/// Purely finite operational continuation presentation (`OWE-11004` stays open;
/// no interpretive or phenomenal claims).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuationTable {
    pub transmitted: Vec<usize>,
    pub allowed: Vec<Vec<bool>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuationRecoveryAudit {
    pub descends_through_transmitted: bool,
    pub min_supplementary_states: usize,
    pub min_supplementary_bits: usize,
    pub minimal_channel: Vec<usize>,
    pub minimal_channel_recovers: bool,
}

impl ContinuationTable {
    pub fn validate(&self) -> Result<(), Refused> {
        if self.transmitted.len() != self.allowed.len() {
            return Err(Refused::InvalidModel {
                reason: "continuation_len_mismatch",
            });
        }
        if self.transmitted.len() > MAX_RECORDS {
            return Err(Refused::DomainBound {
                param: "continuation_n",
                given: self.transmitted.len(),
                max: MAX_RECORDS,
            });
        }
        if let Some(first) = self.allowed.first() {
            let k = first.len();
            for row in &self.allowed {
                if row.len() != k {
                    return Err(Refused::InvalidModel {
                        reason: "continuation_profile_width_mismatch",
                    });
                }
            }
        }
        Ok(())
    }

    pub fn recovers_with_channel(&self, supp: &[usize]) -> Result<bool, Refused> {
        self.validate()?;
        if supp.len() != self.transmitted.len() {
            return Err(Refused::InvalidModel {
                reason: "supp_len_mismatch",
            });
        }
        let n = self.transmitted.len();
        for x in 0..n {
            let tx = *ck_get(&self.transmitted, x, "cont_tx")?;
            let sx = *ck_get(supp, x, "cont_sx")?;
            let ax = ck_get(&self.allowed, x, "cont_ax")?;
            for y in 0..n {
                let ty = *ck_get(&self.transmitted, y, "cont_ty")?;
                let sy = *ck_get(supp, y, "cont_sy")?;
                let ay = ck_get(&self.allowed, y, "cont_ay")?;
                if tx == ty && sx == sy && ax != ay {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Construct the minimal supplementary channel assigning per-fibre distinct continuation
    /// profiles indices `0 .. d_rho - 1`, achieving exact minimum cardinality `max_rho d_rho`.
    pub fn audit_minimal_recovery(&self) -> Result<ContinuationRecoveryAudit, Refused> {
        self.validate()?;
        let n = self.transmitted.len();
        let mut fibre_profiles: BTreeMap<usize, Vec<Vec<bool>>> = BTreeMap::new();
        let mut minimal_channel = vec![0usize; n];
        for x in 0..n {
            let tx = *ck_get(&self.transmitted, x, "cont_min_tx")?;
            let ax = ck_get(&self.allowed, x, "cont_min_ax")?;
            let entry = fibre_profiles.entry(tx).or_default();
            let code = match entry.iter().position(|p| p == ax) {
                Some(idx) => idx,
                None => {
                    let idx = entry.len();
                    entry.push(ax.clone());
                    idx
                }
            };
            *ck_get_mut(&mut minimal_channel, x, "cont_min_set")? = code;
        }
        let min_supplementary_states = fibre_profiles
            .values()
            .map(Vec::len)
            .max()
            .unwrap_or(0);
        let descends_through_transmitted = min_supplementary_states <= 1;
        let min_supplementary_bits = min_bits(min_supplementary_states)?;
        let minimal_channel_recovers = self.recovers_with_channel(&minimal_channel)?;
        Ok(ContinuationRecoveryAudit {
            descends_through_transmitted,
            min_supplementary_states,
            min_supplementary_bits,
            minimal_channel,
            minimal_channel_recovers,
        })
    }
}

/// Compare two rational values cleanly, verifying mathematical order (`Ordering`).
pub fn compare_rationals(a: &BigRational, b: &BigRational) -> Ordering {
    a.cmp(b)
}
