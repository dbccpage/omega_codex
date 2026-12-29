//! DER-126 (L57-PREFIX-THREADS-TWIN-QUOTIENT-ORBIT-PERIODICITY) and DER-168
//! (FINITE-COMPUTATION-ORBIT-PERIODICITY-CENSUS).
//!
//! Lean module mirrored on finite instances: `fm/lean/Math/WitnessedDifference/PrefixThreads.lean`
//! (`entry_stable`, `toSeq_ofSeq`, `eventual_agrees`, `eventual_not_compatible`,
//! `restrictEven_eq`, `shift_not_local`, `shift_not_local_list`,
//! `shift_local_on_three_prefix`, `bond_stepStage`, `toSeq_stepThread`, `stepThread_comp`,
//! `twinLo_below/at/above`, `twinHi_below/at/above`, `twins_distinct_and_related`,
//! `twin_collapse_cylinders_disjoint` (the cylinder clauses), `dval_twin_diff`,
//! `twin_fixture_binary`, `dval_fixture_binary`, `orbit_lt`, `orbit_add_periodic`,
//! `orbit_eventually_periodic`, `cyc_maps`, `cyc_orbit`, `cycle_period_sum_ge`,
//! `cycle_period_sum_eq`, `cycle_fixture_four`, `orbit_succ`, `succ_orbit_not_periodic`).
//!
//! Legacy source and what is ported. The census (DER-168) is ported from this repository's
//! `scripts/check_orbit_periodicity_census.py` (`census_a`, `census_b`, `period_by_visit_map`,
//! `period_by_scan`, `realised_tape`, `tape_repeats`, `admissible_pairs`, with its `OPS`
//! tables and `EXPECTED` tallies). That script records its own source as 19L57G1@217130a
//! `research/coherent_process_limits/limits.py` and
//! `research/represented_execution/evidence/process.json`; the local 19L57G1 checkout is at
//! 45bb098 and was not read. The thread and twin kernels are new, written from the Lean.
//!
//! Carrier difference: a Lean `Thread c` is an infinite compatible family; here a thread is
//! handled through its sequence `Nat → Fin c` (the Lean bijection `toSeq`/`ofSeq`) and
//! inspected on finite prefixes only. `TwinRel` is the generated equivalence; the kernel
//! exhibits the generating pairs and does not decide the closure.
//!
//! Bound refuted by the census (as in the DAG entry): task = find a repetition in the orbit
//! of `x` under `g`; comparison class = every `g` on `[0, n)`, every `x < n`, all admissible
//! index pairs `(i, k)`; cost measure = `i + k`. The claim `i + k ≤ n - 1` fails for the
//! `n`-cycle. A pass says nothing for carriers above 5 points. A mirror, not a proof.

/// `prefixOf s n`: the stage of length `n`.
pub fn prefix_of(s: &dyn Fn(usize) -> usize, n: usize) -> Vec<usize> {
    (0..n).map(s).collect()
}

/// `bond n w`: drop the last entry of a stage of length `n + 1`.
pub fn bond(w: &[usize]) -> Vec<usize> {
    w[..w.len() - 1].to_vec()
}

/// `eventualFam n`: constant `1` at stage 1, constant `0` elsewhere.
pub fn eventual_fam(n: usize) -> Vec<usize> {
    vec![usize::from(n == 1); n]
}

/// `twinLo c p w a` as a sequence.
pub fn twin_lo(c: usize, p: usize, w: &dyn Fn(usize) -> usize, a: usize, i: usize) -> usize {
    match i.cmp(&p) {
        std::cmp::Ordering::Less => w(i),
        std::cmp::Ordering::Equal => a,
        std::cmp::Ordering::Greater => c - 1,
    }
}

/// `twinHi c p w a` as a sequence.
pub fn twin_hi(p: usize, w: &dyn Fn(usize) -> usize, a: usize, i: usize) -> usize {
    match i.cmp(&p) {
        std::cmp::Ordering::Less => w(i),
        std::cmp::Ordering::Equal => a + 1,
        std::cmp::Ordering::Greater => 0,
    }
}

/// `dval c s m`: the base-`c` value of the first `m` digits.
pub fn dval(c: u128, s: &dyn Fn(usize) -> usize, m: usize) -> u128 {
    (0..m).fold(0, |acc, i| c * acc + s(i) as u128)
}

/// `orbit g x`: `length` entries `x, g x, g (g x), ...`.
pub fn orbit_states(g: &[usize], x: usize, length: usize) -> Vec<usize> {
    let mut out = vec![x];
    while out.len() < length {
        out.push(g[*out.last().unwrap()]);
    }
    out
}

/// `(preperiod, period)` by first repeat, with a first-visit table.
pub fn period_by_visit_map(g: &[usize], x: usize) -> (usize, usize) {
    let mut first = vec![None; g.len()];
    let (mut s, mut t) = (x, 0);
    while first[s].is_none() {
        first[s] = Some(t);
        s = g[s];
        t += 1;
    }
    let f = first[s].unwrap();
    (f, t - f)
}

/// `(preperiod, period)`: least `i`, then least `k ≥ 1`, with `state(i) = state(i + k)`.
pub fn period_by_scan(g: &[usize], x: usize) -> Option<(usize, usize)> {
    let n = g.len();
    let st = orbit_states(g, x, 2 * n + 2);
    (0..=n).find_map(|i| (1..=n).find(|&k| st[i] == st[i + k]).map(|k| (i, k)))
}

/// `cyc n`: the `n`-cycle.
pub fn cycle_map(n: usize) -> Vec<usize> {
    (0..n).map(|y| if y + 1 == n { 0 } else { y + 1 }).collect()
}

/// The chain `y ↦ min (y + 1) (n - 1)`.
pub fn chain_map(n: usize) -> Vec<usize> {
    (0..n).map(|y| (y + 1).min(n - 1)).collect()
}

/// Operation tables of the recorded 3-datum setting (census A), in sorted order.
pub const OPS: [[usize; 3]; 3] = [[0, 0, 0], [1, 2, 0], [1, 2, 2]];

/// Fuel of census A.
pub const FUEL: usize = 12;

/// `g x = ops[choice x] x` where an operation is enabled, else `x` (halt = stay).
pub fn function_table(choice: &[Option<usize>]) -> Vec<usize> {
    choice.iter().enumerate().map(|(x, c)| c.map_or(x, |c| OPS[c][x])).collect()
}

/// The realised tape of a run: fire the enabled operation, halt where none is enabled.
pub fn realised_tape(choice: &[Option<usize>], start: usize, fuel: usize) -> Vec<usize> {
    let mut tape = vec![start];
    let mut x = start;
    for _ in 0..fuel {
        let Some(c) = choice[x] else { break };
        x = OPS[c][x];
        tape.push(x);
    }
    tape
}

/// `tape[j] = tape[j - period]` for every `j ≥ pre + period` inside the tape.
pub fn tape_repeats(tape: &[usize], pre: usize, period: usize) -> bool {
    (pre + period..tape.len()).all(|j| tape[j] == tape[j - period])
}

/// Tallies of census A.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CensusA {
    pub runs: usize,
    pub largest_preperiod: usize,
    pub largest_period: usize,
    pub largest_sum: usize,
    pub tape_repeat_failures: usize,
    pub tape_checked_runs: usize,
    pub tape_empty_runs: usize,
    pub sum_exceeds_carrier: usize,
    pub disagreements: usize,
}

/// Census A: the 64 programs on the recorded setting from each of 3 starts.
pub fn census_a() -> CensusA {
    let mut c = CensusA::default();
    for code in 0..64usize {
        let choice: Vec<Option<usize>> = (0..3).map(|x| (code / 4usize.pow(x) % 4).checked_sub(1)).collect();
        let g = function_table(&choice);
        for start in 0..3 {
            c.runs += 1;
            let (pre, per) = period_by_visit_map(&g, start);
            if period_by_scan(&g, start) != Some((pre, per)) {
                c.disagreements += 1;
            }
            if pre + per > 3 {
                c.sum_exceeds_carrier += 1;
            }
            let tape = realised_tape(&choice, start, FUEL);
            if tape.len() > pre + per {
                c.tape_checked_runs += 1;
            } else {
                c.tape_empty_runs += 1;
            }
            if !tape_repeats(&tape, pre, per) {
                c.tape_repeat_failures += 1;
            }
            c.largest_preperiod = c.largest_preperiod.max(pre);
            c.largest_period = c.largest_period.max(per);
            c.largest_sum = c.largest_sum.max(pre + per);
        }
    }
    c
}

/// Census B at one carrier size: `(runs, largest sum, largest preperiod, largest period,
/// disagreements, runs with sum above n)`.
pub fn census_b(n: usize) -> (usize, usize, usize, usize, usize, usize) {
    let (mut runs, mut best, mut bestpre, mut bestper, mut disagree, mut over) = (0, 0, 0, 0, 0, 0);
    for code in 0..n.pow(n as u32) {
        let g: Vec<usize> = (0..n).map(|x| code / n.pow(x as u32) % n).collect();
        for x in 0..n {
            runs += 1;
            let (pre, per) = period_by_visit_map(&g, x);
            if period_by_scan(&g, x) != Some((pre, per)) {
                disagree += 1;
            }
            if pre + per > n {
                over += 1;
            }
            best = best.max(pre + per);
            bestpre = bestpre.max(pre);
            bestper = bestper.max(per);
        }
    }
    (runs, best, bestpre, bestper, disagree, over)
}

/// All `(i, k)` with `i, k ≤ 2n`, `k ≥ 1`, and `orbit (i + k + t) = orbit (i + t)` for
/// every `t < 3n`.
pub fn admissible_pairs(g: &[usize], x: usize) -> Vec<(usize, usize)> {
    let n = g.len();
    let st = orbit_states(g, x, 7 * n + 1);
    (0..=2 * n)
        .flat_map(|i| (1..=2 * n).map(move |k| (i, k)))
        .filter(|&(i, k)| (0..3 * n).all(|t| st[i + k + t] == st[i + t]))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_are_sequences_and_entries_are_stable() {
        let s = |i: usize| (i * i + 1) % 3;
        for n in 0..8 {
            // bond of the next stage is this stage (the Thread condition for ofSeq s)
            assert_eq!(bond(&prefix_of(&s, n + 1)), prefix_of(&s, n));
            for m in n..10 {
                // entry_stable
                assert_eq!(prefix_of(&s, m)[..n], prefix_of(&s, n)[..]);
            }
            // restrictEven_eq: the even stages carry the same sequence
            assert_eq!(prefix_of(&s, 2 * n), (0..2 * n).map(s).collect::<Vec<_>>());
        }
        // eventual_agrees / eventual_not_compatible: compatible from stage 2 on, not at 1.
        for n in 2..12 {
            assert_eq!(bond(&eventual_fam(n + 1)), eventual_fam(n));
        }
        assert_ne!(bond(&eventual_fam(2)), eventual_fam(1));
    }

    #[test]
    fn shift_is_not_local_on_two_prefixes_but_is_on_three() {
        let seq_a = |i: usize| usize::from(i == 1);
        let seq_b = |i: usize| usize::from(i == 1 || i == 2);
        let shift_prefix = |s: &dyn Fn(usize) -> usize| vec![s(1), s(2)];
        // Same stage-2 prefix, different shifted prefix: no function of the 2-prefix works.
        assert_eq!(prefix_of(&seq_a, 2), prefix_of(&seq_b, 2));
        assert_ne!(shift_prefix(&seq_a), shift_prefix(&seq_b));
        // On binary 3-prefixes the shifted 2-prefix is a function of the prefix.
        for code in 0..16usize {
            let s = |i: usize| code >> i & 1;
            assert_eq!(shift_prefix(&s), prefix_of(&s, 3)[1..].to_vec());
        }
    }

    #[test]
    fn stepwise_maps_commute_with_bond_and_compose() {
        let s = |i: usize| (2 * i + 1) % 3;
        let f = |a: usize| (a + 1) % 3;
        let g = |a: usize| (2 * a) % 3;
        for n in 0..7 {
            let w = prefix_of(&s, n + 1);
            let stepped: Vec<usize> = w.iter().map(|&a| f(a)).collect();
            // bond_stepStage
            assert_eq!(bond(&stepped), bond(&w).iter().map(|&a| f(a)).collect::<Vec<_>>());
            // stepThread_comp
            let gf: Vec<usize> = stepped.iter().map(|&a| g(a)).collect();
            assert_eq!(gf, w.iter().map(|&a| g(f(a))).collect::<Vec<_>>());
        }
    }

    #[test]
    fn twins_agree_below_differ_at_and_differ_by_one_in_value() {
        // twin_fixture_binary and dval_fixture_binary: c = 2, p = 0, a = 0.
        let w0 = |_: usize| 0usize;
        let lo = |i: usize| twin_lo(2, 0, &w0, 0, i);
        let hi = |i: usize| twin_hi(0, &w0, 0, i);
        assert_eq!((lo(0), lo(1), lo(2)), (0, 1, 1));
        assert_eq!((hi(0), hi(2)), (1, 0));
        assert_eq!((dval(2, &lo, 3), dval(2, &hi, 3)), (3, 4));
        // General: bases 2..5, positions 0..4, every admissible digit a.
        for c in 2..=5usize {
            let w = |i: usize| (i * 7 + 3) % c;
            for p in 0..5 {
                for a in 0..c - 1 {
                    let lo = |i: usize| twin_lo(c, p, &w, a, i);
                    let hi = |i: usize| twin_hi(p, &w, a, i);
                    assert!((0..p).all(|i| lo(i) == w(i) && hi(i) == w(i)));
                    assert_eq!((lo(p), hi(p)), (a, a + 1));
                    assert!((p + 1..p + 6).all(|i| lo(i) == c - 1 && hi(i) == 0));
                    // twin_collapse_cylinders_disjoint: the (p + 1)-prefixes differ.
                    assert_ne!(prefix_of(&lo, p + 1), prefix_of(&hi, p + 1));
                    assert_eq!(prefix_of(&lo, p), prefix_of(&hi, p));
                    for k in 0..6 {
                        // dval_twin_diff
                        assert_eq!(dval(c as u128, &hi, p + 1 + k), dval(c as u128, &lo, p + 1 + k) + 1);
                    }
                }
            }
        }
    }

    #[test]
    fn census_a_matches_the_recorded_tallies() {
        assert_eq!(
            census_a(),
            CensusA {
                runs: 192,
                largest_preperiod: 2,
                largest_period: 3,
                largest_sum: 3,
                tape_repeat_failures: 0,
                tape_checked_runs: 104,
                tape_empty_runs: 88,
                sum_exceeds_carrier: 0,
                disagreements: 0,
            }
        );
        // Valid control: operation 1 everywhere gives 0, 1, 2, 0, ...
        let choice = [Some(1), Some(1), Some(1)];
        let g = function_table(&choice);
        assert_eq!(period_by_visit_map(&g, 0), (0, 3));
        let tape = realised_tape(&choice, 0, FUEL);
        assert_eq!(tape, (0..=FUEL).map(|t| t % 3).collect::<Vec<_>>());
        // Negative: a claimed period of 1 on that run is refused by the tape check.
        assert!(tape_repeats(&tape, 0, 3) && !tape_repeats(&tape, 0, 1));
    }

    #[test]
    fn census_b_matches_the_recorded_tallies() {
        let expected_runs = [1, 8, 81, 1024, 15625];
        let mut total = 0;
        for n in 1..=5 {
            let (runs, best, bestpre, bestper, disagree, over) = census_b(n);
            assert_eq!(runs, expected_runs[n - 1]);
            assert_eq!((best, disagree, over), (n, 0, 0));
            if n == 5 {
                assert_eq!((bestpre, bestper), (4, 5));
            }
            total += runs;
            // attained by the n-cycle (sum) and the chain (preperiod)
            assert_eq!(period_by_visit_map(&cycle_map(n), 0), (0, n));
            assert_eq!(period_by_visit_map(&chain_map(n), 0), (n - 1, 1));
        }
        assert_eq!(total + 192, 16931);
    }

    #[test]
    fn cycle_fixture_and_the_refuted_smaller_bound() {
        // cycle_fixture_four
        assert_eq!(orbit_states(&cycle_map(4), 0, 8), (0..8).map(|t| t % 4).collect::<Vec<_>>());
        for n in 1..=5 {
            // cyc_orbit
            assert_eq!(orbit_states(&cycle_map(n), 0, n), (0..n).collect::<Vec<_>>());
            // cycle_period_sum_ge / cycle_period_sum_eq on the window
            let pairs = admissible_pairs(&cycle_map(n), 0);
            assert!(pairs.contains(&(0, n)));
            assert_eq!(pairs.iter().map(|&(i, k)| i + k).min(), Some(n));
        }
        // orbit_succ / succ_orbit_not_periodic on a window: the successor orbit on a long
        // chain has no repeat before the chain ends.
        let chain = chain_map(60);
        let st = orbit_states(&chain, 0, 60);
        assert_eq!(st, (0..60).collect::<Vec<_>>());
    }
}
