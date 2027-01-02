//! Compare the peel search with truth tables and exhaustive search, not with itself.
//!
//! The oracle side (`t_perm`, `row_perm`, `null_on`, `rank`, `kernel_basis`, the truth
//! tables) is written here from the monomials and shares no code with the solver.
//! - Fibre criterion: degree at most two on every coset of `K` exactly when the
//!   third-difference form is zero on `K`; every cubic part on 4 and 5 variables, every
//!   subspace of dimension at least 3, against Moebius transforms of truth tables.
//! - Search: against all families of `k` forms for `k` = 1, 2, 3 on 6 to 8 variables,
//!   instances with and without a map.
//! - Named instances, 64-variable instances, budget refusal, replay refusals.
//!
//! Finite checks are evidence for the cases run. The statement for all sizes is the
//! Lean module named in the solver header; the candidate count stays open there.

use omega_solvers::solver_f2_cubic_fibre_peel::{
    branch_bound, CubicFibreError, CubicFibreOutcome, CubicFibreProblem, NoMapScope,
};
use omega_types::authority::AuthorityEffect;
use std::collections::BTreeSet;

type Mono = (usize, usize, usize);

const BUDGET: u64 = 1_000_000;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn par(x: u64) -> bool {
    x.count_ones() & 1 == 1
}

/// Third-difference form by the permanent of each 3 x 3 minor.
fn t_perm(monos: &[Mono], u: u64, v: u64, w: u64) -> bool {
    let b = |x: u64, i: usize| (x >> i) & 1 == 1;
    let mut acc = false;
    for &(i, j, k) in monos {
        acc ^= (b(u, i) & b(v, j) & b(w, k))
            ^ (b(u, i) & b(v, k) & b(w, j))
            ^ (b(u, j) & b(v, i) & b(w, k))
            ^ (b(u, j) & b(v, k) & b(w, i))
            ^ (b(u, k) & b(v, i) & b(w, j))
            ^ (b(u, k) & b(v, j) & b(w, i));
    }
    acc
}

/// The row `w -> T(u, v, w)` as a mask: the same expansion grouped by `w`.
fn row_perm(monos: &[Mono], u: u64, v: u64) -> u64 {
    let b = |x: u64, i: usize| (x >> i) & 1 == 1;
    let mut row = 0u64;
    for &(i, j, k) in monos {
        row ^= u64::from((b(u, i) & b(v, j)) ^ (b(u, j) & b(v, i))) << k;
        row ^= u64::from((b(u, i) & b(v, k)) ^ (b(u, k) & b(v, i))) << j;
        row ^= u64::from((b(u, j) & b(v, k)) ^ (b(u, k) & b(v, j))) << i;
    }
    row
}

fn null_on(monos: &[Mono], basis: &[u64]) -> bool {
    for a in 0..basis.len() {
        for b in a + 1..basis.len() {
            let row = row_perm(monos, basis[a], basis[b]);
            if basis[b + 1..].iter().any(|&w| par(row & w)) {
                return false;
            }
        }
    }
    true
}

/// Rank over F2 by insertion into a table indexed by lowest set bit.
fn rank(rows: &[u64]) -> usize {
    let mut table = [0u64; 64];
    let mut count = 0;
    for &row in rows {
        let mut v = row;
        while v != 0 {
            let p = v.trailing_zeros() as usize;
            if table[p] == 0 {
                table[p] = v;
                count += 1;
                break;
            }
            v ^= table[p];
        }
    }
    count
}

/// A basis of the common zero set of `forms` in `F2^n`, by elimination on lowest set bits.
fn kernel_basis(forms: &[u64], n: usize) -> Vec<u64> {
    let mut rows: Vec<(usize, u64)> = Vec::new();
    for &f in forms {
        let mut v = f;
        for &(p, r) in &rows {
            if (v >> p) & 1 == 1 {
                v ^= r;
            }
        }
        if v != 0 {
            let p = v.trailing_zeros() as usize;
            for (_, r) in rows.iter_mut() {
                if (*r >> p) & 1 == 1 {
                    *r ^= v;
                }
            }
            rows.push((p, v));
        }
    }
    (0..n)
        .filter(|c| rows.iter().all(|&(p, _)| p != *c))
        .map(|c| {
            rows.iter()
                .filter(|&&(_, r)| (r >> c) & 1 == 1)
                .fold(1u64 << c, |y, &(p, _)| y | (1u64 << p))
        })
        .collect()
}

fn all_triples(n: usize) -> Vec<Mono> {
    let mut out = Vec::new();
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                out.push((i, j, k));
            }
        }
    }
    out
}

/// Exhaustive: does some family of `k` independent forms have a null common kernel?
fn brute_exists(monos: &[Mono], n: usize, k: usize) -> bool {
    fn rec(monos: &[Mono], n: usize, k: usize, start: u64, chosen: &mut Vec<u64>) -> bool {
        if chosen.len() == k {
            return rank(chosen) == k && null_on(monos, &kernel_basis(chosen, n));
        }
        for f in start..(1u64 << n) {
            chosen.push(f);
            if rec(monos, n, k, f + 1, chosen) {
                return true;
            }
            chosen.pop();
        }
        false
    }
    rec(monos, n, k, 1, &mut Vec::new())
}

fn random_invertible(n: usize, rng: &mut Rng) -> Vec<u64> {
    loop {
        let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        let rows: Vec<u64> = (0..n).map(|_| rng.next() & mask).collect();
        if rank(&rows) == n {
            return rows;
        }
    }
}

/// The monomials of `T'(u, v, w) = T(A u, A v, A w)`, with `A e_i = cols[i]`.
fn transport(monos: &[Mono], cols: &[u64]) -> Vec<Mono> {
    all_triples(cols.len())
        .into_iter()
        .filter(|&(i, j, k)| t_perm(monos, cols[i], cols[j], cols[k]))
        .collect()
}

/// Every monomial meets the first `k` coordinates, then the coordinates are mixed.
fn planted(n: usize, k: usize, keep_one_in: u64, rng: &mut Rng) -> Vec<Mono> {
    let base: Vec<Mono> = all_triples(n)
        .into_iter()
        .filter(|&(i, _, _)| i < k)
        .filter(|_| rng.below(keep_one_in) == 0)
        .collect();
    transport(&base, &random_invertible(n, rng))
}

fn random_monos(n: usize, keep_one_in: u64, rng: &mut Rng) -> Vec<Mono> {
    all_triples(n)
        .into_iter()
        .filter(|_| rng.below(keep_one_in) == 0)
        .collect()
}

fn problem(monos: &[Mono], n: usize) -> CubicFibreProblem {
    CubicFibreProblem::new(n, monos).unwrap()
}

/// The kernel found for `k` forms, if any, with the number of branches used.
fn solve(monos: &[Mono], n: usize, k: usize) -> (Option<Vec<u64>>, u64) {
    match problem(monos, n).solve(k, BUDGET).unwrap() {
        CubicFibreOutcome::Kernel(receipt) => {
            assert_eq!(receipt.forms(), k);
            assert_eq!(receipt.authority_effect(), &AuthorityEffect::None);
            let forms = receipt.cutting_forms();
            assert_eq!(rank(&forms), k.min(n), "the cutting forms are independent");
            assert!(
                receipt
                    .kernel()
                    .iter()
                    .all(|&y| forms.iter().all(|&l| !par(l & y))),
                "every cutting form is zero on the kernel"
            );
            (Some(receipt.kernel().to_vec()), receipt.branches())
        }
        CubicFibreOutcome::NoMap {
            forms,
            branches,
            scope,
        } => {
            assert_eq!(forms, k);
            assert_eq!(scope, NoMapScope::ConditionalOnCandidateCount);
            (None, branches)
        }
    }
}

fn assert_valid(monos: &[Mono], n: usize, k: usize, basis: &[u64]) {
    assert_eq!(basis.len(), n - k, "dimension of the returned subspace");
    assert_eq!(rank(basis), n - k, "returned vectors are independent");
    assert!(null_on(monos, basis), "T is zero on the returned subspace");
}

// ---------- the oracle's own linear algebra ----------

#[test]
fn oracle_kernel_basis_matches_point_enumeration() {
    for n in 1..=5usize {
        for f in 0..(1u64 << n) {
            for g in 0..(1u64 << n) {
                let basis = kernel_basis(&[f, g], n);
                let points = (0..(1u64 << n))
                    .filter(|&x| !par(f & x) && !par(g & x))
                    .count();
                assert_eq!(rank(&basis), basis.len());
                assert_eq!(1usize << basis.len(), points);
                assert!(basis.iter().all(|&x| !par(f & x) && !par(g & x)));
            }
        }
    }
}

// ---------- the fibre criterion against truth tables ----------

fn anf_degree(table: &[bool], d: usize) -> i32 {
    let mut a = table.to_vec();
    for i in 0..d {
        for x in 0..(1usize << d) {
            if (x >> i) & 1 == 1 {
                a[x] ^= a[x ^ (1 << i)];
            }
        }
    }
    (0..(1usize << d))
        .filter(|&s| a[s])
        .map(|s| s.count_ones() as i32)
        .max()
        .unwrap_or(-1)
}

fn eval_poly(monos: &[u64], x: u64) -> bool {
    monos.iter().fold(false, |acc, &s| acc ^ (x & s == s))
}

/// One basis per subspace of dimension `d`, found as kernels of `n - d` independent forms.
fn subspaces(n: usize, d: usize) -> Vec<Vec<u64>> {
    fn rec(
        n: usize,
        need: usize,
        start: u64,
        chosen: &mut Vec<u64>,
        seen: &mut BTreeSet<Vec<u64>>,
        out: &mut Vec<Vec<u64>>,
    ) {
        if chosen.len() == need {
            if rank(chosen) == need {
                let span: Vec<u64> = (0..(1u64 << n))
                    .filter(|&x| chosen.iter().all(|&f| !par(f & x)))
                    .collect();
                if seen.insert(span) {
                    out.push(kernel_basis(chosen, n));
                }
            }
            return;
        }
        for f in start..(1u64 << n) {
            chosen.push(f);
            rec(n, need, f + 1, chosen, seen, out);
            chosen.pop();
        }
    }
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    rec(n, n - d, 1, &mut Vec::new(), &mut seen, &mut out);
    out
}

fn quadratic_on_every_coset(poly: &[u64], basis: &[u64], n: usize) -> bool {
    let d = basis.len();
    let point = |a: u64, y: usize| {
        (0..d)
            .filter(|r| (y >> r) & 1 == 1)
            .fold(a, |acc, r| acc ^ basis[r])
    };
    let mut covered = vec![false; 1 << n];
    for a in 0..(1u64 << n) {
        if covered[a as usize] {
            continue;
        }
        let table: Vec<bool> = (0..(1usize << d))
            .map(|y| {
                let x = point(a, y);
                covered[x as usize] = true;
                eval_poly(poly, x)
            })
            .collect();
        if anf_degree(&table, d) > 2 {
            return false;
        }
    }
    true
}

fn fibre_criterion(n: usize, lower_samples: usize, rng: &mut Rng) -> usize {
    let triples = all_triples(n);
    let lower: Vec<u64> = (0..(1u64 << n)).filter(|s| s.count_ones() <= 2).collect();
    let subs: Vec<Vec<u64>> = (3..=n).flat_map(|d| subspaces(n, d)).collect();
    let mut pairs = 0;
    for cm in 0..(1u64 << triples.len()) {
        let monos: Vec<Mono> = (0..triples.len())
            .filter(|i| (cm >> i) & 1 == 1)
            .map(|i| triples[i])
            .collect();
        let cubic: Vec<u64> = monos
            .iter()
            .map(|&(i, j, k)| (1 << i) | (1 << j) | (1 << k))
            .collect();
        let p = problem(&monos, n);
        for _ in 0..lower_samples {
            let mut poly = cubic.clone();
            poly.extend(lower.iter().filter(|_| rng.below(2) == 0));
            for basis in &subs {
                let truth = quadratic_on_every_coset(&poly, basis, n);
                assert_eq!(truth, null_on(&monos, basis), "oracle form, n = {n}");
                let replay = p.check_kernel(n - basis.len(), basis);
                assert_eq!(truth, replay.is_ok(), "solver replay, n = {n}");
                if !truth {
                    assert_eq!(replay, Err(CubicFibreError::KernelNotNull));
                }
                pairs += 1;
            }
        }
    }
    pairs
}

#[test]
fn fibre_criterion_matches_truth_tables() {
    let mut rng = Rng(1);
    // 16 cubic parts x 8 lower parts x (15 + 1) subspaces; 1024 x 1 x (155 + 31 + 1)
    assert_eq!(fibre_criterion(4, 8, &mut rng), 16 * 8 * 16);
    assert_eq!(fibre_criterion(5, 1, &mut rng), 1024 * 187);
}

#[test]
fn third_difference_agrees_with_the_permanent_formula() {
    let mut rng = Rng(2);
    for _ in 0..50 {
        let n = 3 + rng.below(6) as usize;
        let monos = random_monos(n, 2, &mut rng);
        let p = problem(&monos, n);
        for _ in 0..40 {
            let m = (1u64 << n) - 1;
            let (u, v, w) = (rng.next() & m, rng.next() & m, rng.next() & m);
            assert_eq!(p.third_difference(u, v, w), t_perm(&monos, u, v, w));
            assert_eq!(par(row_perm(&monos, u, v) & w), t_perm(&monos, u, v, w));
        }
    }
}

// ---------- the search against exhaustive search ----------

fn compare(n: usize, k: usize, instances: usize, seed: u64) -> (usize, usize) {
    let mut rng = Rng(seed);
    let (mut with_map, mut without) = (0, 0);
    for it in 0..instances {
        let monos = if it % 3 == 0 {
            planted(n, k, 2, &mut rng)
        } else {
            let keep = 2 + rng.below(4);
            random_monos(n, keep, &mut rng)
        };
        let (found, branches) = solve(&monos, n, k);
        let exists = brute_exists(&monos, n, k);
        assert_eq!(
            found.is_some(),
            exists,
            "n = {n}, k = {k}, instance {it}: {monos:?}"
        );
        assert!(u128::from(branches) <= branch_bound(k as u32).unwrap());
        match found {
            Some(basis) => {
                assert_valid(&monos, n, k, &basis);
                with_map += 1;
            }
            None => without += 1,
        }
    }
    (with_map, without)
}

#[test]
fn search_agrees_with_exhaustive_search_one_form() {
    let (yes, no) = compare(6, 1, 120, 11);
    assert!(yes >= 20 && no >= 20, "both outcomes occur: {yes}, {no}");
    let (yes, no) = compare(7, 1, 120, 12);
    assert!(yes >= 20 && no >= 20, "both outcomes occur: {yes}, {no}");
}

#[test]
fn search_agrees_with_exhaustive_search_two_forms() {
    let (yes, _) = compare(6, 2, 80, 21);
    assert!(yes >= 20);
    let (yes, no) = compare(7, 2, 80, 22);
    assert!(yes >= 20 && no >= 5, "both outcomes occur: {yes}, {no}");
    let (yes, no) = compare(8, 2, 16, 23);
    assert!(yes >= 4 && no >= 4, "both outcomes occur: {yes}, {no}");
}

#[test]
fn search_agrees_with_exhaustive_search_three_forms() {
    let (yes, _) = compare(7, 3, 8, 31);
    assert!(yes >= 4);
}

// ---------- named instances ----------

#[test]
fn elementary_symmetric_cubic_has_seven_one_form_maps_and_one_is_a_factor() {
    // e3(a, b, c, d): on a + b = 0 it restricts to a (c + d), quadratic and not zero.
    let monos = all_triples(4);
    let p = problem(&monos, 4);
    let valid: Vec<u64> = (1u64..16)
        .filter(|&l| p.check_kernel(1, &kernel_basis(&[l], 4)).is_ok())
        .collect();
    assert_eq!(
        valid,
        vec![0b0011, 0b0101, 0b0110, 0b1001, 0b1010, 0b1100, 0b1111]
    );
    // the cubic is zero as a function on the kernel of exactly one of them: a + b + c + d
    // divides it, and the other six maps are not factors
    let cubic: Vec<u64> = monos
        .iter()
        .map(|&(i, j, k)| (1 << i) | (1 << j) | (1 << k))
        .collect();
    let vanishing: Vec<u64> = (1u64..16)
        .filter(|&l| {
            (0u64..16)
                .filter(|&x| !par(l & x))
                .all(|x| !eval_poly(&cubic, x))
        })
        .collect();
    assert_eq!(vanishing, vec![0b1111]);
    let (found, _) = solve(&monos, 4, 1);
    assert_valid(&monos, 4, 1, &found.unwrap());
    assert!(solve(&monos, 4, 0).0.is_none());
}

#[test]
fn two_disjoint_triples_need_two_forms() {
    let monos = vec![(0, 1, 2), (3, 4, 5)];
    assert!(solve(&monos, 6, 1).0.is_none());
    assert!(!brute_exists(&monos, 6, 1));
    let (found, _) = solve(&monos, 6, 2);
    assert_valid(&monos, 6, 2, &found.unwrap());
}

#[test]
fn five_lines_on_seven_points_have_no_two_form_map() {
    // T = e126 + e147 + e235 + e367 + e456 (1-based).
    let monos = vec![(0, 1, 5), (0, 3, 6), (1, 2, 4), (2, 5, 6), (3, 4, 5)];
    assert!(solve(&monos, 7, 2).0.is_none());
    assert!(!brute_exists(&monos, 7, 2));
    let (found, _) = solve(&monos, 7, 3);
    assert_valid(&monos, 7, 3, &found.unwrap());
    assert!(brute_exists(&monos, 7, 3));
}

#[test]
fn disjoint_triples_hidden_by_a_change_of_coordinates() {
    let mut rng = Rng(41);
    for k in 2..=3usize {
        let n = 16;
        let base: Vec<Mono> = (0..k).map(|i| (3 * i, 3 * i + 1, 3 * i + 2)).collect();
        let monos = transport(&base, &random_invertible(n, &mut rng));
        let (found, _) = solve(&monos, n, k);
        assert_valid(&monos, n, k, &found.unwrap());
        assert!(
            solve(&monos, n, k - 1).0.is_none(),
            "{k} disjoint triples need {k} forms"
        );
    }
}

#[test]
fn minimum_forms_counts_the_forms_each_named_instance_needs() {
    let least = |monos: &[Mono], n: usize, max: usize| match problem(monos, n)
        .minimum_forms(max, BUDGET)
        .unwrap()
    {
        CubicFibreOutcome::Kernel(receipt) => {
            assert_valid(monos, n, receipt.forms(), receipt.kernel());
            Some(receipt.forms())
        }
        CubicFibreOutcome::NoMap { forms, .. } => {
            assert_eq!(forms, max);
            None
        }
    };
    assert_eq!(least(&[], 5, 3), Some(0));
    assert_eq!(least(&all_triples(4), 4, 3), Some(1));
    assert_eq!(least(&[(0, 1, 2), (3, 4, 5)], 6, 3), Some(2));
    let lines = [(0, 1, 5), (0, 3, 6), (1, 2, 4), (2, 5, 6), (3, 4, 5)];
    assert_eq!(least(&lines, 7, 3), Some(3));
    assert_eq!(least(&lines, 7, 2), None);
}

// ---------- refusals ----------

#[test]
fn an_exhausted_budget_is_refused_and_never_reported_as_no_map() {
    // Two disjoint triples have no one-form map; finding that out takes branches.
    let monos = vec![(0, 1, 2), (3, 4, 5)];
    let p = problem(&monos, 6);
    let (_, used) = solve(&monos, 6, 1);
    assert!(used > 0);
    assert_eq!(
        p.solve(1, used - 1),
        Err(CubicFibreError::BranchBudget { budget: used - 1 })
    );
    assert_eq!(
        p.solve(1, 0),
        Err(CubicFibreError::BranchBudget { budget: 0 })
    );
    assert!(matches!(
        p.solve(1, used),
        Ok(CubicFibreOutcome::NoMap { branches, .. }) if branches == used
    ));
    // A shared budget: the count that fails first uses it up.
    let (_, used_two) = solve(&monos, 6, 2);
    assert_eq!(
        p.minimum_forms(2, used),
        Err(CubicFibreError::BranchBudget { budget: used })
    );
    assert!(matches!(
        p.minimum_forms(2, used + used_two),
        Ok(CubicFibreOutcome::Kernel(receipt)) if receipt.forms() == 2
    ));
}

#[test]
fn a_proposed_kernel_is_replayed_and_each_defect_is_named() {
    let monos = vec![(0, 1, 2)];
    let p = problem(&monos, 4);
    // x0 = 0: a null kernel of codimension 1
    let good = [0b0010, 0b0100, 0b1000];
    let receipt = p.check_kernel(1, &good).unwrap();
    assert_eq!(receipt.kernel(), &good);
    assert_eq!(receipt.cutting_forms(), vec![0b0001]);
    assert_eq!(receipt.branches(), 0);
    assert_eq!(
        p.check_kernel(1, &[0b0010, 0b0100, 0b1_0000]),
        Err(CubicFibreError::KernelVector)
    );
    assert_eq!(
        p.check_kernel(1, &[0b0010, 0b0100]),
        Err(CubicFibreError::KernelDimension {
            expected: 3,
            found: 2,
            given: 2
        })
    );
    assert_eq!(
        p.check_kernel(1, &[0b0010, 0b0100, 0b0110]),
        Err(CubicFibreError::KernelDimension {
            expected: 3,
            found: 2,
            given: 3
        })
    );
    // a spanning list with one vector too many is not a basis
    assert_eq!(
        p.check_kernel(1, &[0b0010, 0b0100, 0b1000, 0b0110]),
        Err(CubicFibreError::KernelDimension {
            expected: 3,
            found: 3,
            given: 4
        })
    );
    // x3 = 0 keeps x0 x1 x2
    assert_eq!(
        p.check_kernel(1, &[0b0001, 0b0010, 0b0100]),
        Err(CubicFibreError::KernelNotNull)
    );
    // asking for at least as many forms as variables leaves the zero subspace
    assert!(p.check_kernel(9, &[]).is_ok());
}

// ---------- 64 variables ----------

#[test]
fn hidden_maps_on_64_variables() {
    let mut rng = Rng(51);
    for k in 1..=3usize {
        let monos = planted(64, k, 10, &mut rng);
        let (found, branches) = solve(&monos, 64, k);
        assert_valid(&monos, 64, k, &found.unwrap());
        assert!(u128::from(branches) <= branch_bound(k as u32).unwrap());
    }
    // four forms by the sampling shortcut, accepted only after replay
    let monos = planted(64, 4, 10, &mut rng);
    let receipt = problem(&monos, 64)
        .sample(4, 2000, 7)
        .unwrap()
        .expect("a planted instance is found by sampling");
    assert_valid(&monos, 64, 4, receipt.kernel());
}

#[test]
fn a_dense_cubic_on_64_variables_has_no_map_of_rank_at_most_four() {
    let mut rng = Rng(61);
    let monos = random_monos(64, 2, &mut rng);
    for k in 0..=4usize {
        let (found, branches) = solve(&monos, 64, k);
        assert!(found.is_none(), "k = {k}");
        assert_eq!(branches, 0, "every contraction fails the rank cut");
    }
    assert_eq!(problem(&monos, 64).sample(2, 200, 3), Ok(None));
}

// Origin: omega_engine/crates_rs/tests/omega_solvers/f2_cubic_fibre_peel.rs
// Claim: urn:omega:crates_rs:tests:f2-cubic-fibre-peel:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
