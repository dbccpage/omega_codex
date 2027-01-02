//! Published numbers on degree-drop spaces of cubics, recomputed twice and compared.
//!
//! Source of the claims: C. Carlet, S. Feukoua, A. Salagean, "The stability of the
//! algebraic degree of Boolean functions when restricted to affine spaces"
//! (arXiv 2409.20211), and the authors' WCC 2024 slides, which carry a table headed
//! "Number of degree-drop linear spaces for degree 3 in 8 var" over the classes of
//! cubics in 8 variables. A degree-drop space of codimension `k` for a cubic is a
//! kernel of `k` forms on every coset of which the cubic has degree at most two: the
//! object `solver_f2_cubic_fibre_peel` searches for.
//!
//! Nothing here takes a published number on trust, and nothing takes the solver on
//! trust. Each row is computed two ways and both are compared with the print:
//! - Truth tables: the cubic is evaluated at all 256 points, restricted to every coset
//!   of every kernel of 1, 2 and 3 forms (255, 10795 and 97155 kernels), and the
//!   degree is read from a Moebius transform. This side uses no third-difference form
//!   and no solver code.
//! - Solver: `check_kernel` replays every one of the same kernels, `solve` is asked
//!   for each count of forms, and `minimum_forms` is asked for the least count.
//!
//! Scope of the table check: 30 of the 31 printed rows. The polynomial of the class
//! labelled f22 is cut off in the copy of the slides that reached us, so its row
//! (105 spaces of codimension 3) is not checked. The last polynomial on the slide has
//! no label and is taken to be f32. The "new" columns are read as: spaces that
//! contain no degree-drop space of one codimension less.
//!
//! Statements from the paper checked here on finite ranges, each by truth tables and
//! by the solver: Lemma 9 (4 variables), Proposition 7 (5 variables), Proposition 2
//! (the degree-drop hyperplanes with zero form a vector space), Theorem 7 (the
//! symmetric cubic, 5 to 10 variables), Theorem 6 (sums of disjoint monomials), and
//! the cubic column of the degree-stability table for 6, 7 and 8 variables.
//!
//! Finite checks are evidence for the cases run, not for all sizes. Sections 6 to 8
//! of the paper were not available when this was written and are not covered.

use omega_solvers::solver_f2_cubic_fibre_peel::{
    CubicFibreError, CubicFibreOutcome, CubicFibreProblem,
};
use std::collections::BTreeSet;

type Mono = (usize, usize, usize);
/// A printed row: name, polynomial, five counts.
type Row = (&'static str, &'static str, [u64; 5]);
/// Degree-drop spaces of one count of forms, each by its reduced basis.
type Spaces = BTreeSet<Vec<u64>>;

const BUDGET: u64 = 4_000_000;

/// Name, polynomial in the slide's notation (digits are 1-based variables), then the
/// printed counts: codimension 1, codimension 2, codimension 2 new, codimension 3,
/// codimension 3 new.
const PUBLISHED: [Row; 30] = [
    ("f2", "123", [7, 875, 0, 17795, 0]),
    ("f3", "123+145", [1, 187, 60, 6147, 0]),
    ("f4", "123+456", [0, 49, 49, 3059, 168]),
    ("f5", "123+245+346", [0, 35, 35, 2371, 256]),
    ("f6", "123+145+246+356+456", [0, 21, 21, 1683, 360]),
    ("f7", "127+347+567", [1, 127, 0, 3747, 1080]),
    ("f8", "123+456+147", [0, 13, 13, 1427, 636]),
    ("f9", "123+245+346+147", [0, 7, 7, 995, 568]),
    ("f10", "123+456+147+257", [0, 3, 3, 867, 678]),
    ("f11", "123+145+246+356+456+167", [0, 1, 1, 563, 500]),
    ("f12", "123+145+246+356+456+167+247", [0, 0, 0, 651, 651]),
    ("f13", "123+456+178", [0, 7, 7, 847, 420]),
    ("f14", "123+456+178+478", [0, 1, 1, 459, 396]),
    ("f15", "123+245+678+147", [0, 1, 1, 351, 288]),
    ("f16", "123+245+346+378", [0, 7, 7, 739, 312]),
    ("f17", "123+145+246+356+456+178", [0, 1, 1, 243, 180]),
    ("f18", "123+145+246+356+456+167+238", [0, 0, 0, 167, 167]),
    (
        "f19",
        "123+145+246+356+456+158+237+678",
        [0, 0, 0, 151, 151],
    ),
    ("f20", "123+145+246+356+456+278+347+168", [0, 0, 0, 45, 45]),
    (
        "f21",
        "145+246+356+456+278+347+168+237+147",
        [0, 0, 0, 75, 75],
    ),
    ("f23", "123+145+246+356+456+167+578", [0, 0, 0, 91, 91]),
    ("f24", "123+145+246+356+456+167+568", [0, 1, 1, 307, 244]),
    ("f25", "123+145+246+356+456+167+348", [0, 0, 0, 155, 155]),
    ("f26", "123+456+147+257+268+278+348", [0, 1, 1, 135, 72]),
    ("f27", "123+456+147+257+168+178+248+358", [0, 0, 0, 15, 15]),
    ("f28", "127+347+567+258+368", [0, 1, 1, 243, 180]),
    ("f29", "123+456+147+368", [0, 2, 2, 459, 333]),
    ("f30", "123+456+147+368+578", [0, 0, 0, 151, 151]),
    ("f31", "123+456+147+368+478+568", [0, 0, 0, 243, 243]),
    ("f32", "123+456+147+168+258+348", [0, 0, 0, 91, 91]),
];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn par(x: u64) -> bool {
    x.count_ones() & 1 == 1
}

fn parse(poly: &str) -> Vec<Mono> {
    poly.split('+')
        .map(|term| {
            let d: Vec<usize> = term.bytes().map(|b| usize::from(b - b'1')).collect();
            assert_eq!(d.len(), 3, "term {term}");
            (d[0], d[1], d[2])
        })
        .collect()
}

/// All cubic monomials on `n` variables, in a fixed order.
fn all_monomials(n: usize) -> Vec<Mono> {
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

/// The cubic as a list of values at all `2^n` points; the oracle's only view of it.
fn truth_table(monos: &[Mono], n: usize) -> Vec<bool> {
    (0..1u64 << n)
        .map(|x| {
            monos.iter().fold(false, |acc, &(i, j, k)| {
                acc ^ ((x >> i) & (x >> j) & (x >> k) & 1 == 1)
            })
        })
        .collect()
}

/// Every space of `k` forms on `n` variables, once, by its reduced basis: leading
/// bits strictly decreasing, each leading bit absent from the other basis forms.
fn form_spaces(n: usize, k: usize) -> Vec<Vec<u64>> {
    fn pivots(k: usize, from: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for p in (0..from).rev() {
            cur.push(p);
            pivots(k, p, cur, out);
            cur.pop();
        }
    }
    let mut pivot_sets = Vec::new();
    pivots(k, n, &mut Vec::new(), &mut pivot_sets);
    let mut out = Vec::new();
    for ps in pivot_sets {
        let free: Vec<Vec<usize>> = ps
            .iter()
            .map(|&p| (0..p).filter(|j| !ps.contains(j)).collect())
            .collect();
        let total: usize = free.iter().map(Vec::len).sum();
        for bits in 0..1u64 << total {
            let mut shift = 0;
            let mut basis = Vec::with_capacity(k);
            for (i, &p) in ps.iter().enumerate() {
                let mut form = 1u64 << p;
                for &j in &free[i] {
                    if (bits >> shift) & 1 == 1 {
                        form |= 1 << j;
                    }
                    shift += 1;
                }
                basis.push(form);
            }
            out.push(basis);
        }
    }
    out
}

/// Reduced basis of the span of `vectors`, in the shape `form_spaces` lists.
fn reduce(vectors: &[u64]) -> Vec<u64> {
    let mut basis: Vec<u64> = Vec::new();
    for &v in vectors {
        let mut v = v;
        for &b in &basis {
            if v & (1 << (63 - b.leading_zeros())) != 0 {
                v ^= b;
            }
        }
        if v == 0 {
            continue;
        }
        let top = 1u64 << (63 - v.leading_zeros());
        for b in &mut basis {
            if *b & top != 0 {
                *b ^= v;
            }
        }
        basis.push(v);
        basis.sort_unstable_by(|a, b| b.cmp(a));
    }
    basis
}

/// A basis of the common kernel of a reduced list of forms, and one point of each
/// coset of that kernel.
fn kernel_and_cosets(n: usize, forms: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let pivot = |f: u64| 63 - f.leading_zeros() as usize;
    let pivots: Vec<usize> = forms.iter().map(|&f| pivot(f)).collect();
    let mut kernel = Vec::new();
    for j in (0..n).filter(|j| !pivots.contains(j)) {
        let mut v = 1u64 << j;
        for (&f, &p) in forms.iter().zip(&pivots) {
            if (f >> j) & 1 == 1 {
                v |= 1 << p;
            }
        }
        kernel.push(v);
    }
    let cosets = (0..1u64 << forms.len())
        .map(|c| {
            pivots
                .iter()
                .enumerate()
                .filter(|(i, _)| (c >> i) & 1 == 1)
                .fold(0u64, |x, (_, &p)| x | (1 << p))
        })
        .collect();
    (kernel, cosets)
}

/// Degree of the function `c -> table[base + sum of c_i basis_i]`, by Moebius transform.
fn degree_on_coset(table: &[bool], base: u64, basis: &[u64]) -> u32 {
    let d = basis.len();
    let mut values = vec![false; 1 << d];
    let mut x = base;
    let mut index = 0usize;
    values[0] = table[x as usize];
    for step in 1..1usize << d {
        let bit = step.trailing_zeros() as usize;
        x ^= basis[bit];
        index ^= 1 << bit;
        values[index] = table[x as usize];
    }
    for i in 0..d {
        for c in 0..1usize << d {
            if c & (1 << i) != 0 {
                values[c] ^= values[c ^ (1 << i)];
            }
        }
    }
    (0..1usize << d)
        .filter(|&c| values[c])
        .map(|c| c.count_ones())
        .max()
        .unwrap_or(0)
}

/// Truth-table verdicts on one kernel: degree at most two on every coset, and on at
/// least one coset.
fn drops(table: &[bool], kernel: &[u64], cosets: &[u64]) -> (bool, bool) {
    let low = cosets
        .iter()
        .filter(|&&base| degree_on_coset(table, base, kernel) <= 2)
        .count();
    (low == cosets.len(), low > 0)
}

fn problem(monos: &[Mono], n: usize) -> CubicFibreProblem {
    CubicFibreProblem::new(n, monos).unwrap()
}

/// Whether the solver's replay accepts this kernel; any refusal other than
/// "not null" is a failure of the test.
fn replay_accepts(p: &CubicFibreProblem, forms: usize, kernel: &[u64]) -> bool {
    match p.check_kernel(forms, kernel) {
        Ok(receipt) => {
            assert_eq!(receipt.forms(), forms);
            true
        }
        Err(CubicFibreError::KernelNotNull) => false,
        Err(other) => panic!("replay refused for another reason: {other}"),
    }
}

/// Counts for one cubic: per count of forms `k` = 1..=max, the number of degree-drop
/// spaces and the number of those containing no degree-drop space with `k - 1`
/// forms. Asserts on every kernel that truth tables and the solver's replay agree,
/// and that a drop on one coset is a drop on all (Lemma 5 of the paper).
fn census(monos: &[Mono], n: usize, max: usize) -> (Vec<(u64, u64)>, Vec<Spaces>) {
    let table = truth_table(monos, n);
    let p = problem(monos, n);
    let mut counts = Vec::new();
    let mut sets: Vec<Spaces> = Vec::new();
    for k in 1..=max {
        let mut found = BTreeSet::new();
        let mut fresh = 0u64;
        for forms in form_spaces(n, k) {
            let (kernel, cosets) = kernel_and_cosets(n, &forms);
            let (all, some) = drops(&table, &kernel, &cosets);
            assert_eq!(all, some, "a drop on one coset only: {forms:?}");
            assert_eq!(
                all,
                replay_accepts(&p, k, &kernel),
                "truth tables and replay differ on {forms:?}"
            );
            if !all {
                continue;
            }
            let contains_smaller = k > 1
                && (1u64..1 << k).any(|phi| {
                    let sub: Vec<u64> = (1u64..1 << k)
                        .filter(|c| !par(c & phi))
                        .map(|c| {
                            (0..k)
                                .filter(|i| (c >> i) & 1 == 1)
                                .fold(0, |x, i| x ^ forms[i])
                        })
                        .collect();
                    sets[k - 2].contains(&reduce(&sub))
                });
            if !contains_smaller {
                fresh += 1;
            }
            found.insert(forms);
        }
        counts.push((found.len() as u64, fresh));
        sets.push(found);
    }
    (counts, sets)
}

/// The least count of forms the solver reports, with the kernel it returns checked
/// against truth tables.
fn solver_minimum(monos: &[Mono], n: usize, max: usize) -> Option<usize> {
    match problem(monos, n).minimum_forms(max, BUDGET).unwrap() {
        CubicFibreOutcome::Kernel(receipt) => {
            let k = receipt.forms();
            let forms = reduce(&receipt.cutting_forms());
            assert_eq!(forms.len(), k);
            if n <= 10 {
                let (kernel, cosets) = kernel_and_cosets(n, &forms);
                assert_eq!(reduce(&kernel), reduce(receipt.kernel()));
                assert!(drops(&truth_table(monos, n), &kernel, &cosets).0);
            }
            Some(k)
        }
        CubicFibreOutcome::NoMap { forms, .. } => {
            assert_eq!(forms, max);
            None
        }
    }
}

#[test]
fn the_enumeration_lists_every_space_of_forms_once() {
    for (k, expected) in [(1usize, 255usize), (2, 10795), (3, 97155)] {
        let spaces = form_spaces(8, k);
        assert_eq!(spaces.len(), expected);
        let distinct: BTreeSet<Vec<u64>> = spaces.iter().map(|b| reduce(b)).collect();
        assert_eq!(distinct.len(), expected);
        assert!(spaces.iter().all(|b| &reduce(b) == b));
    }
    // kernels have the right dimension and are killed by the forms
    for forms in form_spaces(6, 2) {
        let (kernel, cosets) = kernel_and_cosets(6, &forms);
        assert_eq!(reduce(&kernel).len(), 4);
        assert!(kernel.iter().all(|&v| forms.iter().all(|&f| !par(f & v))));
        let signatures: BTreeSet<Vec<bool>> = cosets
            .iter()
            .map(|&c| forms.iter().map(|&f| par(f & c)).collect())
            .collect();
        assert_eq!(signatures.len(), 4);
    }
}

#[test]
fn published_counts_for_cubics_in_eight_variables_are_reproduced() {
    let rows: Vec<(usize, &Row)> = PUBLISHED.iter().enumerate().collect();
    let workers = 4;
    let failures: Vec<String> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|w| {
                let rows = &rows;
                scope.spawn(move || {
                    let mut bad = Vec::new();
                    for (_, &(name, poly, printed)) in rows.iter().filter(|(i, _)| i % workers == w)
                    {
                        let monos = parse(poly);
                        let (counts, _) = census(&monos, 8, 3);
                        let recomputed = [
                            counts[0].0,
                            counts[1].0,
                            counts[1].1,
                            counts[2].0,
                            counts[2].1,
                        ];
                        if recomputed != printed {
                            bad.push(format!(
                                "{name}: printed {printed:?}, recomputed {recomputed:?}"
                            ));
                        }
                        // the search agrees with the counts, one count of forms at a time
                        let p = problem(&monos, 8);
                        for (k, &(count, _)) in counts.iter().enumerate() {
                            let found = matches!(
                                p.solve(k + 1, BUDGET).unwrap(),
                                CubicFibreOutcome::Kernel(_)
                            );
                            if found != (count > 0) {
                                bad.push(format!(
                                    "{name}: search with {} forms says {found}, count is {count}",
                                    k + 1
                                ));
                            }
                        }
                        let least = counts.iter().position(|&(c, _)| c > 0).map(|i| i + 1);
                        if solver_minimum(&monos, 8, 3) != least {
                            bad.push(format!("{name}: minimum_forms differs from {least:?}"));
                        }
                    }
                    bad
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn lemma_9_every_cubic_on_four_variables_has_seven_degree_drop_hyperplanes() {
    let all = all_monomials(4);
    for mask in 1u64..1 << all.len() {
        let monos: Vec<Mono> = (0..all.len())
            .filter(|i| (mask >> i) & 1 == 1)
            .map(|i| all[i])
            .collect();
        let (counts, sets) = census(&monos, 4, 1);
        assert_eq!(counts[0].0, 7, "{monos:?}");
        assert_closed_under_sum(&sets[0]);
    }
}

#[test]
fn proposition_7_every_cubic_on_five_variables_has_a_degree_drop_hyperplane() {
    let all = all_monomials(5);
    let mut seen = BTreeSet::new();
    for mask in 1u64..1 << all.len() {
        let monos: Vec<Mono> = (0..all.len())
            .filter(|i| (mask >> i) & 1 == 1)
            .map(|i| all[i])
            .collect();
        let (counts, sets) = census(&monos, 5, 1);
        assert!(counts[0].0 >= 1, "{monos:?}");
        assert_eq!(solver_minimum(&monos, 5, 1), Some(1));
        assert_closed_under_sum(&sets[0]);
        seen.insert(counts[0].0);
    }
    // the counts that occur are of the shape 2^j - 1, as Proposition 2 requires
    assert!(seen.iter().all(|c| (c + 1).is_power_of_two()), "{seen:?}");
}

/// Proposition 2: the forms of the degree-drop hyperplanes, with the zero form, are
/// closed under sum.
fn assert_closed_under_sum(hyperplanes: &Spaces) {
    let forms: Vec<u64> = hyperplanes.iter().map(|b| b[0]).collect();
    for &a in &forms {
        for &b in &forms {
            assert!(a == b || hyperplanes.contains(&vec![a ^ b]));
        }
    }
    assert!((forms.len() + 1).is_power_of_two());
}

#[test]
fn proposition_2_holds_on_the_published_cubics_and_on_sampled_cubics() {
    for (_, poly, _) in PUBLISHED.iter().take(8) {
        let (_, sets) = census(&parse(poly), 8, 1);
        assert_closed_under_sum(&sets[0]);
    }
    let all = all_monomials(7);
    let mut rng = Rng(0x00C0_FFEE);
    for _ in 0..300 {
        // sparse samples, so that hyperplanes occur
        let count = 1 + (rng.next() % 4) as usize;
        let monos: Vec<Mono> = (0..count)
            .map(|_| all[(rng.next() % all.len() as u64) as usize])
            .collect();
        if problem(&monos, 7).monomials().is_empty() {
            continue;
        }
        let (_, sets) = census(&monos, 7, 1);
        assert_closed_under_sum(&sets[0]);
    }
}

#[test]
fn theorem_7_the_symmetric_cubic_has_one_degree_drop_hyperplane_from_five_variables_on() {
    for n in 5usize..=10 {
        let monos = all_monomials(n);
        let p = problem(&monos, n);
        let accepted: Vec<u64> = (1u64..1 << n)
            .filter(|&form| {
                let (kernel, _) = kernel_and_cosets(n, &[form]);
                replay_accepts(&p, 1, &kernel)
            })
            .collect();
        assert_eq!(accepted, vec![(1u64 << n) - 1], "n = {n}");
        assert_eq!(solver_minimum(&monos, n, 1), Some(1));
        if n <= 8 {
            let (counts, sets) = census(&monos, n, 1);
            assert_eq!(counts[0].0, 1);
            assert!(sets[0].contains(&vec![(1u64 << n) - 1]));
        }
    }
    // four variables is the exception the theorem leaves out: Lemma 9 gives seven
    assert_eq!(census(&all_monomials(4), 4, 1).0[0].0, 7);
}

#[test]
fn theorem_6_a_sum_of_p_disjoint_monomials_needs_p_forms() {
    for p in 1usize..=4 {
        let monos: Vec<Mono> = (0..p).map(|i| (3 * i, 3 * i + 1, 3 * i + 2)).collect();
        let n = 3 * p;
        assert_eq!(solver_minimum(&monos, n, p), Some(p), "p = {p}");
        if p >= 2 {
            assert_eq!(solver_minimum(&monos, n, p - 1), None, "p = {p}");
        }
        if p <= 2 {
            let (counts, _) = census(&monos, n, p);
            assert!(counts[..p - 1].iter().all(|&(c, _)| c == 0));
            assert!(counts[p - 1].0 > 0);
        }
    }
}

#[test]
fn degree_stability_table_for_cubics_on_six_seven_and_eight_variables() {
    // Printed values 1, 2, 2: no cubic needs more than 2, 3, 3 forms, and one needs
    // exactly that many.
    let mut rng = Rng(0x5EED_CAFE);
    for (n, most, samples) in [(6usize, 2usize, 3000usize), (7, 3, 1500), (8, 3, 600)] {
        let all = all_monomials(n);
        let mut worst = 0;
        for s in 0..samples {
            let monos: Vec<Mono> = if s % 2 == 0 {
                // dense: each monomial with probability one half
                all.iter()
                    .copied()
                    .filter(|_| rng.next() & 1 == 1)
                    .collect()
            } else {
                // sparse: a handful of monomials
                (0..2 + rng.next() % 8)
                    .map(|_| all[(rng.next() % all.len() as u64) as usize])
                    .collect()
            };
            let least = solver_minimum(&monos, n, most);
            assert!(
                least.is_some(),
                "n = {n}: {monos:?} needs more than {most} forms"
            );
            worst = worst.max(least.unwrap());
        }
        assert_eq!(worst, most, "n = {n}: no sample reached {most} forms");
    }
    // named witnesses that the bounds are reached
    assert_eq!(solver_minimum(&parse("123+456"), 6, 2), Some(2));
    let five_lines = [(0, 1, 5), (0, 3, 6), (1, 2, 4), (2, 5, 6), (3, 4, 5)];
    assert_eq!(solver_minimum(&five_lines, 7, 3), Some(3));
    let (counts, _) = census(&five_lines, 7, 3);
    assert_eq!(counts, vec![(0, 0), (0, 0), (651, 651)]);
}
