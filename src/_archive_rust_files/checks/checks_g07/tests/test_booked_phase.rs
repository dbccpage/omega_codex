//! Exact mirror of the booked-phase modules `lean4/BookedPhase/*.lean` (DER-9800 to DER-9818),
//! checked on small instances with negative controls. These are known results (linear rank or
//! strength booking, slice-rank lower bounds, the stabilizer/Choi equivalence test); the check
//! replays the definitions on exact Gaussian-integer values, it adds no claim of its own.
//!
//! - Kernel: branch decomposition of `amp` over a booked prefix, and the certificate
//!   `bookedAQ k P` making every restricted branch AQ.
//! - Clifford and CCZCompiler: the path sum of the compiled circuit equals the brute-force run
//!   from the zero state, and the booking has one entry per CCZ gate.
//! - Compare and MinTwoCCZ: coordinate booking of two disjoint cubic terms needs two variables.
//! - Unitarity: the unnormalised run scales the squared norm by `2^#H`.
//! - ProjEquiv, Normalised and ChoiCCZ: map equivalence up to a nonzero scalar on fixtures.
//! - Checked: malformed circuits get the typed `Invalid` verdict before any equivalence test.

type GI = (i64, i64);

const ZERO: GI = (0, 0);

fn gadd(a: GI, b: GI) -> GI {
    (a.0 + b.0, a.1 + b.1)
}

fn gmul(a: GI, b: GI) -> GI {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn ipow(k: u64) -> GI {
    match k % 4 {
        0 => (1, 0),
        1 => (0, 1),
        2 => (-1, 0),
        _ => (0, -1),
    }
}

/// Lean `allVecs n`: false-first enumeration of length-`n` Boolean vectors.
fn all_vecs(n: usize) -> Vec<Vec<bool>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::with_capacity(out.len() * 2);
        for b in [false, true] {
            for v in &out {
                let mut w = vec![b];
                w.extend_from_slice(v);
                next.push(w);
            }
        }
        out = next;
    }
    out
}

/// Deterministic xorshift, so the sampled instances are the same on every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// ---------- Kernel: presentations, restriction, booking ----------

type Poly = Vec<(u64, Vec<usize>)>;
type Row = (Vec<usize>, bool);

#[derive(Clone, Debug)]
struct Pres {
    n: usize,
    rows: Vec<Row>,
    phase: Poly,
}

fn get_b(x: &[bool], i: usize) -> bool {
    x.get(i).copied().unwrap_or(false)
}

fn peval(p: &Poly, x: &[bool]) -> u64 {
    p.iter().filter(|t| t.1.iter().all(|&i| get_b(x, i))).map(|t| t.0).sum()
}

fn parity(x: &[bool], idx: &[usize]) -> bool {
    idx.iter().fold(false, |acc, &i| acc ^ get_b(x, i))
}

fn supp(rows: &[Row], x: &[bool]) -> bool {
    rows.iter().all(|r| parity(x, &r.0) == r.1)
}

fn amp(p: &Pres) -> GI {
    all_vecs(p.n).iter().filter(|x| supp(&p.rows, x)).fold(ZERO, |acc, x| gadd(acc, ipow(peval(&p.phase, x))))
}

fn restrict(k: usize, m: usize, s: &[bool], p: &Pres) -> Pres {
    let free = |i: &usize| *i >= k;
    let phase = p
        .phase
        .iter()
        .map(|t| {
            let alive = t.1.iter().all(|&i| i >= k || get_b(s, i));
            (if alive { t.0 } else { 0 }, t.1.iter().filter(|i| free(i)).map(|i| i - k).collect())
        })
        .collect();
    let rows = p
        .rows
        .iter()
        .map(|r| {
            let booked: Vec<usize> = r.0.iter().copied().filter(|i| !free(i)).collect();
            (r.0.iter().filter(|i| free(i)).map(|i| i - k).collect(), r.1 ^ parity(s, &booked))
        })
        .collect();
    Pres { n: m, rows, phase }
}

fn mono_aq(c: u64, m: &[usize]) -> bool {
    match m.len() {
        0 | 1 => true,
        2 => m[0] == m[1] || c % 2 == 0,
        _ => c % 4 == 0,
    }
}

fn is_aq(p: &Pres) -> bool {
    p.phase.iter().all(|t| mono_aq(t.0, &t.1))
}

fn booked_aq(k: usize, p: &Pres) -> bool {
    p.phase.iter().all(|t| {
        let rest: Vec<usize> = t.1.iter().filter(|&&i| i >= k).map(|i| i - k).collect();
        mono_aq(t.0, &rest)
    })
}

fn random_pres(rng: &mut Rng) -> Pres {
    let n = 1 + rng.below(4) as usize;
    let mut phase = Vec::new();
    for _ in 0..rng.below(5) {
        let deg = rng.below(4) as usize;
        let m = (0..deg).map(|_| rng.below(n as u64) as usize).collect();
        phase.push((rng.below(4), m));
    }
    let mut rows = Vec::new();
    for _ in 0..rng.below(3) {
        let len = rng.below(n as u64 + 1) as usize;
        rows.push(((0..len).map(|_| rng.below(n as u64) as usize).collect(), rng.below(2) == 1));
    }
    Pres { n, rows, phase }
}

#[test]
fn kernel_branch_decomposition_and_certificate() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut certified = 0;
    for _ in 0..1500 {
        let p = random_pres(&mut rng);
        for k in 0..=p.n {
            let m = p.n - k;
            let branches = all_vecs(k);
            assert_eq!(branches.len(), 1 << k, "2^k calls");
            let sum = branches.iter().fold(ZERO, |acc, s| gadd(acc, amp(&restrict(k, m, s, &p))));
            assert_eq!(sum, amp(&p), "branch decomposition of {p:?} at k = {k}");
            if booked_aq(k, &p) {
                certified += 1;
                assert!(branches.iter().all(|s| is_aq(&restrict(k, m, s, &p))), "bookedAQ_sound {p:?} k = {k}");
            }
        }
    }
    assert!(certified > 1000, "the sample exercises the certificate ({certified})");
}

#[test]
fn kernel_ccz_needs_one_booked_variable() {
    let ccz = Pres { n: 3, rows: vec![], phase: vec![(2, vec![0, 1, 2])] };
    assert!(!is_aq(&ccz) && !booked_aq(0, &ccz));
    assert!(booked_aq(1, &ccz));
    assert_eq!(amp(&ccz), (6, 0));
    // negative control: a cubic term with coefficient 0 mod 4 is already AQ
    assert!(is_aq(&Pres { n: 3, rows: vec![], phase: vec![(4, vec![0, 1, 2])] }));
}

/// Smallest number of coordinates that, booked first, make the presentation AQ.
fn min_coordinate_booking(p: &Pres) -> usize {
    for k in 0..=p.n {
        for subset in 0u32..(1 << p.n) {
            if subset.count_ones() as usize != k {
                continue;
            }
            let order: Vec<usize> = (0..p.n).filter(|i| subset >> i & 1 == 1).chain((0..p.n).filter(|i| subset >> i & 1 == 0)).collect();
            let pos = |v: usize| order.iter().position(|&o| o == v).unwrap();
            let permuted = Pres {
                n: p.n,
                rows: vec![],
                phase: p.phase.iter().map(|t| (t.0, t.1.iter().map(|&v| pos(v)).collect())).collect(),
            };
            if booked_aq(k, &permuted) {
                return k;
            }
        }
    }
    unreachable!("booking every variable is always AQ")
}

#[test]
fn compare_two_disjoint_ccz_terms_need_two_booked_coordinates() {
    let two_ccz = Pres { n: 6, rows: vec![], phase: vec![(2, vec![0, 2, 3]), (2, vec![1, 4, 5])] };
    assert_eq!(min_coordinate_booking(&two_ccz), 2);
    let shared = Pres { n: 4, rows: vec![], phase: vec![(2, vec![0, 1, 2]), (2, vec![0, 1, 3])] };
    assert_eq!(min_coordinate_booking(&shared), 1, "negative control: a shared variable is one booking");
}

// ---------- Circuits: Clifford + CCZ, path sums, norms, equivalence ----------

#[derive(Clone, Copy, Debug, PartialEq)]
enum Gate {
    H(usize),
    S(usize),
    Cx(usize, usize),
    Ccz(usize, usize, usize),
}

type State = Vec<GI>;

fn index(x: &[bool]) -> usize {
    x.iter().fold(0, |acc, &b| acc * 2 + b as usize)
}

fn bn(b: bool) -> u64 {
    b as u64
}

/// Lean `applyG` on a state stored over `allVecs q` (unnormalised H).
fn apply(g: Gate, psi: &State, q: usize) -> State {
    all_vecs(q)
        .iter()
        .map(|x| {
            let at = |y: Vec<bool>| psi[index(&y)];
            let set = |j: usize, b: bool| {
                let mut y = x.clone();
                y[j] = b;
                y
            };
            match g {
                Gate::H(j) => gadd(at(set(j, false)), gmul(ipow(2 * bn(x[j])), at(set(j, true)))),
                Gate::S(j) => gmul(ipow(bn(x[j])), psi[index(x)]),
                Gate::Cx(c, t) => at(set(t, x[t] ^ x[c])),
                Gate::Ccz(a, b, c) => gmul(ipow(2 * bn(x[a]) * bn(x[b]) * bn(x[c])), psi[index(x)]),
            }
        })
        .collect()
}

fn run(circuit: &[Gate], psi: &State, q: usize) -> State {
    circuit.iter().fold(psi.clone(), |s, &g| apply(g, &s, q))
}

fn basis(x: &[bool]) -> State {
    let mut s = vec![ZERO; 1 << x.len()];
    s[index(x)] = (1, 0);
    s
}

/// An affine form over the path variables: constant plus coefficient vector (`Form`).
#[derive(Clone, Debug)]
struct Form {
    c: bool,
    coef: Vec<bool>,
}

fn fval(f: &Form, v: &[bool]) -> bool {
    f.coef.iter().zip(v).fold(f.c, |acc, (&a, &b)| acc ^ (a && b))
}

fn shift(f: &Form) -> Form {
    let mut coef = vec![false];
    coef.extend_from_slice(&f.coef);
    Form { c: f.c, coef }
}

fn fxor(f: &Form, g: &Form) -> Form {
    let len = f.coef.len().max(g.coef.len());
    Form { c: f.c ^ g.c, coef: (0..len).map(|i| get_b(&f.coef, i) ^ get_b(&g.coef, i)).collect() }
}

/// Lean `PS2` and `step2`.
struct Ps2 {
    h: usize,
    wires: Vec<Form>,
    lin: Vec<(u64, Form)>,
    quad: Vec<(Form, Form)>,
    cub: Vec<(Form, Form, Form)>,
}

fn compile(q: usize, circuit: &[Gate]) -> Ps2 {
    let mut p = Ps2 { h: 0, wires: vec![Form { c: false, coef: vec![] }; q], lin: vec![], quad: vec![], cub: vec![] };
    for &g in circuit {
        match g {
            Gate::S(j) => p.lin.insert(0, (1, p.wires[j].clone())),
            Gate::Cx(c, t) => p.wires[t] = fxor(&p.wires[t], &p.wires[c]),
            Gate::Ccz(a, b, c) => p.cub.insert(0, (p.wires[a].clone(), p.wires[b].clone(), p.wires[c].clone())),
            Gate::H(j) => {
                let old = shift(&p.wires[j]);
                p.h += 1;
                p.wires = p.wires.iter().map(shift).collect();
                p.wires[j] = Form { c: false, coef: vec![true] };
                p.lin = p.lin.iter().map(|t| (t.0, shift(&t.1))).collect();
                p.quad = p.quad.iter().map(|t| (shift(&t.0), shift(&t.1))).collect();
                p.quad.insert(0, (old, Form { c: false, coef: vec![true] }));
                p.cub = p.cub.iter().map(|t| (shift(&t.0), shift(&t.1), shift(&t.2))).collect();
            }
        }
    }
    p
}

fn val2(p: &Ps2, x: &[bool]) -> GI {
    all_vecs(p.h).iter().fold(ZERO, |acc, v| {
        if p.wires.iter().zip(x).any(|(w, &b)| fval(w, v) != b) {
            return acc;
        }
        let phase = p.lin.iter().map(|t| t.0 * bn(fval(&t.1, v))).sum::<u64>()
            + p.quad.iter().map(|t| 2 * bn(fval(&t.0, v)) * bn(fval(&t.1, v))).sum::<u64>()
            + p.cub.iter().map(|t| 2 * bn(fval(&t.0, v)) * bn(fval(&t.1, v)) * bn(fval(&t.2, v))).sum::<u64>();
        gadd(acc, ipow(phase))
    })
}

fn random_circuit(rng: &mut Rng, q: usize, len: usize, with_ccz: bool) -> Vec<Gate> {
    (0..len)
        .map(|_| loop {
            let a = rng.below(q as u64) as usize;
            let b = rng.below(q as u64) as usize;
            let c = rng.below(q as u64) as usize;
            match rng.below(if with_ccz { 4 } else { 3 }) {
                0 => break Gate::H(a),
                1 => break Gate::S(a),
                2 if a != b => break Gate::Cx(a, b),
                3 if a != b && b != c && a != c => break Gate::Ccz(a, b, c),
                _ => {}
            }
        })
        .collect()
}

#[test]
fn compiled_path_sum_equals_the_run_and_books_one_entry_per_ccz() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    for trial in 0..400 {
        let q = 1 + rng.below(3) as usize;
        let with_ccz = q == 3 && trial % 2 == 0;
        let len = 1 + rng.below(7) as usize;
        let circuit = random_circuit(&mut rng, q, len, with_ccz);
        let p = compile(q, &circuit);
        let ccz = circuit.iter().filter(|g| matches!(g, Gate::Ccz(..))).count();
        assert_eq!(p.cub.len(), ccz, "ccz_book_count");
        let state = run(&circuit, &basis(&vec![false; q]), q);
        for x in all_vecs(q) {
            assert_eq!(state[index(&x)], val2(&p, &x), "run_eq_psVal / ccz_amplitude for {circuit:?} at {x:?}");
        }
    }
}

fn nsum(s: &State) -> i64 {
    s.iter().map(|a| a.0 * a.0 + a.1 * a.1).sum()
}

#[test]
fn unnormalised_run_scales_the_norm_by_two_per_hadamard() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    for _ in 0..300 {
        let q = 3;
        let len = 1 + rng.below(6) as usize;
        let circuit = random_circuit(&mut rng, q, len, true);
        let hs = circuit.iter().filter(|g| matches!(g, Gate::H(_))).count() as u32;
        let psi: State = (0..1 << q).map(|_| (rng.below(5) as i64 - 2, rng.below(5) as i64 - 2)).collect();
        assert_eq!(nsum(&run(&circuit, &psi, q)), 2i64.pow(hs) * nsum(&psi), "run_norm");
    }
}

/// The map of a circuit as the matrix `entry C (x, y) = run C (basis x) y`.
fn matrix(circuit: &[Gate], q: usize) -> Vec<GI> {
    all_vecs(q).iter().flat_map(|x| run(circuit, &basis(x), q)).collect()
}

/// Equal up to a nonzero scalar: `a * M1 = b * M2` for some nonzero a, b in Z[i].
fn proj_equiv(q: usize, c1: &[Gate], c2: &[Gate]) -> bool {
    let (m1, m2) = (matrix(c1, q), matrix(c2, q));
    if m1.iter().all(|&e| e == ZERO) {
        return false;
    }
    (0..m1.len()).all(|i| (0..m1.len()).all(|j| gmul(m1[i], m2[j]) == gmul(m1[j], m2[i])))
        && m1.iter().zip(&m2).all(|(a, b)| (*a == ZERO) == (*b == ZERO))
}

#[test]
fn map_equivalence_fixtures() {
    use Gate::*;
    assert!(proj_equiv(1, &[H(0), H(0)], &[]), "hh_id_U");
    assert!(proj_equiv(1, &[H(0), S(0), H(0), S(0), H(0), S(0)], &[]), "sh3_id_U");
    assert!(!proj_equiv(1, &[S(0)], &[]), "s_vs_id_U");
    assert!(proj_equiv(3, &[Ccz(0, 1, 2), Ccz(0, 1, 2)], &[]), "CCZ squared");
    assert!(!proj_equiv(3, &[Ccz(0, 1, 2)], &[]), "negative control: CCZ is not the identity");
    assert!(proj_equiv(2, &[Cx(0, 1), Cx(1, 0), Cx(0, 1)], &[Cx(1, 0), Cx(0, 1), Cx(1, 0)]), "swap");
    assert!(!proj_equiv(2, &[Cx(0, 1)], &[Cx(1, 0)]));
}

// ---------- Checked: typed verdicts that refuse malformed circuits ----------

/// Lean `CCZCompiler.gateOK`: every wire in range, CX and CCZ on distinct wires.
fn gate_ok(q: usize, g: Gate) -> bool {
    match g {
        Gate::H(j) | Gate::S(j) => j < q,
        Gate::Cx(c, t) => c < q && t < q && c != t,
        Gate::Ccz(a, b, c) => a < q && b < q && c < q && a != b && b != c && a != c,
    }
}

#[derive(Debug, PartialEq)]
enum Verdict {
    Invalid,
    Equivalent,
    Inequivalent,
}

/// Lean `Checked.guard` applied to the scalar-equivalence test.
fn checked_equiv(q: usize, c1: &[Gate], c2: &[Gate]) -> Verdict {
    if !(c1.iter().all(|&g| gate_ok(q, g)) && c2.iter().all(|&g| gate_ok(q, g))) {
        return Verdict::Invalid;
    }
    if proj_equiv(q, c1, c2) {
        Verdict::Equivalent
    } else {
        Verdict::Inequivalent
    }
}

#[test]
fn checked_wrappers_refuse_malformed_circuits() {
    use Gate::*;
    assert_eq!(checked_equiv(1, &[Ccz(0, 0, 0)], &[]), Verdict::Invalid, "malformed_ccz_invalid");
    assert_eq!(checked_equiv(1, &[H(1)], &[]), Verdict::Invalid, "out_of_range_invalid");
    assert_eq!(checked_equiv(2, &[], &[Cx(1, 1)]), Verdict::Invalid, "the second circuit is checked too");
    assert_eq!(checked_equiv(1, &[H(0), H(0)], &[]), Verdict::Equivalent, "checked_hh");
    assert_eq!(checked_equiv(1, &[S(0)], &[]), Verdict::Inequivalent, "checked_s_not_id");
    assert_eq!(checked_equiv(3, &[Ccz(0, 1, 2), Ccz(0, 1, 2)], &[]), Verdict::Equivalent, "checked_ccz_sq");
    assert_eq!(checked_equiv(3, &[Ccz(0, 1, 2)], &[]), Verdict::Inequivalent, "checked_ccz_not_id");
}
