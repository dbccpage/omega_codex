//! Finite computation: what three readouts and one L1 repair cost carry about relative
//! phase, on Gaussian-integer amplitude pairs and on roots of unity of order 6 and 12.
//!
//! Port of the former `scripts/check_relative_phase_witness.py`. The Gaussian-integer
//! helpers, the repair-cost searches and the result record were duplicated between the two
//! Python scripts; here they are the ones of `relative_holonomy_bridge`, re-exported.
//!
//! What is computed (exact integers throughout, no floating point).
//!  1. Gaussian box. All pairs (z1, z2) of Gaussian integers with real and imaginary parts
//!     in -3..3 (7^4 = 2401 pairs). Readouts, each computed from its definition as a squared
//!     modulus: weights = (|z1|^2, |z2|^2), mix = |z1 + z2|^2, quad = |z1 + i z2|^2. Relative
//!     data: c = Re(conj(z1) z2), s = Im(conj(z1) z2).
//!     - the two laws mix = w1 + w2 + 2c and quad = w1 + w2 - 2s, pair by pair;
//!     - fibres of the report maps weights, (weights, mix), (weights, mix, quad): on how many
//!       fibres the next readout, the pair (2c, 2s), and the coordinate Re z1 take more than
//!       one value.
//!  2. Two paths, twelfth roots of unity. Amplitudes (1, zeta^k), k = 0..11, in Z[zeta_12]
//!     (basis 1, x, x^2, x^3 with x^4 = x^2 - 1). Number of distinct values over the twelve
//!     relative phases of: the branch densities, the intensity, the quadrature intensity,
//!     the lifted two-edge repair cost, the pair (intensity, quadrature), the pair (cost,
//!     orientation bit).
//!  3. Three paths, roots of unity of order N in {6, 12}. Relative phases (0, j, k), N^2
//!     pairs. Lifted three-edge repair cost by exhaustive search, against the closed form
//!     N minus the largest cyclic gap; distinct cost values, distinct intensities, and how
//!     many intensities share one cost value. For N = 6 the intensity is recomputed in the
//!     Eisenstein basis (1, omega) used by the Lean module and the two paths are compared.
//!  4. Two controls on how the Lean statements may be read. Fixed lift: for the triples
//!     (0, 0, 2) and (0, 1, 2) with the first phase lifted by one turn, the labels are
//!     (6, 0, 2) and (6, 1, 2) and the minima over the common value a alone are 6 and 5, so
//!     the equal minimum 2 of the two triples is an equality of minima over all lifts and
//!     common values together, not lift by lift. Readout fibre: the pairs (5, 5) and
//!     (3 + 4i, 3 + 4i) have the same three readouts and are not related by one of the four
//!     Gaussian units, so the three readouts do not fix the pair up to those units.
//!
//! Task, comparison class, cost measure of the repair cost. Task: on a bundle of parallel
//! paths with integer phase labels, minimise the sum of the distances |x_i - a| of the
//! labels from one common value, over the admitted common values and lifts. Comparison
//! class: all integer common values a, and all lifts x_i = k_i + N n_i of the phase labels.
//! Searched: n_i in -1..1 and a in -N..2N (the written argument that this covers every
//! integer lift and common value for labels 0 <= k_i < N is not a Lean statement). The
//! closed form N minus the largest cyclic gap is compared with this search at orders 6 and
//! 12 only. Cost measure: sum over edges of |x_i - a| in units of one N-th of a turn.
//!
//! Negative cases, each must be refused: a decoder from weights to mix; a decoder from
//! (weights, mix) to quad; a decoder from (weights, mix, quad) to Re z1; a claimed cost 1
//! for the triple (0, 0, 2) with lifts by whole turns of 6; the rule "equal cost gives
//! equal intensity" on the named triples; the rule "the two named triples have equal
//! minima over the common value under each fixed lift". One control shows the lift lattice
//! is part of the statement: with lifts by 3 (half turns) the triple (0, 0, 2) does reach
//! cost 1.
//!
//! Bound: Gaussian box -3..3; twelfth roots for two paths; orders 6 and 12 for three
//! paths; lifts n_i in -1..1; common values a in -N..2N; one named lift and one named pair
//! of Gaussian-integer pairs for the two reading controls.
//!
//! Cost of this check: "work units" = pairs, fibre visits and search steps performed (a
//! count of loop steps, reported in "cost"); it is not a bound for other sizes.
//!
//! A pass does not show: anything outside the bounds, the closed form at other orders,
//! anything about amplitudes that are not Gaussian integers or roots of unity of these
//! orders, any statement about a continuum, or that the cost is a physical action.
//!
//! Lean module: WitnessedDifference.RelativePhaseWitness (DAG node DER-173). The Lean laws
//! hold for all Gaussian integers and all integer lifts; here they are counted on a box
//! and on searched lifts.
//!
//! AuthorityEffect: None; finite integer check. Arithmetic is `i64` only.

pub use crate::relative_holonomy_bridge::{
    edge_cost, fixed_lift_minimum, gadd, gconj, gmul, gnorm, lifted_cost_search, mix, quad, rel, weights, Counts, Pair,
    RunResult, GI, LABEL, SIXTH,
};

use crate::jsonw::{self, J};
use std::collections::{BTreeMap, BTreeSet};

pub const BOX: i64 = 3;
pub const BOUND: &str = "Gaussian box -3..3 (2401 pairs); twelfth roots, two paths; orders 6 and 12, \
three paths; lifts -1..1; common values -N..2N";

fn ji(x: i64) -> J {
    J::i(x)
}
fn jl(xs: &[i64]) -> J {
    J::arr(xs.iter().map(|&x| ji(x)))
}
fn put(c: &mut Counts, k: &str, v: J) {
    c.insert(k.to_string(), v);
}

/// The counts a pass must reproduce.
pub fn expected() -> Counts {
    let ints: [(&str, i64); 34] = [
        ("box_pairs", 2401),
        ("interference_law_disagreements", 0),
        ("quadrature_law_disagreements", 0),
        ("weights_fibres", 100),
        ("weights_fibres_mix_not_constant", 81),
        ("weights_mix_fibres", 318),
        ("weights_mix_fibres_quad_not_constant", 257),
        ("three_readout_fibres", 575),
        ("three_readout_fibres_relative_data_not_constant", 0),
        ("three_readout_fibres_re_z1_not_constant", 565),
        ("relative_data_classes", 575),
        ("two_path_distinct_densities", 1),
        ("two_path_distinct_intensity", 7),
        ("two_path_distinct_quadrature", 7),
        ("two_path_distinct_cost", 7),
        ("two_path_distinct_intensity_quadrature", 12),
        ("two_path_distinct_cost_orientation", 12),
        ("two_path_cost_vs_closed_form_disagreements", 0),
        ("n6_pairs", 36),
        ("n12_pairs", 144),
        ("n6_cost_vs_closed_form_disagreements", 0),
        ("n12_cost_vs_closed_form_disagreements", 0),
        ("n6_distinct_cost", 5),
        ("n12_distinct_cost", 9),
        ("n6_distinct_intensity", 6),
        ("n12_distinct_intensity", 16),
        ("n6_max_intensities_per_cost", 2),
        ("n12_max_intensities_per_cost", 3),
        ("n6_cost_values_with_several_intensities", 1),
        ("n12_cost_values_with_several_intensities", 5),
        ("n6_eisenstein_vs_cyclotomic_disagreements", 0),
        ("half_turn_lift_cost_of_A", 1),
        ("equal_readouts_outside_unit_orbit", 1),
        ("refused_claims", 6),
    ];
    let mut c: Counts = ints.iter().map(|&(k, v)| (k.to_string(), ji(v))).collect();
    put(&mut c, "witness_A", jl(&[2, 3]));
    put(&mut c, "witness_B", jl(&[2, 4]));
    put(&mut c, "fixed_lift_minima_first_phase_one_turn", jl(&[6, 5]));
    put(&mut c, "cost", ji(191022));
    c
}

/// Map each report value to the set of decision values seen on its fibre.
pub fn fibres<R: Ord, D: Ord>(
    points: &[Pair],
    report: impl Fn(Pair) -> R,
    decision: impl Fn(Pair) -> D,
) -> BTreeMap<R, BTreeSet<D>> {
    let mut out: BTreeMap<R, BTreeSet<D>> = BTreeMap::new();
    for &p in points {
        out.entry(report(p)).or_default().insert(decision(p));
    }
    out
}

/// True when the decision is constant on every fibre of the report.
pub fn decoder_exists<R: Ord, D: Ord>(points: &[Pair], report: impl Fn(Pair) -> R, decision: impl Fn(Pair) -> D) -> bool {
    fibres(points, report, decision).values().all(|v| v.len() == 1)
}

/// The three readouts (weights, mix, quad).
pub fn r3(p: Pair) -> ((i64, i64), i64, i64) {
    (weights(p), mix(p), quad(p))
}

fn rel2(p: Pair) -> (i64, i64) {
    let (c, s) = rel(p);
    (2 * c, 2 * s)
}

fn not_constant<R: Ord, D: Ord>(f: &BTreeMap<R, BTreeSet<D>>) -> i64 {
    f.values().filter(|v| v.len() > 1).count() as i64
}

pub fn box_census(tally: &mut u64) -> (Vec<Pair>, Counts) {
    let mut pts: Vec<Pair> = Vec::new();
    for a in -BOX..=BOX {
        for b in -BOX..=BOX {
            for c in -BOX..=BOX {
                for d in -BOX..=BOX {
                    pts.push(((a, b), (c, d)));
                }
            }
        }
    }
    *tally += pts.len() as u64;
    let (mut bad_i, mut bad_q) = (0, 0);
    for &p in &pts {
        let w = weights(p);
        let (c, s) = rel(p);
        if mix(p) != w.0 + w.1 + 2 * c {
            bad_i += 1;
        }
        if quad(p) != w.0 + w.1 - 2 * s {
            bad_q += 1;
        }
    }
    let f_w = fibres(&pts, weights, mix);
    let f_wm = fibres(&pts, |p| (weights(p), mix(p)), quad);
    let f_rel = fibres(&pts, r3, rel2);
    let f_re = fibres(&pts, r3, |p| (p.0).0);
    *tally += 4 * pts.len() as u64;
    let classes: BTreeSet<((i64, i64), (i64, i64))> = pts.iter().map(|&p| (weights(p), rel(p))).collect();
    let mut c = Counts::new();
    put(&mut c, "box_pairs", ji(pts.len() as i64));
    put(&mut c, "interference_law_disagreements", ji(bad_i));
    put(&mut c, "quadrature_law_disagreements", ji(bad_q));
    put(&mut c, "weights_fibres", ji(f_w.len() as i64));
    put(&mut c, "weights_fibres_mix_not_constant", ji(not_constant(&f_w)));
    put(&mut c, "weights_mix_fibres", ji(f_wm.len() as i64));
    put(&mut c, "weights_mix_fibres_quad_not_constant", ji(not_constant(&f_wm)));
    put(&mut c, "three_readout_fibres", ji(f_rel.len() as i64));
    put(&mut c, "three_readout_fibres_relative_data_not_constant", ji(not_constant(&f_rel)));
    put(&mut c, "three_readout_fibres_re_z1_not_constant", ji(not_constant(&f_re)));
    put(&mut c, "relative_data_classes", ji(classes.len() as i64));
    (pts, c)
}

// ---------------------------------------------------------- Z[zeta_12], x^4 = x^2 - 1
/// An element of Z[zeta_12] in the basis 1, x, x^2, x^3.
pub type C12 = [i64; 4];

pub fn cmul(u: C12, v: C12) -> C12 {
    let mut c = [0i64; 7];
    for (i, a) in u.iter().enumerate() {
        for (j, b) in v.iter().enumerate() {
            c[i + j] += a * b;
        }
    }
    for d in [6, 5, 4] {
        c[d - 2] += c[d];
        c[d - 4] -= c[d];
        c[d] = 0;
    }
    [c[0], c[1], c[2], c[3]]
}

pub fn cadd(u: C12, v: C12) -> C12 {
    [u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3]]
}

pub const ONE: C12 = [1, 0, 0, 0];
pub const X: C12 = [0, 1, 0, 0];

pub fn zeta12(k: i64) -> C12 {
    let mut out = ONE;
    for _ in 0..k.rem_euclid(12) {
        out = cmul(out, X);
    }
    out
}

/// |sum of zeta_12^k|^2 as an element of Z[zeta_12]; real, so of the form p + q sqrt 3.
/// Panics if the computed value is not of that form.
pub fn intensity12(ks: &[i64]) -> C12 {
    let (mut s, mut t) = ([0i64; 4], [0i64; 4]);
    for &k in ks {
        s = cadd(s, zeta12(k));
        t = cadd(t, zeta12(-k));
    }
    let v = cmul(s, t);
    assert!(v[2] == 0 && v[1] == -2 * v[3], "intensity is not of the form p + q sqrt 3");
    v
}

// ------------------------------------------------------ Eisenstein basis (1, omega)
pub fn enorm(z: (i64, i64)) -> i64 {
    z.0 * z.0 - z.0 * z.1 + z.1 * z.1
}

pub fn intensity6_eisenstein(ks: &[i64]) -> i64 {
    let a: i64 = ks.iter().map(|k| SIXTH[k.rem_euclid(6) as usize].0).sum();
    let b: i64 = ks.iter().map(|k| SIXTH[k.rem_euclid(6) as usize].1).sum();
    enorm((a, b))
}

// ---------------------------------------------------------------- repair cost
/// The closed form: n minus the largest cyclic gap of the residues.
pub fn lifted_cost_closed(ks: &[i64], n: i64) -> i64 {
    let mut pts: Vec<i64> = ks.iter().map(|k| k.rem_euclid(n)).collect();
    pts.sort();
    let mut gaps: Vec<i64> = pts.windows(2).map(|w| w[1] - w[0]).collect();
    gaps.push(pts[0] + n - pts[pts.len() - 1]);
    n - gaps.into_iter().max().expect("at least one gap")
}

pub fn two_path_census(tally: &mut u64) -> Counts {
    let mut dens = BTreeSet::new();
    let mut inten = BTreeSet::new();
    let mut quadr = BTreeSet::new();
    let mut cost = BTreeSet::new();
    let mut iq = BTreeSet::new();
    let mut co = BTreeSet::new();
    let mut bad = 0;
    for k in 0..12i64 {
        let d = (cmul(zeta12(0), zeta12(0)), cmul(zeta12(k), zeta12(-k)));
        let i_k = intensity12(&[0, k]);
        let q_k = intensity12(&[0, k + 3]);
        let c_k = lifted_cost_search(&[0, k], 12, tally, None);
        if c_k != k.min(12 - k) || c_k != lifted_cost_closed(&[0, k], 12) {
            bad += 1;
        }
        let bit = if k == 0 || k == 6 {
            0
        } else if k < 6 {
            1
        } else {
            -1
        };
        dens.insert(d);
        inten.insert(i_k);
        quadr.insert(q_k);
        cost.insert(c_k);
        iq.insert((i_k, q_k));
        co.insert((c_k, bit));
    }
    let mut c = Counts::new();
    put(&mut c, "two_path_distinct_densities", ji(dens.len() as i64));
    put(&mut c, "two_path_distinct_intensity", ji(inten.len() as i64));
    put(&mut c, "two_path_distinct_quadrature", ji(quadr.len() as i64));
    put(&mut c, "two_path_distinct_cost", ji(cost.len() as i64));
    put(&mut c, "two_path_distinct_intensity_quadrature", ji(iq.len() as i64));
    put(&mut c, "two_path_distinct_cost_orientation", ji(co.len() as i64));
    put(&mut c, "two_path_cost_vs_closed_form_disagreements", ji(bad));
    c
}

/// `n` must divide 12.
pub fn three_path_census(n: i64, tally: &mut u64) -> Counts {
    let unit = 12 / n;
    let (mut bad, mut eis_bad) = (0, 0);
    let mut by_cost: BTreeMap<i64, BTreeSet<C12>> = BTreeMap::new();
    let mut intens: BTreeSet<C12> = BTreeSet::new();
    for j in 0..n {
        for k in 0..n {
            let ks = [0, j, k];
            let c = lifted_cost_search(&ks, n, tally, None);
            if c != lifted_cost_closed(&ks, n) {
                bad += 1;
            }
            let v = intensity12(&ks.map(|t| unit * t));
            if n == 6 && v != [intensity6_eisenstein(&ks), 0, 0, 0] {
                eis_bad += 1;
            }
            intens.insert(v);
            by_cost.entry(c).or_default().insert(v);
        }
    }
    let mut out = Counts::new();
    put(&mut out, &format!("n{n}_pairs"), ji(n * n));
    put(&mut out, &format!("n{n}_cost_vs_closed_form_disagreements"), ji(bad));
    put(&mut out, &format!("n{n}_distinct_cost"), ji(by_cost.len() as i64));
    put(&mut out, &format!("n{n}_distinct_intensity"), ji(intens.len() as i64));
    put(
        &mut out,
        &format!("n{n}_max_intensities_per_cost"),
        ji(by_cost.values().map(|v| v.len()).max().unwrap_or(0) as i64),
    );
    put(
        &mut out,
        &format!("n{n}_cost_values_with_several_intensities"),
        ji(by_cost.values().filter(|v| v.len() > 1).count() as i64),
    );
    if n == 6 {
        put(&mut out, "n6_eisenstein_vs_cyclotomic_disagreements", ji(eis_bad));
    }
    out
}

/// Accept a claimed minimum only if the exhaustive search returns it.
pub fn verify_cost_claim(ks: &[i64], n: i64, claimed: i64, tally: &mut u64, lift: Option<i64>) -> bool {
    lifted_cost_search(ks, n, tally, lift) == claimed
}

/// Outcome of the valid controls, the six negative cases and the two reading controls.
pub struct Controls {
    pub control_ok: bool,
    pub negatives_refused: bool,
    pub counts: Counts,
}

pub fn controls(pts: &[Pair], tally: &mut u64) -> Controls {
    let mut out = Counts::new();
    let mut refused = 0;
    let (a_triple, b_triple) = ([0i64, 0, 2], [0i64, 1, 2]);
    let ca = lifted_cost_search(&a_triple, 6, tally, None);
    let cb = lifted_cost_search(&b_triple, 6, tally, None);
    let (ia, ib) = (intensity6_eisenstein(&a_triple), intensity6_eisenstein(&b_triple));
    put(&mut out, "witness_A", jl(&[ca, ia]));
    put(&mut out, "witness_B", jl(&[cb, ib]));
    // valid controls: the attained common values of the Lean statements
    let control_ok = edge_cost(&a_triple, 0) == 2
        && edge_cost(&b_triple, 1) == 2
        && verify_cost_claim(&a_triple, 6, 2, tally, None)
        && verify_cost_claim(&b_triple, 6, 2, tally, None)
        && decoder_exists(pts, r3, rel2);
    *tally += pts.len() as u64;
    // negative 1: a decoder from weights to mix, on the named pair (1, 1), (1, -1)
    let (p, q): (Pair, Pair) = (((1, 0), (1, 0)), ((1, 0), (-1, 0)));
    if weights(p) == weights(q) && mix(p) != mix(q) && !decoder_exists(pts, weights, mix) {
        refused += 1;
    }
    // negative 2: a decoder from (weights, mix) to quad, on the Lean pair
    let (p, q): (Pair, Pair) = (((3, 4), (5, 0)), ((3, -4), (5, 0)));
    if (weights(p), mix(p)) == (weights(q), mix(q))
        && quad(p) != quad(q)
        && !decoder_exists(pts, |t| (weights(t), mix(t)), quad)
    {
        refused += 1;
    }
    // negative 3: a decoder from the three readouts to Re z1, on (1, 1), (i, i)
    let (p, q): (Pair, Pair) = (((1, 0), (1, 0)), ((0, 1), (0, 1)));
    if r3(p) == r3(q) && (p.0).0 != (q.0).0 && !decoder_exists(pts, r3, |t| (t.0).0) {
        refused += 1;
    }
    *tally += 3 * pts.len() as u64;
    // negative 4: a claimed cost 1 for (0, 0, 2) with lifts by whole turns
    if !verify_cost_claim(&a_triple, 6, 1, tally, None) {
        refused += 1;
    }
    // negative 5: the rule "equal cost gives equal intensity"
    if ca == cb && ia != ib {
        refused += 1;
    }
    // negative 6: the rule "equal minima over the common value under each fixed lift".
    // First phase lifted by one turn: labels (6, 0, 2) and (6, 1, 2).
    let fa = fixed_lift_minimum(&[a_triple[0] + 6, a_triple[1], a_triple[2]], tally);
    let fb = fixed_lift_minimum(&[b_triple[0] + 6, b_triple[1], b_triple[2]], tally);
    put(&mut out, "fixed_lift_minima_first_phase_one_turn", jl(&[fa, fb]));
    if ca == cb && fa != fb {
        refused += 1;
    }
    put(&mut out, "refused_claims", ji(refused));
    // reading control: equal three readouts on two pairs outside one orbit of the four
    // Gaussian units (they differ by the common phase (3 + 4i)/5, which is not in the carrier)
    let (p, q): (Pair, Pair) = (((5, 0), (5, 0)), ((3, 4), (3, 4)));
    let orbit: Vec<Pair> = [(1, 0), (0, 1), (-1, 0), (0, -1)].iter().map(|&u| (gmul(u, p.0), gmul(u, p.1))).collect();
    put(&mut out, "equal_readouts_outside_unit_orbit", ji((r3(p) == r3(q) && !orbit.contains(&q)) as i64));
    *tally += 2;
    // the lift lattice is part of the statement: half-turn lifts reach cost 1
    put(&mut out, "half_turn_lift_cost_of_A", ji(lifted_cost_search(&a_triple, 6, tally, Some(3))));
    Controls { control_ok, negatives_refused: refused == 6, counts: out }
}

pub fn run_checks(expected: &Counts) -> RunResult {
    let mut tally = 0u64;
    let (pts, mut counts) = box_census(&mut tally);
    counts.extend(two_path_census(&mut tally));
    for n in [6, 12] {
        counts.extend(three_path_census(n, &mut tally));
    }
    let ctl = controls(&pts, &mut tally);
    counts.extend(ctl.counts);
    put(&mut counts, "cost", J::i(tally));
    RunResult::compare(counts, expected, ctl.control_ok, ctl.negatives_refused, BOUND)
}

/// The two output lines (JSON with sorted keys, then PASS or FAIL) and the exit status.
pub fn report(res: &RunResult) -> (String, i32) {
    let opts = jsonw::Opts { indent: None, ensure_ascii: true, sort_keys: true };
    let text = format!("{}\n{}", jsonw::dumps(&res.to_json(), opts), if res.ok { "PASS" } else { "FAIL" });
    (text, if res.ok { 0 } else { 1 })
}

/// Takes no flags (arguments are ignored, as in the Python script).
pub fn main(_args: &[String]) -> i32 {
    let (text, code) = report(&run_checks(&expected()));
    println!("{text}");
    code
}
