//! Exact zero-float mainline integration replay for Slice 3 (`DER-16579`):
//! `fm/lean/Math/WitnessedDifference/JointLorentzianCausalSpinor.lean`.
//!
//! Replays the shared 1+3 simplicial interval table (`lSq`), 24 pentachora with Sylvester `(3, 1)`
//! Lorentzian inertia checks and `(2, 2)` / lapse-tilt / asymmetric-table hostile rejections,
//! cover-compatible order-4 `Spin2LiftState` / `traverseSpin` transitions and 1-bit sheet
//! report descent, `proper_image` joint obstruction in `SR x GR x QM`, and mainline
//! source/receipt/DAG `holds_on` binding.

use codex_check_common::{repo_root, sha256_hex};
use num_rational::Ratio;
use serde_json::Value;
use std::collections::BTreeSet;

type Q = Ratio<i128>;

fn q(n: i128, d: i128) -> Q {
    Q::new(n, d)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Site {
    A,
    B,
    Rim(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Vertex {
    hi: bool,
    site: Site,
}

fn lo(site: Site) -> Vertex {
    Vertex { hi: false, site }
}

fn hi(site: Site) -> Vertex {
    Vertex { hi: true, site }
}

fn all_sites() -> Vec<Site> {
    let mut out = vec![Site::A, Site::B];
    for i in 0..6 {
        out.push(Site::Rim(i));
    }
    out
}

fn all_vertices() -> Vec<Vertex> {
    let mut out = Vec::new();
    for s in all_sites() {
        out.push(lo(s));
    }
    for s in all_sites() {
        out.push(hi(s));
    }
    out
}

fn ordered_site(i: usize, j: usize) -> Site {
    let nxt = (i + 1) % 6;
    match j {
        0 => Site::Rim(if i < nxt { i } else { nxt }),
        1 => Site::Rim(if i < nxt { nxt } else { i }),
        2 => Site::A,
        _ => Site::B,
    }
}

fn cell(i: usize, cut: usize, j: usize) -> Vertex {
    if j <= cut {
        lo(ordered_site(i, j))
    } else {
        hi(ordered_site(i, j - 1))
    }
}

#[derive(Clone)]
struct SimplicialLoop {
    entries: Vec<((bool, usize), (bool, usize), Q)>,
}

fn site_idx(s: Site) -> usize {
    match s {
        Site::A => 0,
        Site::B => 1,
        Site::Rim(i) => 2 + i,
    }
}

fn site_from_idx(idx: usize) -> Site {
    match idx {
        0 => Site::A,
        1 => Site::B,
        i => Site::Rim(i - 2),
    }
}

impl SimplicialLoop {
    fn from_fn<F: Fn(Vertex, Vertex) -> Q>(f: F) -> Self {
        let mut entries = Vec::new();
        for x in all_vertices() {
            for y in all_vertices() {
                entries.push(((x.hi, site_idx(x.site)), (y.hi, site_idx(y.site)), f(x, y)));
            }
        }
        Self { entries }
    }

    fn l_sq(&self, x: Vertex, y: Vertex) -> Q {
        let kx = (x.hi, site_idx(x.site));
        let ky = (y.hi, site_idx(y.site));
        self.entries
            .iter()
            .find(|(a, b, _)| *a == kx && *b == ky)
            .map(|(_, _, v)| *v)
            .expect("vertex pair must exist")
    }

    fn with_sym_edge(&self, u: Vertex, v: Vertex, val: Q) -> Self {
        let ku = (u.hi, site_idx(u.site));
        let kv = (v.hi, site_idx(v.site));
        let entries = self
            .entries
            .iter()
            .map(|&(a, b, old)| {
                if (a == ku && b == kv) || (a == kv && b == ku) {
                    (a, b, val)
                } else {
                    (a, b, old)
                }
            })
            .collect();
        Self { entries }
    }

    fn with_raw_edge(&self, u: Vertex, v: Vertex, val: Q) -> Self {
        let ku = (u.hi, site_idx(u.site));
        let kv = (v.hi, site_idx(v.site));
        let entries = self
            .entries
            .iter()
            .map(|&(a, b, old)| if a == ku && b == kv { (a, b, val) } else { (a, b, old) })
            .collect();
        Self { entries }
    }
}

fn radial_sq(link: &[Q; 6], u: Site, v: Site) -> Q {
    match (u, v) {
        (Site::Rim(i), Site::Rim(j)) => {
            if i == j {
                q(0, 1)
            } else if (i + 1) % 6 == j {
                link[i]
            } else if (j + 1) % 6 == i {
                link[j]
            } else {
                q(0, 1)
            }
        }
        (Site::Rim(_), _) | (_, Site::Rim(_)) => q(1, 1),
        _ => q(0, 1),
    }
}

fn z_base(s: Site) -> Q {
    match s {
        Site::B => q(1, 1),
        _ => q(0, 1),
    }
}

fn link_sq(bent: bool) -> [Q; 6] {
    if bent {
        [q(2, 1); 6]
    } else {
        [q(4, 5), q(2, 5), q(2, 1), q(4, 5), q(2, 5), q(2, 1)]
    }
}

fn sandwich<L: Fn(Site) -> Q, Z: Fn(Site) -> Q>(link: [Q; 6], lapse: L, shift_z: Z) -> SimplicialLoop {
    let t_of = |x: Vertex| if x.hi { lapse(x.site) } else { q(0, 1) };
    let z_of = |x: Vertex| z_base(x.site) + if x.hi { shift_z(x.site) } else { q(0, 1) };
    SimplicialLoop::from_fn(|x, y| {
        let dz = z_of(x) - z_of(y);
        let dt = t_of(x) - t_of(y);
        radial_sq(&link, x.site, y.site) + dz * dz - dt * dt
    })
}

fn uniform(bent: bool, late: bool) -> SimplicialLoop {
    let l = if late { q(2, 1) } else { q(1, 1) };
    sandwich(link_sq(bent), |_| l, |_| q(0, 1))
}

fn tilted() -> SimplicialLoop {
    sandwich(
        link_sq(false),
        |s| match s {
            Site::Rim(_) => q(3, 1),
            _ => q(1, 1),
        },
        |_| q(0, 1),
    )
}

fn shifted() -> SimplicialLoop {
    sandwich(link_sq(true), |_| q(5, 1), |_| q(3, 1))
}

fn gram2(k: &SimplicialLoop, o: Vertex, x: Vertex, y: Vertex) -> Q {
    k.l_sq(o, x) + k.l_sq(o, y) - k.l_sq(x, y)
}

fn minor3(m: &[[Q; 3]; 3]) -> Q {
    m[0][0] * (m[1][1] * m[2][2] - m[2][1] * m[1][2])
        - m[1][0] * (m[0][1] * m[2][2] - m[2][1] * m[0][2])
        + m[2][0] * (m[0][1] * m[1][2] - m[1][1] * m[0][2])
}

fn det4(m: &[[Q; 4]; 4]) -> Q {
    let c123 = minor3(&[
        [m[1][1], m[1][2], m[1][3]],
        [m[2][1], m[2][2], m[2][3]],
        [m[3][1], m[3][2], m[3][3]],
    ]);
    let c023 = minor3(&[
        [m[1][0], m[1][2], m[1][3]],
        [m[2][0], m[2][2], m[2][3]],
        [m[3][0], m[3][2], m[3][3]],
    ]);
    let c013 = minor3(&[
        [m[1][0], m[1][1], m[1][3]],
        [m[2][0], m[2][1], m[2][3]],
        [m[3][0], m[3][1], m[3][3]],
    ]);
    let c012 = minor3(&[
        [m[1][0], m[1][1], m[1][2]],
        [m[2][0], m[2][1], m[2][2]],
        [m[3][0], m[3][1], m[3][2]],
    ]);
    m[0][0] * c123 - m[0][1] * c023 + m[0][2] * c013 - m[0][3] * c012
}

fn cell_leading_minors(k: &SimplicialLoop, i: usize, cut: usize) -> (Q, Q, Q, Q) {
    let o = cell(i, cut, 0);
    let vs = [cell(i, cut, 1), cell(i, cut, 2), cell(i, cut, 3), cell(i, cut, 4)];
    let mut m = [[q(0, 1); 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            m[r][c] = gram2(k, o, vs[r], vs[c]);
        }
    }
    let d1 = m[0][0];
    let d2 = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    let d3 = minor3(&[
        [m[0][0], m[0][1], m[0][2]],
        [m[1][0], m[1][1], m[1][2]],
        [m[2][0], m[2][1], m[2][2]],
    ]);
    let d4 = det4(&m);
    (d1, d2, d3, d4)
}

fn is_lorentz_31_minors(d1: Q, d2: Q, d3: Q, d4: Q) -> bool {
    let neg_count = usize::from(d1 < q(0, 1))
        + usize::from(d1 * d2 < q(0, 1))
        + usize::from(d2 * d3 < q(0, 1))
        + usize::from(d3 * d4 < q(0, 1));
    d1 != q(0, 1) && d2 != q(0, 1) && d3 != q(0, 1) && d4 < q(0, 1) && neg_count == 1
}

fn is_symmetric_zero_diag(k: &SimplicialLoop) -> bool {
    let verts = all_vertices();
    verts.iter().all(|&x| {
        k.l_sq(x, x) == q(0, 1) && verts.iter().all(|&y| k.l_sq(x, y) == k.l_sq(y, x))
    })
}

fn has_timelike_tracks(k: &SimplicialLoop) -> bool {
    all_sites().iter().all(|&s| -k.l_sq(lo(s), hi(s)) > q(0, 1))
}

fn is_spacelike_slice(k: &SimplicialLoop) -> bool {
    for &t in &[false, true] {
        let o = Vertex { hi: t, site: Site::A };
        let b = Vertex { hi: t, site: Site::B };
        for i in 0..6 {
            let u = Vertex { hi: t, site: Site::Rim(i) };
            let v = Vertex { hi: t, site: Site::Rim((i + 1) % 6) };
            let a = gram2(k, o, b, b);
            let b_uv = gram2(k, o, b, u);
            let c = gram2(k, o, b, v);
            let d = gram2(k, o, u, u);
            let e = gram2(k, o, u, v);
            let f = gram2(k, o, v, v);
            if !(a > q(0, 1)
                && a * d - b_uv * b_uv > q(0, 1)
                && minor3(&[[a, b_uv, c], [b_uv, d, e], [c, e, f]]) > q(0, 1))
            {
                return false;
            }
        }
    }
    true
}

fn has_lorentzian_cells(k: &SimplicialLoop) -> bool {
    (0..6).all(|i| {
        (0..4).all(|cut| {
            let (d1, d2, d3, d4) = cell_leading_minors(k, i, cut);
            is_lorentz_31_minors(d1, d2, d3, d4)
        })
    })
}

fn cos_sector(k: &SimplicialLoop, i: usize) -> Q {
    let g2 = gram2(k, lo(Site::A), lo(Site::Rim(i)), lo(Site::Rim((i + 1) % 6)));
    if g2 == q(0, 1) {
        q(0, 1)
    } else if g2 == q(6, 5) {
        q(3, 5)
    } else if g2 == q(8, 5) {
        q(4, 5)
    } else {
        g2 / q(2, 1)
    }
}

fn sin_sector(c: Q) -> Q {
    if c == q(0, 1) {
        q(1, 1)
    } else if c == q(3, 5) {
        q(4, 5)
    } else if c == q(4, 5) {
        q(3, 5)
    } else {
        q(0, 1)
    }
}

fn star_ok(k: &SimplicialLoop) -> bool {
    let b = lo(Site::B);
    let h = hi(Site::B);
    let o = lo(Site::A);
    if !(gram2(k, o, b, b) * gram2(k, o, h, h) - gram2(k, o, b, h) * gram2(k, o, b, h) < q(0, 1)) {
        return false;
    }
    (0..6).all(|i| {
        let u = lo(Site::Rim(i));
        let c = cos_sector(k, i);
        let s = sin_sector(c);
        gram2(k, o, b, u) == q(0, 1)
            && gram2(k, o, h, u) == q(0, 1)
            && gram2(k, o, u, u) == q(2, 1)
            && s > q(0, 1)
            && c * c + s * s == q(1, 1)
    })
}

fn pm(u: (Q, Q), v: (Q, Q)) -> (Q, Q) {
    (u.0 * v.0 - u.1 * v.1, u.1 * v.0 + u.0 * v.1)
}

fn cover(s: (Q, Q)) -> (Q, Q) {
    pm(s, s)
}

fn turn(k: &SimplicialLoop) -> (Q, Q) {
    let f = |i| {
        let c = cos_sector(k, i);
        (c, -sin_sector(c))
    };
    pm(pm(pm(f(0), f(1)), f(2)), pm(pm(f(3), f(4)), f(5)))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HingeStar6 {
    Equilateral,
    Flat,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Spin2LiftState {
    star: HingeStar6,
    base_neg: bool,
    sheet_bit: bool,
}

fn step_lift(s: HingeStar6) -> (Q, Q) {
    match s {
        HingeStar6::Equilateral => (q(0, 1), q(1, 1)),
        HingeStar6::Flat => (q(1, 1), q(0, 1)),
    }
}

fn spin_amp(x: Spin2LiftState) -> (Q, Q) {
    match (x.base_neg, x.sheet_bit) {
        (false, false) => (q(1, 1), q(0, 1)),
        (true, false) => (q(0, 1), q(1, 1)),
        (false, true) => (q(-1, 1), q(0, 1)),
        (true, true) => (q(0, 1), q(-1, 1)),
    }
}

fn base_vec(x: Spin2LiftState) -> (Q, Q) {
    if x.base_neg {
        (q(-1, 1), q(0, 1))
    } else {
        (q(1, 1), q(0, 1))
    }
}

fn traverse_spin(x: Spin2LiftState) -> Spin2LiftState {
    match x.star {
        HingeStar6::Flat => x,
        HingeStar6::Equilateral => Spin2LiftState {
            star: x.star,
            base_neg: !x.base_neg,
            sheet_bit: if x.base_neg { !x.sheet_bit } else { x.sheet_bit },
        },
    }
}

fn weight(u: (Q, Q)) -> Q {
    u.0 * u.0 + u.1 * u.1
}

fn spin_readout_num4(x: Spin2LiftState) -> Q {
    let a = spin_amp(x);
    weight((q(1, 1) + a.0, a.1))
}

#[test]
fn shared_1p3_cauchy_sandwich_24_cell_inertia_and_hostile_rejections() {
    for bent in [false, true] {
        for late in [false, true] {
            let k = uniform(bent, late);
            assert!(is_symmetric_zero_diag(&k));
            assert!(has_timelike_tracks(&k));
            assert!(is_spacelike_slice(&k));
            assert!(has_lorentzian_cells(&k));
            assert!(star_ok(&k));
        }
    }

    let sh = shifted();
    assert_eq!(-sh.l_sq(lo(Site::A), hi(Site::A)), q(16, 1));
    assert!(is_symmetric_zero_diag(&sh));
    assert!(has_timelike_tracks(&sh));
    assert!(is_spacelike_slice(&sh));
    assert!(has_lorentzian_cells(&sh));

    let tlt = tilted();
    assert!(has_timelike_tracks(&tlt));
    assert_eq!(tlt.l_sq(hi(Site::A), hi(Site::Rim(0))), q(-3, 1));
    assert!(!is_spacelike_slice(&tlt));

    let tampered = uniform(true, false).with_sym_edge(lo(Site::Rim(0)), hi(Site::A), q(3, 1));
    assert!(is_symmetric_zero_diag(&tampered));
    assert!(has_timelike_tracks(&tampered));
    assert!(is_spacelike_slice(&tampered));
    assert!(star_ok(&tampered));
    assert_eq!(cell_leading_minors(&tampered, 0, 1), (q(4, 1), q(-8, 1), q(-14, 1), q(8, 1)));
    assert!(!has_lorentzian_cells(&tampered));

    // Additional hostile controls: asymmetric table and nonzero diagonal must fail table consistency.
    let asym = uniform(false, false).with_raw_edge(lo(Site::Rim(0)), hi(Site::A), q(3, 1));
    assert!(!is_symmetric_zero_diag(&asym));
    let nz_diag = uniform(false, false).with_raw_edge(lo(site_from_idx(0)), lo(site_from_idx(0)), q(1, 1));
    assert!(!is_symmetric_zero_diag(&nz_diag));
}

#[test]
fn spin2_double_cover_orbit_readouts_one_bit_bound_and_proper_image() {
    assert_eq!(cover(step_lift(HingeStar6::Equilateral)), turn(&uniform(true, false)));
    assert_eq!(cover(step_lift(HingeStar6::Flat)), turn(&uniform(false, false)));
    assert_eq!(cover(step_lift(HingeStar6::Equilateral)), turn(&uniform(true, true)));
    assert_eq!(cover(step_lift(HingeStar6::Flat)), turn(&uniform(false, true)));

    for star in [HingeStar6::Equilateral, HingeStar6::Flat] {
        for base_neg in [false, true] {
            for sheet_bit in [false, true] {
                let x = Spin2LiftState { star, base_neg, sheet_bit };
                assert_eq!(cover(spin_amp(x)), base_vec(x));
                assert_eq!(spin_amp(traverse_spin(x)), pm(step_lift(x.star), spin_amp(x)));
                let x4 = traverse_spin(traverse_spin(traverse_spin(traverse_spin(x))));
                assert_eq!(x4, x);
                let decoded = if base_vec(x) == (q(-1, 1), q(0, 1)) {
                    q(2, 1)
                } else if x.sheet_bit {
                    q(0, 1)
                } else {
                    q(4, 1)
                };
                assert_eq!(decoded, spin_readout_num4(x));
            }
        }
    }

    let x0 = Spin2LiftState { star: HingeStar6::Equilateral, base_neg: false, sheet_bit: false };
    let x1 = traverse_spin(x0);
    let x2 = traverse_spin(x1);
    let x3 = traverse_spin(x2);
    let x4 = traverse_spin(x3);
    assert_ne!(x2, x0);
    assert_eq!((x0.star, cover(spin_amp(x0))), (x2.star, cover(spin_amp(x2))));
    assert_ne!(spin_readout_num4(x0), spin_readout_num4(x2));
    assert_eq!(
        [spin_readout_num4(x0), spin_readout_num4(x1), spin_readout_num4(x2), spin_readout_num4(x3), spin_readout_num4(x4)],
        [q(4, 1), q(2, 1), q(0, 1), q(2, 1), q(4, 1)]
    );

    // Proper image in SR x GR x QM across the 4 uniform calibrations.
    let mut joint = BTreeSet::new();
    let mut srs = BTreeSet::new();
    let mut grs = BTreeSet::new();
    let mut qms = BTreeSet::new();
    for b in [false, true] {
        for l in [false, true] {
            let k = uniform(b, l);
            let sr = -k.l_sq(lo(Site::A), hi(Site::A));
            let gr = turn(&k);
            let clock_sign = if sr == q(1, 1) { q(1, 1) } else { q(-1, 1) };
            let w = pm((clock_sign, q(0, 1)), pm(gr, (q(1, 1), q(0, 1))));
            let qm = weight((q(1, 1) + w.0, w.1));
            srs.insert(sr);
            grs.insert(gr);
            qms.insert(qm);
            joint.insert((sr, gr, qm));
        }
    }
    let witness = (q(1, 1), (q(-1, 1), q(0, 1)), q(4, 1));
    assert!(srs.contains(&witness.0) && grs.contains(&witness.1) && qms.contains(&witness.2));
    assert!(!joint.contains(&witness));
}

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if block_depth > 0 {
            if ch == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
            } else if ch == '-' && next == Some('/') {
                block_depth -= 1;
                i += 2;
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if ch == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
        } else if ch == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(ch);
            i += 1;
        }
    }
    out
}

#[test]
fn mainline_lean_module_and_receipt_integrity() {
    let root = repo_root();
    let lean_rel = "fm/lean/Math/WitnessedDifference/JointLorentzianCausalSpinor.lean";
    let receipt_rel = "dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json";
    let lean_bytes = std::fs::read(root.join(lean_rel)).expect("mainline JointLorentzianCausalSpinor.lean must exist");
    let lean_src = std::str::from_utf8(&lean_bytes).expect("valid UTF-8");
    assert!(!lean_src.contains('\r'), "must use LF line endings");
    let code = strip_lean_comments(lean_src);
    assert!(code.contains("set_option autoImplicit false"));
    assert!(!code.contains("sorry") && !code.contains("Classical.choice") && !code.contains("Mathlib"));

    let receipt: Value = serde_json::from_str(
        &std::fs::read_to_string(root.join(receipt_rel)).expect("receipt JSON must exist"),
    )
    .expect("receipt JSON must parse");
    assert_eq!(receipt["verified"].as_bool(), Some(true));
    assert_eq!(receipt["source_sha256"].as_str(), Some(sha256_hex(&lean_bytes).as_str()));

    let dag: Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("dag/derivation_dag.json")).expect("derivation_dag.json"),
    )
    .expect("parse derivation_dag.json");
    let der79 = dag["nodes"]
        .as_array()
        .expect("nodes array")
        .iter()
        .find(|n| n["id"].as_str() == Some("DER-16579"))
        .expect("DER-16579 must exist in derivation_dag.json");
    let holds_on: BTreeSet<&str> = der79["holds_on"]
        .as_array()
        .expect("DER-16579.holds_on")
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let expected: BTreeSet<&str> = [
        "S0_lean_core_host",
        "metric_simplex_edge_table_terms",
        "lorentzian_interval_terms",
        "pythagorean_normal_rotation_terms",
        "hinge_orientation_gluing_terms",
        "clock_phase_calibration_terms",
    ]
    .into_iter()
    .collect();
    assert_eq!(holds_on, expected);
}
