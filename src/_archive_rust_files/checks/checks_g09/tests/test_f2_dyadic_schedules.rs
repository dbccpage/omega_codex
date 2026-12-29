//! Cofinal dyadic schedules, Archimedean Q selector, and independent rational checks.
#[path = "support/current_custody.rs"]
mod lggr_custody;
use checks_g09::lean_mutation::{gate_on, run_captured, Compiled, Harness, Mutation, TempDir};
use codex_check_common::{recorded_path, repo_root};
use std::{process::Command, sync::Once, time::Duration};

const DIR: &str = "dag/derivations/09_information/f2_dyadic_schedules";
const H: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean",
    "DyadicSchedulesMutant.lean",
);
const MUTANTS: &[Mutation] = &[
    (
        "fixed_grid_called_cofinal",
        "  partition := dyadicPartition a b hle\n  fine := dyadic_cofinal hArch a b hle",
        "  partition := fun _ => dyadicPartition a b hle 0\n  fine := dyadic_cofinal hArch a b hle",
    ),
    (
        "wrong_empty_cell_count",
        "    (dyadicPartition a b hle n).size = 0 :=",
        "    (dyadicPartition a b hle n).size = 1 :=",
    ),
    (
        "wrong_positive_cell_count",
        "    (dyadicPartition a b hle n).size = order n :=",
        "    (dyadicPartition a b hle n).size = n :=",
    ),
    (
        "bad_midpoint_offset",
        "def midVal (x y : R) : R := x + half (y - x)",
        "def midVal (x y : R) : R := x + (y - x)",
    ),
    (
        "wrong_grid_denominator",
        "def dyadicGrid (a b : R) (n k : Nat) : R :=\n  a + (k : R) * ((b - a) / (order n : R))",
        "def dyadicGrid (a b : R) (n k : Nat) : R :=\n  a + (k : R) * ((b - a) / ((n : R) + 1))",
    ),
    (
        "reversed_oriented_sign",
        "  else -(dyadicPartition y x (le_of_not_le h) n).sum (linear g)",
        "  else (dyadicPartition y x (le_of_not_le h) n).sum (linear g)",
    ),
    (
        "missing_archimedean_hypothesis",
        "theorem dyadic_cofinal (hArch : Archimedean R) (a b : Point)",
        "theorem dyadic_cofinal (hArch : True) (a b : Point)",
    ),
    (
        "weakened_archimedean_step_bound",
        "theorem dyadic_step_lt (hArch : Archimedean R) {L d : R} (hd : 0 < d) :",
        "theorem dyadic_step_lt (hArch : ∀ _x : R, ∃ n : Nat, (0 : R) ≤ ((n : Nat) : R)) {L d : R} (hd : 0 < d) :",
    ),
    (
        "wrong_mesh_formula",
        "    (dyadicPartition a b hle n).mesh = (b.val - a.val) / (order n : R) :=",
        "    (dyadicPartition a b hle n).mesh = (b.val - a.val) :=",
    ),
    (
        "swapped_refinement_direction",
        "    Refines (dyadicPartition a b hle (n + 1)) (dyadicPartition a b hle n) :=",
        "    Refines (dyadicPartition a b hle n) (dyadicPartition a b hle (n + 1)) :=",
    ),
    (
        "dyadic_error_missing_length",
        "      (b.val - a.val) * w.value ((b.val - a.val) / (order n : R)) :=",
        "      0 * w.value ((b.val - a.val) / (order n : R)) :=",
    ),
    (
        "peak_remainder_wrong_sign",
        "    (dyadicPartition a b hle n).sum (remainder peakCurve peakSlope) =\n      -(((b.val - a.val) * (b.val - a.val)) / (order n : R)) :=",
        "    (dyadicPartition a b hle n).sum (remainder peakCurve peakSlope) =\n      (((b.val - a.val) * (b.val - a.val)) / (order n : R)) :=",
    ),
    (
        "converges_reversed_endpoints",
        "    {a b : Point} (hle : a.val ≤ b.val) :\n    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear g)) (F b - F a) :=",
        "    {a b : Point} (hle : a.val ≤ b.val) :\n    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear g)) (F a - F b) :=",
    ),
    (
        "fixed_partition_cofinal_flip",
        "    ¬ (∀ d : R, 0 < d → ∃ N : Nat, ∀ n : Nat, N ≤ n → p.Fine d) :=",
        "    (∀ d : R, 0 < d → ∃ N : Nat, ∀ n : Nat, N ≤ n → p.Fine d) :=",
    ),
    (
        "bad_rat_selector_shift",
        "def rawUpperNat (a : RawRat) : Nat := (a.num / a.den + 1).toNat",
        "def rawUpperNat (a : RawRat) : Nat := (a.num / a.den).toNat",
    ),
    (
        "lt_order_weakened",
        "theorem lt_order (n : Nat) : n < order n :=",
        "theorem lt_order (n : Nat) : order n < n :=",
    ),
    (
        "oriented_affine_wrong_sign",
        "theorem oriented_dyadic_affine_exact (c k : R) (x y : Point) (n : Nat) :\n    orientedDyadicSum (fun _ => c) x y n =\n      increment (fun t : Point => c * t.val + k) x y :=",
        "theorem oriented_dyadic_affine_exact (c k : R) (x y : Point) (n : Nat) :\n    orientedDyadicSum (fun _ => c) x y n =\n      increment (fun t : Point => c * t.val + k) y x :=",
    ),
    (
        "rat_schedule_wrong_fine_bound",
        "theorem ratDyadicSchedule_cofinal (a b : UnitPoint Q) (hle : a.val ≤ b.val) {d : Q} (hd : 0 < d) :\n    ∃ N : Nat, ∀ n, N ≤ n → ((ratDyadicSchedule a b hle).partition n).Fine d :=",
        "theorem ratDyadicSchedule_cofinal (a b : UnitPoint Q) (hle : a.val ≤ b.val) {d : Q} (hd : 0 < d) :\n    ∃ N : Nat, ∀ n, N ≤ n → ((ratDyadicSchedule a b hle).partition n).Fine 0 :=",
    ),
];

const REPLAY_MANIFEST: &str = "dag/v2/receipts/f2_replay_sources/v22/f2_dyadic_schedules.json";
const ORACLE_SOURCE: &str = "fm/lean/ProofChecks/DerivationSources/N09Information/F2DyadicSchedules/OracleSuffix.lean";

fn oracle_source(root: &std::path::Path) -> Result<String, String> {
    lggr_custody::read_verified_input(root, REPLAY_MANIFEST, ORACLE_SOURCE)
}

#[test]
fn canonical_oracle_selection_has_no_historical_fallback() {
    lggr_custody::assert_oracle_selection(
        oracle_source,
        REPLAY_MANIFEST,
        ORACLE_SOURCE,
        &format!("{DIR}/OracleSuffix.lean"),
    );
}

fn read(name: &str) -> String {
    std::fs::read_to_string(recorded_path(&repo_root(), std::path::Path::new(DIR).join(name)))
        .unwrap()
        .replace("\r\n", "\n")
}
fn receipt(name: &str, text: &str) {
    if std::env::var("OMEGA_F2_DYADIC_RECORD").as_deref() == Ok("1") {
        std::fs::write(repo_root().join(DIR).join(name), text).unwrap();
    } else {
        assert_eq!(text, read(name), "{name}");
    }
}
fn command(program: &str, scratch: &std::path::Path) -> Command {
    let root = repo_root();
    let lean_path = std::env::join_paths([scratch, &root.join(".lake/build/lib/lean")]).unwrap();
    let mut c = Command::new(program);
    c.current_dir(&root)
        .env("LEAN_NUM_THREADS", "1")
        .env("LEAN_PATH", lean_path);
    c
}
static PREPARED: Once = Once::new();
fn prepare_deps(scratch: &std::path::Path) {
    PREPARED.call_once(|| {
        let mut version = command("lean", scratch);
        version.arg("--version");
        let v = run_captured(version, Some(Duration::from_secs(30)));
        assert!(
            v.ok() && v.out.starts_with("Lean (version 4.33.0,"),
            "{}",
            v.out
        );
        let mut build = command("lake", scratch);
        build.args([
            "build",
            "WitnessedDifference.F2.FundamentalCalculus",
            "WitnessedDifference.DyadicPresentation",
        ]);
        let b = run_captured(build, Some(Duration::from_secs(600)));
        assert!(b.ok(), "{}", b.out);
    });
}
fn compile_with_deps(scratch: &std::path::Path, text: &str) -> Compiled {
    let dir = TempDir::new("f2-dyadic-proof");
    let source = dir.0.join("DyadicSchedulesCheck.lean");
    std::fs::write(&source, text).unwrap();
    let mut cmd = command("lean", scratch);
    cmd.arg(&source);
    run_captured(cmd, Some(Duration::from_secs(120)))
}

#[test]
fn source_custody_and_anchors() {
    H.assert_table_well_formed(MUTANTS);
    assert_eq!(MUTANTS.len(), 18);
    if std::env::var("OMEGA_F2_DYADIC_RECORD").as_deref() == Ok("1") {
        return;
    }
    let m: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(repo_root().join(REPLAY_MANIFEST)).unwrap()).unwrap();
    assert_eq!(
        m["lggr_i_source_revision"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    assert_eq!(m["theorem_count"], 92);
    for flag in [
        "complete_f2_import",
        "lggr_deletion_eligible",
        "real_host_constructed",
        "completion_constructed",
    ] {
        assert_eq!(m[flag], false, "{flag}");
    }
    assert_eq!(m["cofinal_rat_schedule_constructed"], true);
    let mut expected: std::collections::BTreeSet<String> = [
        "atlas/archive/005_local_green_global_red_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md",
        "code/rust/checks/checks_g09/lean_mutation.rs",
        "code/rust/checks/checks_g09/textscan.rs",
        "code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs",
        "code/rust/checks/common/lib.rs",
        "fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean",
        "dag/derivations/09_information/f2_fundamental_calculus/sources.json",
        "fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean",
        "lean-toolchain",
        "dag/derivation_layout.tsv",
        "code/rust/math/directory_moves.tsv",
        "dag/derivations/lean_receipt_relocations.json",
        ORACLE_SOURCE,
        "code/rust/checks/checks_g09/tests/support/current_custody.rs",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    for name in [
        "ActivationScore",
        "AdditiveTensorCompletion",
        "ConstructiveOrderedField",
        "ConstructiveRationalHost",
        "DaggerObserverPairing",
        "DyadicPresentation",
        "FiniteHermitianization",
        "LocalCalculus",
    ] {
        expected.insert(format!("lean4/WitnessedDifference/{name}.lean"));
    }
    for name in [
        "axioms.txt",
        "theorem_types.txt",
        "comparison.tsv",
    ] {
        expected.insert(format!("{DIR}/{name}"));
    }
    expected.insert("fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean".to_owned());
    let inputs = m["inputs"].as_array().unwrap();
    let actual: std::collections::BTreeSet<_> = inputs
        .iter()
        .map(|i| {
            i["path"].as_str().unwrap().to_owned()
        })
        .collect();
    assert_eq!(actual, expected, "complete declared source closure");
    assert_eq!(actual.len(), inputs.len(), "no duplicate inputs");
    for i in inputs {
        lggr_custody::check_bytes(&repo_root(), i);
    }
}

#[test]
fn proof_receipt() {
    if !gate_on("f2_dyadic_proof_receipt") {
        return;
    }
    let scratch = TempDir::new("f2-dyadic-deps");
    prepare_deps(&scratch.0);
    let original = H.original();
    let names: Vec<_> = original
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|l| l.split_whitespace().next().unwrap())
        .collect();
    assert_eq!(names.len(), 92);
    let mut axioms = original.clone();
    let mut types = original.clone();
    for n in &names {
        axioms.push_str(&format!("\n#print axioms F2DyadicSchedules.{n}\n"));
        types.push_str(&format!("\n#check F2DyadicSchedules.{n}\n"));
    }
    let a = compile_with_deps(&scratch.0, &axioms);
    assert!(a.ok(), "{}", a.out);
    assert_eq!(a.out.lines().count(), names.len());
    for line in a.out.lines() {
        if let Some((_, ax_list)) = line.split_once(" depends on axioms: [") {
            for axiom in ax_list.strip_suffix(']').unwrap().split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Quot.sound"),
                    "unapproved axiom: {axiom}"
                );
            }
        } else {
            assert!(line.ends_with(" does not depend on any axioms"), "{line}");
        }
    }
    let t = compile_with_deps(&scratch.0, &types);
    assert!(t.ok(), "{}", t.out);
    receipt("axioms.txt", &a.out.replace("\r\n", "\n"));
    receipt("theorem_types.txt", &t.out.replace("\r\n", "\n"));
}

#[test]
fn statement_mutations() {
    H.assert_table_well_formed(MUTANTS);
    if !gate_on("statement_mutations") {
        return;
    }
    let scratch = TempDir::new("f2-dyadic-mut-deps");
    prepare_deps(&scratch.0);
    let original = H.original();
    let good = compile_with_deps(&scratch.0, &original);
    assert!(good.ok() && good.out.trim().is_empty(), "{}", good.out);
    for (label, old, new) in MUTANTS {
        let bad = compile_with_deps(&scratch.0, &original.replacen(old, new, 1));
        assert!(bad.code.is_some(), "{label}: inconclusive process failure");
        assert!(
            !bad.ok() && bad.out.contains("error"),
            "{label}: {}",
            bad.out
        );
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(i128, i128);
impl Q {
    fn new(mut n: i128, mut d: i128) -> Self {
        assert_ne!(d, 0);
        if d < 0 {
            n = n.checked_neg().unwrap();
            d = d.checked_neg().unwrap();
        }
        let (mut a, mut b) = (n.checked_abs().unwrap(), d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Self(n / a, d / a)
    }
    fn from_nat(n: usize) -> Self {
        Self(n as i128, 1)
    }
    fn add(self, q: Self) -> Self {
        Self::new(
            self.0
                .checked_mul(q.1)
                .unwrap()
                .checked_add(q.0.checked_mul(self.1).unwrap())
                .unwrap(),
            self.1.checked_mul(q.1).unwrap(),
        )
    }
    fn neg(self) -> Self {
        Self(self.0.checked_neg().unwrap(), self.1)
    }
    fn sub(self, q: Self) -> Self {
        self.add(q.neg())
    }
    fn mul(self, q: Self) -> Self {
        Self::new(
            self.0.checked_mul(q.0).unwrap(),
            self.1.checked_mul(q.1).unwrap(),
        )
    }
    fn div(self, q: Self) -> Self {
        Self::new(
            self.0.checked_mul(q.1).unwrap(),
            self.1.checked_mul(q.0).unwrap(),
        )
    }
    fn abs(self) -> Self {
        Self(self.0.checked_abs().unwrap(), self.1)
    }
    fn cmp(self, q: Self) -> std::cmp::Ordering {
        self.0
            .checked_mul(q.1)
            .unwrap()
            .cmp(&q.0.checked_mul(self.1).unwrap())
    }
    fn le(self, q: Self) -> bool {
        !self.cmp(q).is_gt()
    }
    fn text(self) -> String {
        format!("{}/{}", self.0, self.1)
    }
}

const Z: Q = Q(0, 1);
const O: Q = Q(1, 1);
const HALF: Q = Q(1, 2);

fn order(n: usize) -> usize {
    1usize << n
}
fn grid(a: Q, b: Q, n: usize, k: usize) -> Q {
    a.add(Q::from_nat(k).mul(b.sub(a).div(Q::from_nat(order(n)))))
}
fn dyadic_cuts(a: Q, b: Q, n: usize) -> Vec<Q> {
    if a == b {
        vec![a]
    } else {
        (0..=order(n)).map(|k| grid(a, b, n, k)).collect()
    }
}
fn f(k: usize, x: Q) -> Q {
    match k {
        0 => Q(3, 1).mul(x).sub(Q(2, 1)),
        1 => x.mul(x),
        2 => x.mul(O.sub(x)),
        3 => x.sub(HALF).mul(x.sub(HALF)),
        _ => panic!("unknown curve"),
    }
}
fn g(k: usize, x: Q) -> Q {
    match k {
        0 => Q(3, 1),
        1 => Q(2, 1).mul(x),
        2 => O.sub(Q(2, 1).mul(x)),
        3 => Q(2, 1).mul(x).sub(O),
        _ => panic!("unknown slope"),
    }
}
fn sum(xs: &[Q], cell: impl Fn(Q, Q) -> Q) -> Q {
    xs.windows(2).map(|w| cell(w[0], w[1])).fold(Z, Q::add)
}
fn mesh(xs: &[Q]) -> Q {
    xs.windows(2)
        .map(|w| w[1].sub(w[0]))
        .max_by(|a, b| a.cmp(*b))
        .unwrap_or(Z)
}
fn linear(k: usize, x: Q, y: Q) -> Q {
    g(k, x).mul(y.sub(x))
}
fn inc(k: usize, x: Q, y: Q) -> Q {
    f(k, y).sub(f(k, x))
}
fn rem(k: usize, x: Q, y: Q) -> Q {
    inc(k, x, y).sub(linear(k, x, y))
}
fn oriented_sum(k: usize, x: Q, y: Q, n: usize) -> Q {
    if x.le(y) {
        let cs = dyadic_cuts(x, y, n);
        sum(&cs, |u, v| linear(k, u, v))
    } else {
        let cs = dyadic_cuts(y, x, n);
        sum(&cs, |u, v| linear(k, u, v)).neg()
    }
}
fn rat_upper_nat(num: i128, den: i128) -> usize {
    assert!(den > 0);
    let q = num.div_euclid(den);
    if q + 1 <= 0 {
        0
    } else {
        (q + 1) as usize
    }
}
fn interval_pair(iv: usize) -> (Q, Q) {
    match iv {
        0 => (Z, O),
        1 => (Q::new(1, 5), Q::new(4, 5)),
        2 => (Q::new(1, 7), Q::new(5, 7)),
        3 => (Z, Q::new(3, 4)),
        4 => (Q::new(1, 4), O),
        5 => (Z, Z),
        6 => (HALF, HALF),
        _ => panic!("unknown interval"),
    }
}
fn nonunif_cuts(uid: usize) -> Vec<Q> {
    match uid {
        0 => vec![Z, Q::new(1, 7), Q::new(2, 5), Q::new(9, 10), O],
        1 => vec![
            Q::new(1, 5),
            Q::new(3, 10),
            Q::new(7, 10),
            Q::new(4, 5),
        ],
        2 => vec![Z, Q::new(1, 9), Q::new(8, 9), O],
        _ => panic!("unknown nonuniform partition"),
    }
}
fn row(rows: &mut Vec<String>, header: String, values: &[Q]) {
    rows.push(format!(
        "{header} {}",
        values
            .iter()
            .map(|v| v.text())
            .collect::<Vec<_>>()
            .join(" ")
    ));
}
fn table() -> String {
    let mut rows = Vec::new();
    for iv in 0..7 {
        let (a, b) = interval_pair(iv);
        assert!(a.le(b));
        let len = b.sub(a);
        for n in 0..7 {
            let cs = dyadic_cuts(a, b, n);
            let sz = cs.len() - 1;
            if a == b {
                assert_eq!(sz, 0);
            } else {
                assert_eq!(sz, order(n));
                for w in cs.windows(2) {
                    assert!(w[0].cmp(w[1]).is_lt());
                }
            }
            let m = mesh(&cs);
            let ord_q = Q::from_nat(order(n));
            assert_eq!(m, len.div(ord_q));
            for k in 0..4 {
                let endpoint = inc(k, a, b);
                let lin_sum = sum(&cs, |u, v| linear(k, u, v));
                let rem_sum = sum(&cs, |u, v| rem(k, u, v));
                let bound = if k == 0 {
                    Z
                } else {
                    len.mul(len).div(ord_q)
                };
                assert_eq!(endpoint, lin_sum.add(rem_sum));
                assert!(rem_sum.abs().le(bound));
                match k {
                    0 => assert_eq!(rem_sum, Z),
                    2 => assert_eq!(rem_sum, bound.neg()),
                    _ => assert_eq!(rem_sum, bound),
                }
                row(
                    &mut rows,
                    format!("D {iv} {n} {k}"),
                    &[Q::from_nat(sz), m, endpoint, lin_sum, rem_sum, bound],
                );
            }
        }
    }
    for iv in 0..7 {
        let (a, b) = interval_pair(iv);
        for n in 0..7 {
            let ord_q = Q::from_nat(order(n));
            let g0 = grid(a, b, n, 0);
            let g1 = grid(a, b, n, if n == 0 { 0 } else { 1 });
            let gend = grid(a, b, n, order(n));
            let step = b.sub(a).div(ord_q);
            assert_eq!(g0, a);
            assert_eq!(gend, b);
            row(&mut rows, format!("G {iv} {n}"), &[g0, g1, gend, step]);
        }
    }
    let pts = [Z, Q::new(1, 5), HALF, Q::new(4, 5), O];
    for (ix, &x) in pts.iter().enumerate() {
        for (iy, &y) in pts.iter().enumerate() {
            let dist = y.sub(x).abs();
            for n in [0, 2, 4, 6] {
                let ord_q = Q::from_nat(order(n));
                for k in 0..4 {
                    let inc_xy = inc(k, x, y);
                    let ori_xy = oriented_sum(k, x, y, n);
                    let ori_yx = oriented_sum(k, y, x, n);
                    let err_abs = inc_xy.sub(ori_xy).abs();
                    let bound = if k == 0 {
                        Z
                    } else {
                        dist.mul(dist).div(ord_q)
                    };
                    assert_eq!(ori_yx, ori_xy.neg());
                    assert!(err_abs.le(bound));
                    row(
                        &mut rows,
                        format!("O {ix} {iy} {n} {k}"),
                        &[inc_xy, ori_xy, ori_yx, err_abs, bound],
                    );
                }
            }
        }
    }
    for uid in 0..3 {
        let u_cs = nonunif_cuts(uid);
        let (a, b) = (u_cs[0], *u_cs.last().unwrap());
        let len = b.sub(a);
        let um = mesh(&u_cs);
        for n in 0..7 {
            let d_cs = dyadic_cuts(a, b, n);
            let dm = mesh(&d_cs);
            for k in 0..4 {
                let d_sum = sum(&d_cs, |u, v| linear(k, u, v));
                let u_sum = sum(&u_cs, |u, v| linear(k, u, v));
                let diff_abs = d_sum.sub(u_sum).abs();
                let comp_bound = if k == 0 {
                    Z
                } else {
                    Q(2, 1).mul(dm).add(Q(2, 1).mul(um)).mul(len)
                };
                assert!(diff_abs.le(comp_bound));
                row(
                    &mut rows,
                    format!("U {uid} {n} {k}"),
                    &[d_sum, u_sum, diff_abs, comp_bound],
                );
            }
        }
    }
    let arch_pairs: [(i128, i128); 12] = [
        (-17, 3),
        (-3, 1),
        (-1, 2),
        (0, 1),
        (1, 7),
        (6, 7),
        (1, 1),
        (5, 1),
        (23, 5),
        (100, 7),
        (255, 4),
        (1024, 3),
    ];
    for (qid, &(num, den)) in arch_pairs.iter().enumerate() {
        let q = Q::new(num, den);
        let up = rat_upper_nat(num, den);
        assert_eq!(up, rat_upper_nat(3 * num, 3 * den));
        let up_q = Q::from_nat(up);
        let gap = up_q.sub(q);
        assert!(Z.cmp(gap).is_lt());
        row(&mut rows, format!("A {qid}"), &[q, up_q, gap]);
    }
    assert_eq!(rows.len(), 741);
    rows.join("\n") + "\n"
}

#[test]
fn exact_controls() {
    let text = table();
    assert_eq!(text.lines().count(), 741);
    assert_eq!(dyadic_cuts(HALF, HALF, 6), vec![HALF]);
    assert_eq!(dyadic_cuts(Z, O, 6).len(), 65);
    assert_eq!(oriented_sum(2, O, Z, 5), oriented_sum(2, Z, O, 5).neg());
    assert_eq!(rat_upper_nat(-17, 3), 0);
    assert_eq!(rat_upper_nat(0, 1), 1);
    assert_eq!(rat_upper_nat(5, 1), 6);
    assert_eq!(rat_upper_nat(23, 5), 5);
}

#[test]
fn executable_agreement_and_corruptions() {
    if !gate_on("f2_dyadic_lean_oracle") {
        return;
    }
    let scratch = TempDir::new("f2-dyadic-oracle-deps");
    prepare_deps(&scratch.0);
    let dir = TempDir::new("f2-dyadic-oracle");
    let source = dir.0.join("DyadicOracle.lean");
    let input = dir.0.join("comparison.tsv");
    std::fs::write(
        &source,
        format!("{}\n{}", H.original(), oracle_source(&repo_root()).expect("verified canonical oracle")),
    )
    .unwrap();
    let run = |text: &str| {
        std::fs::write(&input, text).unwrap();
        let mut cmd = command("lean", &scratch.0);
        cmd.arg("--run").arg(&source).arg(&input);
        run_captured(cmd, Some(Duration::from_secs(120)))
    };
    let good = table();
    let result = run(&good);
    assert!(result.ok(), "{}", result.out);
    assert_eq!(
        result.out.trim(),
        "F2 DYADIC VERIFIED: 741 rows; levels 0..6, cuts, signed reversals, nonuniform comparisons and Q selector"
    );
    receipt("comparison.tsv", &good);

    let rows: Vec<_> = good.lines().map(str::to_owned).collect();
    let mut bads = Vec::new();
    // Corrupt every value column of D, plus G, O, U, and A value/header fields.
    for (r, c) in (4..10)
        .map(|c| (1, c))
        .chain([(196, 3), (196, 6), (250, 5), (250, 7), (645, 4), (645, 7), (729, 2), (729, 3), (729, 4), (0, 1)])
    {
        let mut rs = rows.clone();
        let mut fs: Vec<_> = rs[r].split(' ').map(str::to_owned).collect();
        fs[c] = "999/1".into();
        rs[r] = fs.join(" ");
        bads.push(rs.join("\n") + "\n");
    }
    bads.push(rows[..740].join("\n") + "\n");
    bads.push(good.trim_end().to_owned());
    let mut swapped = rows.clone();
    swapped.swap(0, 1);
    bads.push(swapped.join("\n") + "\n");
    let mut dup = rows.clone();
    dup[1] = dup[0].clone();
    bads.push(dup.join("\n") + "\n");
    bads.push(good.replacen("1/1", "1/0", 1));
    bads.push(good.replacen("1/1", "2/2", 1));
    assert_eq!(bads.len(), 22);
    for (i, bad) in bads.iter().enumerate() {
        let r = run(bad);
        assert!(
            r.code.is_some(),
            "corruption {i}: inconclusive process failure"
        );
        assert!(
            !r.ok() && r.out.contains("f2-dyadic:"),
            "corruption {i}: {}",
            r.out
        );
    }
}
