//! Conditional FTC proofs and independent finite rational comparisons.
//! Real Lean checks require --include-ignored; none report a skipped run as evidence.
#[path = "support/current_custody.rs"]
mod lggr_custody;
use checks_g09::lean_mutation::{run_captured, Compiled, Harness, Mutation, TempDir};
use codex_check_common::{recorded_path, repo_root};
use std::{process::Command, sync::Once, time::Duration};

const DIR: &str = "dag/derivations/09_information/f2_fundamental_calculus";
const H: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean",
    "FundamentalCalculusMutant.lean",
);
const MUTANTS: &[Mutation] = &[
    ("increment_sign", ":= F y-F x", ":= F x-F y"),
    (
        "frozen_model_sign",
        ":= g x*(y.val-x.val)",
        ":= g x*(x.val-y.val)",
    ),
    (
        "nonzero_empty_sum",
        "| .nil _ => 0\n  | Partition.cons (a := x) (b := y) _ tail => A",
        "| .nil _ => 1\n  | Partition.cons (a := x) (b := y) _ tail => A",
    ),
    ("missing_tail", "=> A x y+tail.sum A", "=> A x y"),
    (
        "defect_sign",
        ":= A x y+A y z-A x z",
        ":= A x y-A y z-A x z",
    ),
    (
        "zero_modulus_radius",
        "small : ∀ e, 0 < e → ∃ d, 0 < d ∧",
        "small : ∀ e, 0 < e → ∃ d, 0 ≤ d ∧",
    ),
    (
        "no_variation_control",
        "∀ x y, mag (g y-g x) ≤ w.value (mag (y.val-x.val))",
        "∀ x y : Point, True",
    ),
    (
        "no_remainder_control",
        "∀ x y, mag (remainder F g x y) ≤ mag (y.val-x.val)*w.value (mag (y.val-x.val))",
        "∀ x y : Point, True",
    ),
    (
        "uncertified_completion",
        "→ {l : R // SeqLimit s l}",
        "→ {l : R // True}",
    ),
    (
        "noncofinal_schedule",
        "fine : ∀ d, 0 < d → ∃ N, ∀ n, N ≤ n → (partition n).Fine d",
        "fine : ∀ d : R, 0 < d → True",
    ),
    (
        "ftc_endpoint_sign",
        "accumulation K S g w hg=F b-F a :=",
        "accumulation K S g w hg=F a-F b :=",
    ),
    (
        "inverse_derivative_sign",
        "HasUnitDerivAt (primitive K M g w hg) a (g a) :=",
        "HasUnitDerivAt (primitive K M g w hg) a (-g a) :=",
    ),
    (
        "peak_remainder_sign",
        "remainder peakCurve peakSlope x y= -((y.val-x.val)*(y.val-x.val))",
        "remainder peakCurve peakSlope x y= (y.val-x.val)*(y.val-x.val)",
    ),
    (
        "jump_differentiable",
        "theorem jump_no_derivative : ¬ ∃ v,",
        "theorem jump_no_derivative : ∃ v,",
    ),
    (
        "mesh_minimum",
        "if y.val-x.val ≤ tail.mesh then tail.mesh else y.val-x.val",
        "if y.val-x.val ≤ tail.mesh then y.val-x.val else tail.mesh",
    ),
];

const REPLAY_MANIFEST: &str = "dag/v2/receipts/f2_replay_sources/v22/f2_fundamental_calculus.json";
const ORACLE_SOURCE: &str = "fm/lean/ProofChecks/DerivationSources/N09Information/F2FundamentalCalculus/OracleSuffix.lean";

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
    if std::env::var("OMEGA_F2_FTC_RECORD").as_deref() == Ok("1") {
        std::fs::write(repo_root().join(DIR).join(name), text).unwrap();
    } else {
        assert_eq!(text, read(name), "{name}");
    }
}
fn command(program: &str) -> Command {
    let mut c = Command::new(program);
    c.current_dir(repo_root())
        .env("LEAN_NUM_THREADS", "1")
        .env("LEAN_PATH", repo_root().join(".lake/build/lib/lean"));
    c
}
static PREPARED: Once = Once::new();
fn prepare() {
    PREPARED.call_once(|| {
        let mut version = command("lean");
        version.arg("--version");
        let v = run_captured(version, Some(Duration::from_secs(30)));
        assert!(v.ok() && v.out.starts_with("Lean (version 4.33.0,"), "{}", v.out);
        let mut build = command("lake");
        build.args(["build", "WitnessedDifference.F2.IntervalDomain"]);
        let b = run_captured(build, Some(Duration::from_secs(600)));
        assert!(b.ok(), "{}", b.out);
    });
}
fn compile(text: &str) -> Compiled {
    prepare();
    let dir = TempDir::new("f2-ftc-proof");
    let source = dir.0.join("FTC.lean");
    std::fs::write(&source, text).unwrap();
    let mut cmd = command("lean");
    cmd.arg(source);
    run_captured(cmd, Some(Duration::from_secs(120)))
}

#[test]
fn source_custody_and_anchors() {
    H.assert_table_well_formed(MUTANTS);
    let m: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(repo_root().join(REPLAY_MANIFEST)).unwrap()).unwrap();
    let mut expected: std::collections::BTreeSet<String> = [
        "lean-toolchain",
        "dag/derivation_layout.tsv",
        "code/rust/math/directory_moves.tsv",
        "dag/derivations/lean_receipt_relocations.json",
        ORACLE_SOURCE,
        "code/rust/checks/checks_g09/tests/support/current_custody.rs",
        "atlas/archive/005_local_green_global_red_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md",
        "code/rust/checks/checks_g09/lean_mutation.rs",
        "code/rust/checks/common/lib.rs",
        "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs",
        "fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean",
        "dag/derivations/09_information/f2_interval_domain/sources.json",
    ].into_iter().map(str::to_owned).collect();
    for name in [
        "ActivationScore",
        "AdditiveTensorCompletion",
        "ConstructiveOrderedField",
        "ConstructiveRationalHost",
        "DaggerObserverPairing",
        "DiscreteGaussBonnet",
        "FiniteHermitianization",
        "LocalCalculus",
        "PathAction",
    ] {
        expected.insert(format!("lean4/WitnessedDifference/{name}.lean"));
    }
    expected.insert("fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean".to_owned());
    for name in [
        "axioms.txt",
        "theorem_types.txt",
        "comparison.tsv",
    ] {
        expected.insert(format!("{DIR}/{name}"));
    }
    let actual: std::collections::BTreeSet<_> = m["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| {
            i["path"].as_str().unwrap().to_owned()
        })
        .collect();
    assert_eq!(actual, expected, "complete declared source closure");
    assert_eq!(
        actual.len(),
        m["inputs"].as_array().unwrap().len(),
        "no duplicate inputs"
    );
    for i in m["inputs"].as_array().unwrap() {
        lggr_custody::check_bytes(&repo_root(), i);
    }
    for flag in [
        "complete_f2_import",
        "lggr_deletion_eligible",
        "real_host_constructed",
        "completion_constructed",
    ] {
        assert_eq!(m[flag], false, "{flag}");
    }
    assert_eq!(m["registered_der_node"], serde_json::Value::Null);
}

#[test]
#[ignore = "compiles all scoped theorems and audits actual types and axiom dependencies"]
fn proof_receipt() {
    let original = H.original();
    let names: Vec<_> = original
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|l| l.split_whitespace().next().unwrap())
        .collect();
    assert_eq!(names.len(), 70);
    let mut axioms = original.clone();
    let mut types = original.clone();
    for n in &names {
        axioms.push_str(&format!("\n#print axioms F2FundamentalCalculus.{n}\n"));
        types.push_str(&format!("\n#check F2FundamentalCalculus.{n}\n"));
    }
    let a = compile(&axioms);
    assert!(a.ok(), "{}", a.out);
    assert_eq!(a.out.lines().count(), names.len());
    for line in a.out.lines() {
        if let Some((_, axioms)) = line.split_once(" depends on axioms: [") {
            for axiom in axioms.strip_suffix(']').unwrap().split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Quot.sound"),
                    "unapproved axiom: {axiom}"
                );
            }
        } else {
            assert!(line.ends_with(" does not depend on any axioms"), "{line}");
        }
    }
    let t = compile(&types);
    assert!(t.ok(), "{}", t.out);
    receipt("axioms.txt", &a.out.replace("\r\n", "\n"));
    receipt("theorem_types.txt", &t.out.replace("\r\n", "\n"));
    println!("70 theorem types and axiom sets checked; only propext and Quot.sound allowed");
}

#[test]
#[ignore = "compiles the original and 15 altered definition/hypothesis/conclusion controls"]
fn statement_mutations() {
    H.assert_table_well_formed(MUTANTS);
    let original = H.original();
    let good = compile(&original);
    assert!(good.ok() && good.out.trim().is_empty(), "{}", good.out);
    for (label, old, new) in MUTANTS {
        let bad = compile(&original.replacen(old, new, 1));
        assert!(bad.code.is_some(), "{label}: inconclusive process failure");
        assert!(
            !bad.ok() && bad.out.contains("error"),
            "{label}: {}",
            bad.out
        );
        println!("rejected source variant: {label}");
    }
}

// Separate checked-i128 arithmetic, used only on these bounded finite fixtures.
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
fn f(k: usize, x: Q) -> Q {
    match k {
        0 => Q(3, 1).mul(x).add(Q(2, 1)),
        1 => x.mul(x),
        2 => x.mul(O.sub(x)),
        3 => x.sub(HALF).mul(x.sub(HALF)),
        4 => x.sub(HALF).abs().neg(),
        _ => panic!("unknown curve"),
    }
}
fn g(k: usize, x: Q) -> Q {
    match k {
        0 => Q(3, 1),
        1 => Q(2, 1).mul(x),
        2 => O.sub(Q(2, 1).mul(x)),
        3 => Q(2, 1).mul(x).sub(O),
        4 => {
            if x.cmp(HALF).is_lt() {
                O
            } else {
                O.neg()
            }
        }
        _ => panic!("unknown slope"),
    }
}
fn partition(id: usize) -> Vec<Q> {
    match id {
        0..=63 => {
            let mut xs = vec![Z];
            for i in 1..=6 {
                if id & (1 << (i - 1)) != 0 {
                    xs.push(Q(i, 7));
                }
            }
            xs.push(O);
            xs
        }
        64 => vec![Z, Q(1, 7), Q(2, 5), Q(9, 10), O],
        65 => vec![Z, Q(1, 16), HALF, Q(15, 16), O],
        66 => vec![Q(1, 5), Q(2, 5), Q(4, 5)],
        67 => vec![HALF],
        _ => panic!("unknown partition"),
    }
}
fn sum(xs: &[Q], a: impl Fn(Q, Q) -> Q) -> Q {
    xs.windows(2).map(|w| a(w[0], w[1])).fold(Z, Q::add)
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
    for p in 0..68 {
        let xs = partition(p);
        for w in xs.windows(2) {
            assert!(w[0].cmp(w[1]).is_lt());
        }
        let (a, b) = (xs[0], *xs.last().unwrap());
        let length = b.sub(a);
        let m = mesh(&xs);
        let squares = sum(&xs, |x, y| y.sub(x).mul(y.sub(x)));
        for k in 0..5 {
            let endpoint = inc(k, a, b);
            let s = sum(&xs, |x, y| linear(k, x, y));
            let r = sum(&xs, |x, y| rem(k, x, y));
            let t = sum(&xs, |x, y| inc(k, x, y));
            let bound = match k {
                0 => Z,
                4 => Q(2, 1).mul(length),
                _ => length.mul(m),
            };
            assert_eq!(endpoint, s.add(r));
            assert_eq!(t, endpoint);
            assert!(r.abs().le(bound));
            match k {
                0 => assert_eq!(r, Z),
                1 | 3 => assert_eq!(r, squares),
                2 => assert_eq!(r, squares.neg()),
                _ => (),
            }
            row(
                &mut rows,
                format!("P {p} {k}"),
                &[endpoint, s, r, t, m, squares, bound, inc(k, b, a)],
            );
        }
    }
    let points = [Z, Q(1, 4), HALF, Q(3, 4), O];
    for k in 0..5 {
        for (i, &x) in points.iter().enumerate() {
            for (j, &y) in points.iter().enumerate() {
                row(
                    &mut rows,
                    format!("E {k} {i} {j}"),
                    &[inc(k, x, y), linear(k, x, y), rem(k, x, y)],
                );
            }
        }
    }
    for k in 0..5 {
        for i in 0..5 {
            for j in i + 1..5 {
                for l in j + 1..5 {
                    let (x, y, z) = (points[i], points[j], points[l]);
                    let d = linear(k, x, y).add(linear(k, y, z)).sub(linear(k, x, z));
                    let rhs = g(k, y).sub(g(k, x)).mul(z.sub(y));
                    let rd = rem(k, x, y).add(rem(k, y, z)).sub(rem(k, x, z));
                    assert_eq!(d, rhs);
                    assert_eq!(rd, d.neg());
                    assert_eq!(inc(k, x, y).add(inc(k, y, z)).sub(inc(k, x, z)), Z);
                    row(&mut rows, format!("C {k} {i} {j} {l}"), &[d, rhs, rd, Z]);
                }
            }
        }
    }
    let pairs: Vec<_> = (0..64)
        .map(|p| (p, (17 * p + 3) % 64))
        .chain([(0, 64), (1, 65), (64, 65), (65, 64)])
        .collect();
    for (p, q) in pairs {
        let (xs, ys) = (partition(p), partition(q));
        let mut union = [xs.clone(), ys.clone()].concat();
        union.sort_by(|a, b| a.cmp(*b));
        union.dedup();
        for v in xs.iter().chain(&ys) {
            assert!(union.contains(v));
        }
        for k in 0..4 {
            let s = sum(&xs, |x, y| linear(k, x, y));
            let t = sum(&ys, |x, y| linear(k, x, y));
            let u = sum(&union, |x, y| linear(k, x, y));
            let bp = if k == 0 { Z } else { Q(2, 1).mul(mesh(&xs)) };
            let bq = if k == 0 { Z } else { Q(2, 1).mul(mesh(&ys)) };
            assert!(
                u.sub(s).abs().le(bp) && u.sub(t).abs().le(bq) && s.sub(t).abs().le(bp.add(bq))
            );
            row(
                &mut rows,
                format!("R {p} {q} {k}"),
                &[
                    s,
                    t,
                    u,
                    s.sub(t).abs(),
                    u.sub(s).abs(),
                    u.sub(t).abs(),
                    bp.add(bq),
                ],
            );
        }
    }
    assert_eq!(rows.len(), 787);
    rows.join("\n") + "\n"
}

#[test]
fn exact_controls() {
    assert_eq!(table().lines().count(), 787);
    assert_eq!(sum(&[Z, HALF, O], |x, y| linear(4, x, y)), inc(4, Z, O));
    assert_ne!(sum(&[Z, O], |x, y| linear(4, x, y)), inc(4, Z, O));
    assert_eq!(inc(4, Q(1, 4), HALF).div(HALF.sub(Q(1, 4))), O);
    assert_eq!(inc(4, HALF, Q(3, 4)).div(Q(3, 4).sub(HALF)), O.neg());
    assert_eq!(g(2, HALF), Z);
    assert_eq!(g(3, HALF), Z);
    assert!(rem(2, HALF, Q(3, 4)).cmp(Z).is_lt());
    assert!(rem(3, HALF, Q(3, 4)).cmp(Z).is_gt());
    assert_eq!(mesh(&[HALF]), Z);
}

#[test]
#[ignore = "executes actual Lean finite definitions against 787 independent rows and rejects corruptions"]
fn executable_agreement_and_corruptions() {
    prepare();
    let dir = TempDir::new("f2-ftc-oracle");
    let source = dir.0.join("FTCOracle.lean");
    let input = dir.0.join("comparison.tsv");
    std::fs::write(
        &source,
        format!("{}\n{}", H.original(), oracle_source(&repo_root()).expect("verified canonical oracle")),
    )
    .unwrap();
    let run = |text: &str| {
        std::fs::write(&input, text).unwrap();
        let mut cmd = command("lean");
        cmd.arg("--run").arg(&source).arg(&input);
        run_captured(cmd, Some(Duration::from_secs(120)))
    };
    let good = table();
    let result = run(&good);
    assert!(result.ok(), "{}", result.out);
    assert_eq!(result.out.trim(),"F2 FTC VERIFIED: 787 rows; 68 partitions, signed remainders, defects and common refinements");
    receipt("comparison.tsv", &good);
    let rows: Vec<_> = good.lines().map(str::to_owned).collect();
    let mut bads = Vec::new();
    // Every value column of P, and representative independently computed E/C/R values.
    for (r, c) in (0..11)
        .map(|c| (0, c))
        .chain([(340, 4), (465, 5), (515, 6)])
    {
        let mut rs = rows.clone();
        let mut fs: Vec<_> = rs[r].split(' ').map(str::to_owned).collect();
        fs[c] = "999/1".into();
        rs[r] = fs.join(" ");
        bads.push(rs.join("\n") + "\n");
    }
    bads.push(rows[..786].join("\n") + "\n");
    bads.push(good.trim_end().to_owned());
    let mut rs = rows.clone();
    rs.swap(0, 1);
    bads.push(rs.join("\n") + "\n");
    let mut rs = rows.clone();
    rs[1] = rs[0].clone();
    bads.push(rs.join("\n") + "\n");
    bads.push(good.replacen("3/1", "3/0", 1));
    bads.push(good.replacen("3/1", "6/2", 1));
    assert_eq!(bads.len(), 20);
    for (i, bad) in bads.iter().enumerate() {
        let r = run(bad);
        assert!(
            r.code.is_some(),
            "corruption {i}: inconclusive process failure"
        );
        assert!(
            !r.ok() && r.out.contains("f2-ftc:"),
            "corruption {i}: {}",
            r.out
        );
    }
    println!("787 exact Lean/Rust rows agreed; all 20 corruptions rejected");
}
