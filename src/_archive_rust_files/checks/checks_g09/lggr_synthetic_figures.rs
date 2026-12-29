//! LGGR Volume I P2: independent finite figure/table producers.
//! These are synthetic fixtures. Floating exp/pow and a finite grid are not
//! proofs of real exponential identities or of a continuous optimum.
use crate::activation_density::{activation_density_curve, first_argmax, Parameters};
use crate::product_of_experts::{normalized_product_of_experts, PoeError};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub type Triple = [u8; 3];
pub fn phone() -> Vec<Triple> {
    vec![[1, 1, 1], [1, 1, 0], [1, 1, 0], [1, 0, 0], [0, 1, 0]]
}
pub fn metric(traces: &[Triple]) -> Value {
    assert!(!traces.is_empty());
    assert!(traces.iter().flatten().all(|x| *x <= 1));
    let n = traces.len();
    let local = traces.iter().filter(|t| t[0] * t[1] == 1).count();
    let global = traces.iter().filter(|t| t[2] == 1).count();
    let negative = traces.iter().filter(|t| t[2] < t[0] * t[1]).count();
    let positive = traces.iter().filter(|t| t[2] > t[0] * t[1]).count();
    let zero = n - negative - positive;
    let delta = global as i64 - local as i64;
    json!({"sample_size":n,"lpr":local as f64/n as f64,"gpr":global as f64/n as f64,
        "mean_delta_e":delta as f64/n as f64,"ngd_all":negative as f64/n as f64,
        "ngd_cond":if local==0 {Value::Null} else {json!(negative as f64/local as f64)},
        "pgd":positive as f64/n as f64,"zdr":zero as f64/n as f64,
        "egd":(positive+negative) as f64/n as f64,"ngd_count":negative,"pgd_count":positive,
        "zdr_count":zero,"local_pass_count":local,"global_pass_count":global,"delta_sum":delta})
}
fn triples(ts: &[Triple]) -> Value {
    json!(ts
        .iter()
        .map(|t| json!({"e1":t[0],"e2":t[1],"eg":t[2]}))
        .collect::<Vec<_>>())
}
/// The fixture-only cut representation distinguishes absent, unassessed, and
/// verified terminal singleton inputs. It does not implement the full P3 API.
#[derive(Clone, Copy)]
pub enum Cut {
    Absent,
    UnassessedSingleton,
    TerminalSingleton,
}
pub fn flags(ts: &[Triple], cut: Cut) -> Vec<&'static str> {
    if ts.is_empty() {
        return vec!["ALL_REJECTING"];
    }
    let mut out = vec![];
    let all = |i: usize, x| ts.iter().all(|t| t[i] == x);
    let rejects = all(0, 0) || all(1, 0);
    if all(0, 1) && all(1, 1) {
        out.push("VACUOUS_LOCAL")
    }
    if rejects {
        out.push("ALL_REJECTING")
    }
    if ts.iter().all(|t| t[0] * t[1] == 0) && !rejects {
        out.push("CONSTANT_LOCAL_PRODUCT_ZERO")
    }
    if all(2, 0) {
        out.push("CONSTANT_GLOBAL_REJECT")
    }
    if all(2, 1) {
        out.push("CONSTANT_GLOBAL_ACCEPT")
    }
    if ts.iter().all(|t| t[2] == t[0] * t[1]) {
        out.push("OBSERVED_AGREEMENT_SAMPLE_LEVEL")
    }
    match cut {
        Cut::Absent => (),
        Cut::UnassessedSingleton => out.push("SINGLETON_SLICE_CUT_UNASSESSED"),
        Cut::TerminalSingleton => out.push("TRIVIAL_SLICE"),
    }
    if out.is_empty() {
        out.push("NO_LISTED_DEGENERACY_OBSERVED")
    }
    out
}
/// NumPy linspace's endpoint and rounded-step convention for these fixed grids.
pub fn linspace(start: f64, stop: f64, n: usize) -> Vec<f64> {
    assert!(n >= 2);
    let step = (stop - start) / (n - 1) as f64;
    (0..n)
        .map(|i| {
            if i + 1 == n {
                stop
            } else {
                (i as f64) * step + start
            }
        })
        .collect()
}
#[derive(Clone, Debug)]
pub struct Reproduction {
    pub values: BTreeMap<String, Value>,
    /// Exact JSON pointers into the independently executed, unchanged originals.
    pub reference: BTreeMap<String, String>,
}
impl Reproduction {
    fn put(&mut self, key: &str, reference: &str, value: Value) {
        assert!(self.values.insert(key.into(), value).is_none());
        assert!(self
            .reference
            .insert(key.into(), reference.into())
            .is_none());
    }
    fn nb(&mut self, i: usize, name: &str, value: Value) {
        self.put(
            &format!("nb{i:02}.{name}"),
            &format!("/notebooks/{i}/namespace/{name}"),
            value,
        )
    }
    fn publication(&mut self, name: &str, value: Value) {
        self.put(
            &format!("publication.{name}"),
            &format!("/publication_namespace/{name}"),
            value,
        )
    }
}
fn f(v: &Value, k: &str) -> f64 {
    v[k].as_f64().unwrap()
}
fn comparison_row(name: &str, m: &Value) -> Value {
    json!([
        name,
        format!("{:.1}%", 100. * f(m, "lpr")),
        format!("{:.1}%", 100. * f(m, "gpr")),
        format!("{:.2}", f(m, "mean_delta_e")),
        format!("{:.1}%", 100. * f(m, "ngd_all")),
        format!("{:.1}%", 100. * f(m, "pgd")),
        format!("{:.1}%", 100. * f(m, "zdr"))
    ])
}
fn frame(columns: Value, rows: Vec<Value>) -> Value {
    json!({"dataframe":{"columns":columns,"index":(0..rows.len()).collect::<Vec<_>>(),"rows":rows}})
}

pub fn produce() -> Reproduction {
    let mut r = Reproduction {
        values: BTreeMap::new(),
        reference: BTreeMap::new(),
    };
    // Publication A: 5 signed-defect level sets, each with 100 points.
    for (i, delta) in [-0.6_f64, -0.4, -0.2, 0., 0.2].iter().enumerate() {
        let x = linspace(0_f64.max(-delta), 1_f64.min(1. - delta), 100);
        let y: Vec<_> = x.iter().map(|v| v + delta).collect();
        r.put(
            &format!("publication.level_{i}_x"),
            &format!("/figures/0/axes/0/lines/{i}/x"),
            json!(x),
        );
        r.put(
            &format!("publication.level_{i}_y"),
            &format!("/figures/0/axes/0/lines/{i}/y"),
            json!(y),
        );
    }
    // Publication B has different parameters and grid from the F3 default.
    let alpha = linspace(0., 1., 200);
    let (c, d, s) = activation_density_curve(
        &alpha,
        Parameters {
            c_base: 0.5,
            gamma_c: 0.5,
            d_base: 0.,
            kappa: 0.85,
            gamma_d: 1.6,
        },
    );
    let best = first_argmax(&s).unwrap();
    r.publication("best_idx", json!(best));
    r.publication("alpha_star", json!(alpha[best]));
    r.publication("s_star", json!(s[best]));
    r.publication("alphas", json!(alpha));
    r.publication("cap", json!(c));
    r.publication("def_rate", json!(d));
    r.publication("net_succ", json!(s));
    r.publication("ngd_rates", json!([0., 0.4, 0.15]));
    r.publication("pgd_rates", json!([0., 0., 0.25]));
    r.publication("zdr_rates", json!([1., 0.6, 0.6]));
    r.publication(
        "regimes",
        json!(["Factorized", "Asymmetric LGGR", "Dynamic Rescue"]),
    );
    let k: Vec<f64> = (1..=10).map(|k| k as f64).collect();
    let pass: Vec<_> = k.iter().map(|k| 0.95_f64.powf(*k)).collect();
    let refusal: Vec<_> = pass.iter().map(|p| 1. - p).collect();
    // Imposed curve, NOT the weighted vote rule or its false-accept rate.
    let voting: Vec<_> = k.iter().map(|k| 1. - 0.96_f64.powf(0.6 * k)).collect();
    r.publication("k_stages", json!(k));
    r.publication("gate_pass", json!(pass));
    r.publication("gate_refusal", json!(refusal));
    r.publication("voting_defect_model", json!(voting));
    let phone = phone();
    let m = metric(&phone);
    r.nb(0, "sample", triples(&phone));
    r.nb(0, "report", m.clone());
    r.nb(0,"summary",json!({"LPR":m["lpr"],"GPR":m["gpr"],"mean Delta_E":m["mean_delta_e"],"NGD":m["ngd_all"],"EGD":m["egd"]}));
    // G1 is checked by Cartesian pair identities, not by assuming all paths exist.
    let left = [(0, 1, 0), (0, 1, 1)];
    let right = [(1, 2, 0)];
    let actual = [(0, 0), (1, 0)];
    r.nb(0, "valid", json!(g1(&left, &right, &actual)));
    r.nb(0, "violations", json!([]));
    r.nb(1, "phone_traces", triples(&phone));
    r.nb(1, "metrics", m.clone());
    r.nb(1, "rates", json!([m["lpr"], m["gpr"]]));
    r.nb(
        1,
        "defect_counts",
        json!([m["zdr_count"], m["ngd_count"], m["pgd_count"]]),
    );
    r.nb(
        1,
        "id1_diff",
        json!((f(&m, "gpr") - f(&m, "lpr")) - f(&m, "mean_delta_e")),
    );
    r.nb(
        1,
        "id2_sum",
        json!((f(&m, "ngd_all") + f(&m, "pgd") + f(&m, "zdr")) - 1.),
    );
    r.nb(
        1,
        "id3_diff",
        json!((f(&m, "pgd") - f(&m, "ngd_all")) - f(&m, "mean_delta_e")),
    );
    r.nb(
        1,
        "id4_diff",
        json!(
            (f(&m, "pgd_count") - f(&m, "ngd_count"))
                - (f(&m, "sample_size") * f(&m, "mean_delta_e"))
        ),
    );
    r.nb(
        1,
        "id5_diff",
        json!(
            m["global_pass_count"].as_i64().unwrap()
                - m["local_pass_count"].as_i64().unwrap()
                - m["delta_sum"].as_i64().unwrap()
        ),
    );
    let a = vec![
        [1, 1, 1],
        [1, 1, 1],
        [1, 1, 0],
        [1, 1, 0],
        [1, 1, 0],
        [1, 1, 0],
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 0],
        [0, 0, 0],
    ];
    let b = vec![
        [1, 1, 1],
        [1, 1, 0],
        [1, 1, 0],
        [1, 1, 0],
        [1, 1, 0],
        [1, 1, 0],
        [1, 0, 1],
        [0, 1, 0],
        [0, 0, 0],
        [0, 0, 0],
    ];
    let ma = metric(&a);
    let mb = metric(&b);
    r.nb(2, "traces_a", triples(&a));
    r.nb(2, "traces_b", triples(&b));
    r.nb(2, "metrics_a", ma.clone());
    r.nb(2, "metrics_b", mb.clone());
    r.nb(
        2,
        "comparison",
        frame(
            json!([
                "System",
                "LPR",
                "GPR",
                "bar(Delta)",
                "NGD Rate",
                "PGD Rate",
                "ZDR Rate"
            ]),
            vec![
                comparison_row("System A (Pure Blindness)", &ma),
                comparison_row("System B (Dynamic Rescues)", &mb),
            ],
        ),
    );
    let grid = linspace(0., 1., 100);
    let l: Vec<Vec<f64>> = grid.iter().map(|_| grid.clone()).collect();
    let g: Vec<Vec<f64>> = grid.iter().map(|y| vec![*y; 100]).collect();
    let delta: Vec<Vec<f64>> = grid
        .iter()
        .map(|y| grid.iter().map(|x| y - x).collect())
        .collect();
    r.nb(2, "lpr_vals", json!(grid));
    r.nb(2, "gpr_vals", json!(grid));
    r.nb(2, "L", json!(l));
    r.nb(2, "G", json!(g));
    r.nb(2, "Delta_grid", json!(delta));
    let za = (-0.4_f64).exp();
    let zb = (-0.6_f64).exp();
    let zc = (-0.5_f64).exp();
    let zd = (-0.8_f64).exp();
    let composed = zc * za + zd * zb;
    let direct = (-0.9_f64).exp() + (-1.4_f64).exp();
    r.nb(
        3,
        "valid_g1",
        json!(g1(
            &[(0, 1, 0), (0, 2, 1)],
            &[(1, 3, 0), (2, 3, 1)],
            &[(0, 0), (1, 1)]
        )),
    );
    r.nb(3, "violations", json!([]));
    for (name, value) in [
        ("z_b1_a", za),
        ("z_b2_a", zb),
        ("z_c_b1", zc),
        ("z_c_b2", zd),
        ("z_composed_sum", composed),
        ("z_direct", direct),
        ("rke", composition_error(direct, composed).0),
        ("nrke", composition_error(direct, composed).1),
        ("z_direct_broken", (-1.4_f64).exp()),
        ("r_eval", -(-(0.4_f64 + 0.5)).exp()),
        ("difference", (-1.4_f64).exp() - composed),
    ] {
        r.nb(3, name, json!(value));
    }
    let vacuous = vec![[1, 1, 1], [1, 1, 0], [1, 1, 0]];
    let broken = vec![[0, 1, 0], [0, 0, 0]];
    r.nb(4, "vacuous_traces", triples(&vacuous));
    r.nb(4, "broken_traces", triples(&broken));
    r.nb(4, "healthy_traces", triples(&phone));
    for (name, ts, cut) in [
        ("flags_vacuous", &vacuous, Cut::Absent),
        ("flags_broken", &broken, Cut::Absent),
        ("flags_healthy", &phone, Cut::Absent),
        ("flags_unassessed", &phone, Cut::UnassessedSingleton),
        ("flags_interior", &phone, Cut::UnassessedSingleton),
        ("flags_terminal", &phone, Cut::TerminalSingleton),
    ] {
        r.nb(4, name, json!(flags(ts, cut)));
    }
    let labels = [
        "NO_LISTED_DEGENERACY_OBSERVED",
        "VACUOUS_LOCAL",
        "ALL_REJECTING",
        "OBSERVED_AGREEMENT_SAMPLE_LEVEL",
        "CONSTANT_GLOBAL_ACCEPT",
        "TRIVIAL_SLICE",
    ];
    let cases = vec![
        (phone.clone(), Cut::Absent),
        (vacuous, Cut::Absent),
        (broken, Cut::Absent),
        (vec![[1, 1, 1], [0, 1, 0]], Cut::Absent),
        (vec![[1, 0, 1], [0, 1, 1]], Cut::Absent),
        (phone.clone(), Cut::TerminalSingleton),
    ];
    let matrix: Vec<Vec<u8>> = cases
        .iter()
        .map(|(ts, cut)| {
            let fs = flags(ts, *cut);
            labels
                .iter()
                .map(|name| u8::from(fs.contains(name)))
                .collect()
        })
        .collect();
    r.nb(4, "flag_labels", json!(labels));
    r.nb(4, "status_matrix", json!(matrix));
    r.nb(
        4,
        "audit_cases",
        json!([
            "No Listed Degeneracy (Phone Test)",
            "Vacuous Local Checks",
            "All-Rejecting Evaluators",
            "Observed Agreement",
            "Constant Global Accept",
            "Terminal Slice Collapse"
        ]),
    );
    let weight = (-(0.5_f64 + 0.5)).exp();
    r.nb(5, "r_eval", json!(weight - weight));
    let candidates = vec![vec![0.8, 0.7, 0.9], vec![0.9, 0., 0.8], vec![0.4, 0.5, 0.4]];
    let dist = normalized_product_of_experts(&candidates).unwrap();
    let names = [
        "Candidate 0 (Consensus)",
        "Candidate 1 (Single Flaw)",
        "Candidate 2 (Mediocre)",
    ];
    let rows = candidates
        .iter()
        .zip(&dist)
        .enumerate()
        .map(|(i, (row, p))| {
            json!([
                names[i],
                row[0],
                row[1],
                row[2],
                row[0] * row[1] * row[2],
                format!("{:.1}%", 100. * p)
            ])
        })
        .collect();
    r.nb(
        5,
        "df_poe",
        frame(
            json!([
                "Candidate",
                "Expert 1",
                "Expert 2",
                "Expert 3",
                "Raw PoE Product",
                "Normalized PoE Share"
            ]),
            rows,
        ),
    );
    r.nb(5, "candidates", json!(candidates));
    r.nb(5, "poe_dist", json!(dist));
    let alpha = linspace(0.01, 0.99, 200);
    let (c, d, s) = activation_density_curve(
        &alpha,
        Parameters {
            c_base: 0.,
            gamma_c: 0.5,
            d_base: 0.,
            kappa: 0.6,
            gamma_d: 1.5,
        },
    );
    let best = first_argmax(&s).unwrap();
    r.nb(5, "opt_idx", json!(best));
    r.nb(5, "alpha_opt", json!(alpha[best]));
    r.nb(5, "s_opt", json!(s[best]));
    r.nb(5, "alpha", json!(alpha));
    r.nb(5, "C", json!(c));
    r.nb(5, "D", json!(d));
    r.nb(5, "S", json!(s));
    let k: Vec<f64> = (1..=14).map(|k| k as f64).collect();
    let pass: Vec<_> = k.iter().map(|k| 0.95_f64.powf(*k)).collect();
    let refusal: Vec<_> = pass.iter().map(|p| 1. - p).collect();
    r.nb(5, "K_vals", json!(k));
    r.nb(5, "poe_pass", json!(pass));
    r.nb(5, "poe_refusal", json!(refusal));
    let cancellation = vec![[1, 1, 0], [0, 1, 1]];
    r.nb(6, "sample", triples(&cancellation));
    r.nb(6, "report", metric(&cancellation));
    r.nb(6, "valid", json!(g1(&[(0, 1, 0)], &[(1, 2, 0)], &[])));
    r.nb(6, "expanded", json!(four_term(1., 1., 2., 3., -1., 5.)));
    r.nb(
        6,
        "nonzero_expanded",
        json!(four_term(0., 1., 2., 3., 1., 5.)),
    );
    assert_eq!(
        normalized_product_of_experts(&[vec![1., 0.], vec![0., 1.]]),
        Err(PoeError::EmptyJointSupport)
    );
    r.nb(7, "phone", triples(&phone));
    r.nb(7, "honest", triples(&phone));
    r.nb(7, "report", m);
    for (i, name) in ["e1", "e2", "eg"].iter().enumerate() {
        r.nb(
            7,
            name,
            json!(phone.iter().map(|t| t[i]).collect::<Vec<_>>()),
        );
    }
    r.nb(
        7,
        "delta",
        json!(phone
            .iter()
            .map(|t| t[2] as i8 - (t[0] * t[1]) as i8)
            .collect::<Vec<_>>()),
    );
    let clean = vec![[1, 1, 1]];
    let lggr = vec![[1, 1, 0]];
    let vacuous = vec![[1, 1, 0]; 4];
    r.nb(7, "clean", triples(&clean));
    r.nb(7, "lggr", triples(&lggr));
    r.nb(7, "r_clean", metric(&clean));
    r.nb(7, "r_lggr", metric(&lggr));
    r.nb(7, "vacuous", triples(&vacuous));
    r.nb(7, "flags", json!(flags(&vacuous, Cut::Absent)));

    r.nb(3,"pos",json!({"map":[[{"label":"Sa_Init"},[0.1,0.5]],[{"label":"Sb1_CheckpointA"},[0.5,0.8]],[{"label":"Sb2_CheckpointB"},[0.5,0.2]],[{"label":"Sc_Goal"},[0.9,0.5]]]}));
    for (name, start, end, actions, raw, prob) in [
        (
            "seg1_b1",
            "Sa_Init",
            "Sb1_CheckpointA",
            "step1_fast",
            0.4,
            0.6,
        ),
        (
            "seg1_b2",
            "Sa_Init",
            "Sb2_CheckpointB",
            "step1_deep",
            0.6,
            0.4,
        ),
        (
            "seg2_b1",
            "Sb1_CheckpointA",
            "Sc_Goal",
            "step2_standard",
            0.5,
            0.7,
        ),
        (
            "seg2_b2",
            "Sb2_CheckpointB",
            "Sc_Goal",
            "step2_heavy",
            0.8,
            0.3,
        ),
    ] {
        r.nb(3,name,json!({"start_state":{"label":start},"end_state":{"label":end},"actions":[actions],"cost":0.,"risk":0.,"proposal_prob":prob,"raw_action":raw,"metadata":{}}));
    }

    let segment = |start: &str, end: &str, action: &str| json!({"start_state":{"label":start},"end_state":{"label":end},"actions":[action],"cost":0.,"risk":0.,"proposal_prob":1.,"raw_action":0.,"metadata":{}});
    let left = vec![segment("a", "b", "draft"), segment("a", "b", "revise")];
    let right = vec![segment("b", "c", "check")];
    let paths: Vec<_> = left
        .iter()
        .flat_map(|l| {
            right
                .iter()
                .map(move |rr| json!({"segment_1":l,"segment_2":rr}))
        })
        .collect();
    r.nb(0, "left", json!(left));
    r.nb(0, "right", json!(right));
    r.nb(0, "global_paths", json!(paths));
    r.put(
        "nb00.headless_defect",
        "/notebooks/0/cells/2/output",
        json!("{'local product': 1, 'global verdict': 0, 'Delta_E': -1}\n"),
    );
    let mut triples_output = String::from("Headless fallback — every Boolean triple:\n");
    for a in 0_u8..2 {
        for b in 0_u8..2 {
            for g in 0_u8..2 {
                let delta = g as i8 - (a * b) as i8;
                let kind = match delta {
                    -1 => "NGD — local steps green, composed task red",
                    0 => "ZDR — local product agrees with global",
                    1 => "PGD — local product red, global green",
                    _ => unreachable!(),
                };
                triples_output.push_str(&format!(
                    "E1={a}  E2={b}  Eg={g}  =>  Delta_E={delta}  ({kind})\n"
                ));
            }
        }
    }
    for i in [1, 2, 3, 4, 5, 7] {
        r.put(
            &format!("nb{i:02}.boolean_output"),
            &format!("/notebooks/{i}/cells/1/output"),
            json!(triples_output),
        );
    }
    r.put("nb05.cancellation_output","/notebooks/5/cells/2/output",json!(format!("Path 1 (PGD) Defect contribution: +1 * exp(-1.0) = +{weight:.6}\nPath 2 (NGD) Defect contribution: -1 * exp(-1.0) = -{weight:.6}\nNet Aggregate Residual R_Eval    : 0.0e+00\n\n[CAUTION CONFIRMED] R_Eval is EXACTLY ZERO, yet 100% of paths have evaluator defects!\n")));
    let missing = usize::from(!g1(&[(0, 1, 0)], &[(1, 2, 0)], &[]));
    r.put(
        "nb06.headless_g1",
        "/notebooks/6/cells/3/output",
        json!(format!("{{'G1': False, 'violation count': {missing}}}\n")),
    );
    // Bind the recomputed values to every data-bearing plotted series as well
    // as the notebook namespace; decoration and original rendering are archived.
    for (fig, axis, line, x, y) in [
        (0, 1, 0, "publication.alphas", "publication.cap"),
        (0, 1, 1, "publication.alphas", "publication.def_rate"),
        (0, 1, 2, "publication.alphas", "publication.net_succ"),
        (0, 3, 0, "publication.k_stages", "publication.gate_pass"),
        (0, 3, 1, "publication.k_stages", "publication.gate_refusal"),
        (
            0,
            3,
            2,
            "publication.k_stages",
            "publication.voting_defect_model",
        ),
        (6, 0, 0, "nb05.alpha", "nb05.C"),
        (6, 0, 1, "nb05.alpha", "nb05.D"),
        (6, 0, 2, "nb05.alpha", "nb05.S"),
        (6, 1, 0, "nb05.K_vals", "nb05.poe_pass"),
        (6, 1, 1, "nb05.K_vals", "nb05.poe_refusal"),
    ] {
        for (coordinate, key) in [("x", x), ("y", y)] {
            let value = r.values[key].clone();
            r.put(
                &format!("plot.{fig}.{axis}.{line}.{coordinate}"),
                &format!("/figures/{fig}/axes/{axis}/lines/{line}/{coordinate}"),
                value,
            );
        }
    }
    for (fig, axis, values) in [
        (
            1,
            0,
            vec![
                f(&r.values["nb00.report"], "lpr"),
                f(&r.values["nb00.report"], "gpr"),
                f(&r.values["nb00.report"], "mean_delta_e"),
                f(&r.values["nb00.report"], "ngd_all"),
                f(&r.values["nb00.report"], "egd"),
            ],
        ),
        (2, 0, vec![0.6, 0.2]),
        (0, 2, vec![0., 0.4, 0.15, 0., 0., 0.25, 1., 0.6, 0.6]),
        (
            3,
            1,
            vec![
                f(&ma, "ngd_all"),
                f(&ma, "pgd"),
                f(&ma, "zdr"),
                f(&mb, "ngd_all"),
                f(&mb, "pgd"),
                f(&mb, "zdr"),
            ],
        ),
        (
            7,
            0,
            vec![
                f(&r.values["nb06.report"], "mean_delta_e"),
                f(&r.values["nb06.report"], "egd"),
            ],
        ),
        (
            8,
            0,
            (0..3)
                .flat_map(|j| phone.iter().map(move |t| t[j] as f64))
                .collect(),
        ),
    ] {
        for (i, value) in values.into_iter().enumerate() {
            r.put(
                &format!("plot.{fig}.{axis}.bar{i}"),
                &format!("/figures/{fig}/axes/{axis}/patches/{i}/height"),
                if fig == 8 {
                    json!(value as u64)
                } else {
                    json!(value)
                },
            );
        }
    }
    let matrix = r.values["nb04.status_matrix"].clone();
    r.put("plot.5.audit_matrix", "/figures/5/axes/0/images/0", matrix);
    r
}
/// Segment identities remain distinct even when endpoints coincide.
pub fn g1(left: &[(u8, u8, u8)], right: &[(u8, u8, u8)], actual: &[(usize, usize)]) -> bool {
    let expected: std::collections::BTreeSet<_> = left
        .iter()
        .enumerate()
        .flat_map(|(i, l)| {
            right
                .iter()
                .enumerate()
                .filter_map(move |(j, r)| (l.1 == r.0).then_some((i, j)))
        })
        .collect();
    actual.len() == expected.len()
        && actual
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>()
            == expected
}
pub fn four_term(e1: f64, e2: f64, w1: f64, w2: f64, d: f64, wd: f64) -> f64 {
    e1 * e2 * w1 * w2 + d * w1 * w2 + e1 * e2 * wd + d * wd
}

/// Decode the archival capture. Array offsets are checked before slicing;
/// little-endian bits, shape and every array hash remain part of custody.
pub fn decode(value: &Value, bytes: &[u8]) -> Result<Value, String> {
    use sha2::{Digest, Sha256};
    if let Some(bits) = value.get("f64") {
        let bits = bits
            .as_str()
            .ok_or("non-string f64 bits")?
            .parse::<u64>()
            .map_err(|e| e.to_string())?;
        let x = f64::from_bits(bits);
        return if x.is_finite() {
            Ok(json!(x))
        } else {
            Err("nonfinite source float".into())
        };
    }
    if value.get("array_f64") == Some(&json!(true)) {
        let offset = value["offset"].as_u64().ok_or("array offset")? as usize;
        let size = value["bytes"].as_u64().ok_or("array bytes")? as usize;
        let end = offset.checked_add(size).ok_or("array offset overflow")?;
        let raw = bytes.get(offset..end).ok_or("array out of bounds")?;
        if format!("{:x}", Sha256::digest(raw)) != value["sha256"].as_str().ok_or("array hash")? {
            return Err("array hash mismatch".into());
        }
        let shape: Vec<usize> = value["shape"]
            .as_array()
            .ok_or("array shape")?
            .iter()
            .map(|x| x.as_u64().map(|x| x as usize).ok_or("array dimension"))
            .collect::<Result<_, _>>()?;
        if shape.is_empty() || shape.len() > 2 {
            return Err("unexpected source array rank".into());
        }
        let count = shape
            .iter()
            .try_fold(1_usize, |n, &d| n.checked_mul(d))
            .ok_or("array shape overflow")?;
        if count.checked_mul(8) != Some(size) {
            return Err("array shape/bytes mismatch".into());
        }
        let mut vals = vec![];
        for chunk in raw.chunks_exact(8) {
            let x = f64::from_le_bytes(chunk.try_into().unwrap());
            if !x.is_finite() {
                return Err("nonfinite source array".into());
            }
            vals.push(json!(x));
        }
        if shape.len() == 1 {
            return Ok(json!(vals));
        }
        if shape[1] == 0 {
            return Ok(json!((0..shape[0])
                .map(|_| Vec::<Value>::new())
                .collect::<Vec<_>>()));
        }
        return Ok(json!(vals
            .chunks_exact(shape[1])
            .map(|r| r.to_vec())
            .collect::<Vec<_>>()));
    }
    if value.get("dataclass").is_some() {
        return decode(&value["fields"], bytes);
    }
    if value.get("enum").is_some() {
        return Ok(value["name"].clone());
    }
    match value {
        Value::Array(a) => Ok(Value::Array(
            a.iter()
                .map(|v| decode(v, bytes))
                .collect::<Result<_, _>>()?,
        )),
        Value::Object(o) => Ok(Value::Object(
            o.iter()
                .map(|(k, v)| Ok((k.clone(), decode(v, bytes)?)))
                .collect::<Result<_, String>>()?,
        )),
        _ => Ok(value.clone()),
    }
}
#[derive(Default, Debug)]
pub struct Comparison {
    pub scalar_numbers: usize,
    pub float_bit_differences: usize,
    pub exact_atoms: usize,
    pub max_absolute_difference: f64,
}
/// 32 epsilon times max(1, |reference|). Exact integer counts, booleans and
/// text are separate comparisons. This is a platform numerical tolerance.
pub fn compare(
    actual: &Value,
    expected: &Value,
    where_: &str,
    stats: &mut Comparison,
) -> Result<(), String> {
    match (actual, expected) {
        (Value::Number(a), Value::Number(b)) => {
            stats.scalar_numbers += 1;
            if b.is_i64() || b.is_u64() {
                if a.as_i64() != b.as_i64() {
                    return Err(format!("{where_}: integer mismatch {a} != {b}"));
                }
                return Ok(());
            }
            let a = a.as_f64().ok_or("actual number")?;
            let b = b.as_f64().ok_or("expected number")?;
            let diff = (a - b).abs();
            let limit = 32. * f64::EPSILON * b.abs().max(1.);
            if !a.is_finite() || !b.is_finite() || diff > limit {
                return Err(format!(
                    "{where_}: float mismatch {a:.17e} != {b:.17e}, limit={limit:e}"
                ));
            }
            stats.float_bit_differences += usize::from(a.to_bits() != b.to_bits());
            stats.max_absolute_difference = stats.max_absolute_difference.max(diff);
            Ok(())
        }
        (Value::Array(a), Value::Array(b)) => {
            if a.len() != b.len() {
                return Err(format!("{where_}: array length mismatch"));
            }
            for (i, (a, b)) in a.iter().zip(b).enumerate() {
                compare(a, b, &format!("{where_}/{i}"), stats)?;
            }
            Ok(())
        }
        (Value::Object(a), Value::Object(b)) => {
            if a.len() != b.len() || a.keys().ne(b.keys()) {
                return Err(format!("{where_}: object keys mismatch"));
            }
            for (k, a) in a {
                compare(a, &b[k], &format!("{where_}/{k}"), stats)?;
            }
            Ok(())
        }
        _ => {
            stats.exact_atoms += 1;
            if actual == expected {
                Ok(())
            } else {
                Err(format!("{where_}: atom mismatch {actual} != {expected}"))
            }
        }
    }
}
pub fn verify(r: &Reproduction, capture: &Value, bytes: &[u8]) -> Result<Comparison, String> {
    use sha2::{Digest, Sha256};
    if capture["schema"] != "omega_codex.lggr_p2_original_capture/1" {
        return Err("capture schema".into());
    }
    if capture["arrays"]["bytes"].as_u64() != Some(bytes.len() as u64)
        || capture["arrays"]["sha256"] != format!("{:x}", Sha256::digest(bytes))
    {
        return Err("capture binary custody".into());
    }
    if capture["source_generator_unchanged"] != true
        || capture["render_errors"] != json!([])
        || capture["empirical_data"] != false
    {
        return Err("capture status".into());
    }
    let nbs = capture["notebooks"].as_array().ok_or("notebooks")?;
    if nbs.len() != 8 || capture["figures"].as_array().ok_or("figures")?.len() != 9 {
        return Err("capture producer coverage".into());
    }
    let mut cells = 0;
    for nb in nbs {
        if nb["all_code_cells_completed"] != true {
            return Err("notebook incomplete".into());
        }
        for cell in nb["cells"].as_array().ok_or("cells")? {
            if cell["status"] != "PASS" {
                return Err("cell did not pass".into());
            }
            cells += 1;
        }
    }
    if cells != 37 {
        return Err("capture cell coverage".into());
    }
    if r.values.keys().ne(r.reference.keys()) {
        return Err("unmapped output".into());
    }
    let mut stats = Comparison::default();
    for (name, pointer) in &r.reference {
        let source = capture
            .pointer(pointer)
            .ok_or_else(|| format!("missing reference {pointer}"))?;
        let expected = decode(source, bytes)?;
        compare(&r.values[name], &expected, name, &mut stats)?;
    }
    Ok(stats)
}

/// Original default normalization epsilon; absolute and signed residuals differ.
pub fn composition_error(direct: f64, composed: f64) -> (f64, f64) {
    let rke = (direct - composed).abs();
    (rke, rke / (direct + 1e-12))
}
