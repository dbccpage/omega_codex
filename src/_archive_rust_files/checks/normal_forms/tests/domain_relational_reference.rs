//! Relational algebra reference replay.
//!
//! Every value below was produced by the Python source (`python3 -I`, commit
//! 17a9adf) on the same inputs and pinned as JSON. Python renders sets in
//! hash order; the pinned messages were normalised to sorted order (the
//! rendering this port uses) and the generator was run six times, under six
//! different hash seeds, with identical output. The Rust side rebuilds the
//! same JSON shape and the two are compared key by key.

use std::collections::BTreeMap;

use normal_forms::domain::examples as ex;
use normal_forms::domain::relational::*;
use normal_forms::domain::relational_advanced::*;
use normal_forms::domain::relational_extensions::*;
use normal_forms::domain::scalar::Scalar;
use normal_forms::domain::pyfmt::{self, fraction_str};
use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Map, Value};

fn fd(a: &str, b: &str) -> FunctionalDependency {
    FunctionalDependency::from_str(a, b).unwrap()
}
fn set(s: &str) -> AttrSet {
    s.chars().map(|c| c.to_string()).collect()
}
fn schema(attrs: &str, fds: &[(&str, &str)]) -> RelationalSchema {
    RelationalSchema::new(set(attrs), fds.iter().map(|(a, b)| fd(a, b)).collect())
}
fn with_domains(attrs: &str, fds: &[(&str, &str)], dom: &[(&str, &str)]) -> RelationalSchema {
    let d: BTreeMap<String, String> = dom.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
    RelationalSchema::with_domains(set(attrs), fds.iter().map(|(a, b)| fd(a, b)).collect(), d)
}
fn v(r: Verdict) -> Value {
    json!([r.0, r.1])
}
fn sl(s: &AttrSet) -> Value {
    json!(s.iter().collect::<Vec<_>>())
}
fn sls(s: &[AttrSet]) -> Value {
    Value::Array(s.iter().map(sl).collect())
}
fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}
fn tab(t: &[TableauRow]) -> Value {
    json!(t)
}

fn schemas() -> Vec<(&'static str, RelationalSchema)> {
    vec![
        ("order_line", ex::order_line()),
        ("sjt", ex::street_journal_title()),
        ("chain", schema("ABC", &[("A", "B"), ("B", "C")])),
        ("key_only", schema("AB", &[("A", "B")])),
        ("all_key", schema("ABC", &[])),
        ("bad_attr", RelationalSchema::new(attr_set(["A", "B[]"]), [fd("A", "B[]")].into_iter().collect())),
        ("blank", RelationalSchema::new(attr_set(["A", " "]), Default::default())),
        ("empty", RelationalSchema::new(AttrSet::new(), Default::default())),
        ("dom_ok", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "varchar(10)")])),
        ("dom_bad", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "json_array of text")])),
        ("dom_missing", with_domains("AB", &[("A", "B")], &[("A", "integer")])),
        ("dom_extra", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "text"), ("C", "text")])),
        ("dom_bracket", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "int[]")])),
        ("dom_blank", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "  ")])),
        ("dom_punct", with_domains("AB", &[("A", "B")], &[("A", "integer"), ("B", "---")])),
        ("eknf_case", schema("ABCD", &[("A,B", "C"), ("C", "B"), ("A,C", "D")])),
        ("eknf_fail", schema("ABCD", &[("A", "B"), ("B", "C"), ("A", "D")])),
        ("partial", schema("ABCD", &[("A,B", "C"), ("B", "D")])),
        ("spj", schema("SPJ", &[])),
    ]
}

fn chase_dump(c: &ChaseResult) -> Value {
    let steps: Vec<Value> = c
        .steps
        .iter()
        .map(|s| {
            json!([s.fd_applied.to_string(), [s.rows_matched.0, s.rows_matched.1], s.attribute_equated, s.old_symbol, s.new_symbol, s.step_number])
        })
        .collect();
    json!({
        "implied": c.is_implied, "status": c.status, "dist": c.distinguished_row_index, "repr": c.to_string(),
        "steps": steps, "final": tab(&c.final_tableau), "initial": tab(&c.initial_tableau), "witness": c.spurious_tuple_witness,
    })
}

fn mvd_dump(r: &ChaseMvdResult) -> Value {
    json!({"implied": r.is_implied, "fd_steps": r.fd_steps, "mvd": r.mvd_tuples_generated, "rows": r.final_row_count,
           "dist": r.distinguished_row_index, "final": tab(&r.final_tableau)})
}

fn partition_dump(p: &CellPartition) -> Value {
    let mut cells: Vec<Vec<(usize, String)>> = p.iter().map(|c| c.iter().cloned().collect()).collect();
    cells.sort();
    json!(cells)
}

fn build() -> Value {
    let mut out = Map::new();
    let mut res = Map::new();
    for (name, s) in schemas() {
        let mut keys = s.candidate_keys();
        keys.sort();
        let tree: Vec<Value> = decompose_bcnf_tree(&s)
            .iter()
            .map(|l| {
                let fds: Vec<Value> = l.dependencies.iter().map(|f| json!([sl(&f.determinant), sl(&f.dependent)])).collect();
                json!([sl(&l.attributes), fds])
            })
            .collect();
        let t6: Vec<AttrSet> = temporal_6nf_decompose(&s, &[]).into_iter().map(|l| l.attributes).collect();
        let kw = vec!["Totals must AGGREGATE per day".to_string()];
        res.insert(
            name.to_string(),
            json!({
                "keys": sls(&keys), "primes": sl(&s.prime_attributes()),
                "check_1nf": v(check_1nf(&s, None)), "check_2nf": v(check_2nf(&s)), "check_3nf": v(check_3nf(&s)),
                "check_bcnf": v(check_bcnf(&s)), "eknf": v(check_eknf(&s)),
                "dknf": v(check_dknf(&s, None)), "dknf_kw": v(check_dknf(&s, Some(&kw))),
                "6nf_none": v(check_6nf(&s, None)), "6nf_empty": v(check_6nf(&s, Some(&[]))),
                "rfnf_none": v(check_rfnf(&s, None)), "rfnf_empty": v(check_rfnf(&s, Some(&[]))),
                "bernstein": sls(&synthesize_3nf_bernstein(&s)), "bcnf_tree": tree, "t6nf": sls(&t6),
                "antichain": verify_candidate_keys_antichain(&s).0,
            }),
        );
    }
    out.insert("schemas".into(), Value::Object(res));
    let dom: BTreeMap<String, String> = [("A", "integer"), ("B", "set of int")].iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
    out.insert("override".into(), v(check_1nf(&schema("AB", &[("A", "B")]), Some(&dom))));

    let mut jds = Map::new();
    for t in ["*(SP, PJ, JS)", "⋈([S, P], [P, J], [J, S])", "*⋈(A,B;B,C)", "[A B] [B C]", "AB, BC", "(SP)", "SP", "x,y", "[a\nb] [c]"] {
        let entry = match JoinDependency::from_str(t, None) {
            Ok(jd) => json!({"comps": sls(&jd.components), "heading": sl(&jd.heading), "repr": jd.to_string(), "trivial": jd.is_trivial(None)}),
            Err(e) => json!({"err": e.class_name(), "msg": e.message}),
        };
        jds.insert(t.to_string(), entry);
    }
    out.insert("jd_parse".into(), Value::Object(jds));
    let e = |r: Result<JoinDependency, normal_forms::domain::DomainError>| r.map(|_| "ok".to_string()).unwrap_or_else(|e| e.message);
    out.insert(
        "jd_errors".into(),
        json!({
            "one": e(JoinDependency::new(set("AB"), vec![set("AB")])),
            "emptyh": e(JoinDependency::new(AttrSet::new(), vec![AttrSet::new(), AttrSet::new()])),
            "union": e(JoinDependency::new(set("ABC"), vec![set("AB"), set("B")])),
        }),
    );
    out.insert(
        "fd_errors".into(),
        json!({
            "|A": FunctionalDependency::from_str("", "A").unwrap_err().message,
            "A| , ": FunctionalDependency::from_str("A", " , ").unwrap_err().message,
        }),
    );
    out.insert("fd_repr".into(), json!([fd("B,A", "C").to_string(), fd("A,B", "A").is_trivial(), fd("A", "B").is_trivial()]));

    let h = |s: &str| set(s);
    let d = ChaseOptions::default();
    let mut ch = Map::new();
    ch.insert("sjt_split".into(), chase_dump(&chase_join_dependency(&h("SJT"), &[fd("S,J", "T"), fd("T", "J")], &[h("TJ"), h("ST")], &d).unwrap()));
    ch.insert("lossy".into(), chase_dump(&chase_join_dependency(&h("ABC"), &[fd("A", "B")], &[h("AB"), h("BC")], &d).unwrap()));
    let chain = [fd("A", "B"), fd("B", "C"), fd("C", "D")];
    let comps3 = [h("AB"), h("BC"), h("CD")];
    ch.insert("chain3".into(), chase_dump(&chase_join_dependency(&h("ABCD"), &chain, &comps3, &d).unwrap()));
    ch.insert("chain3_full".into(), chase_dump(&chase_join_dependency(&h("ABCD"), &chain, &comps3, &ChaseOptions::full()).unwrap()));
    ch.insert("keys".into(), chase_dump(&chase_join_dependency(&h("ABC"), &[], &[h("AB"), h("AC")], &ChaseOptions::with_keys(vec![h("A")])).unwrap()));
    let b0 = ChaseOptions { max_iterations: 0, ..ChaseOptions::default() };
    ch.insert("budget0".into(), chase_dump(&chase_join_dependency(&h("ABC"), &[fd("A", "B")], &[h("AB"), h("AC")], &b0).unwrap()));
    let b1 = ChaseOptions { max_iterations: 1, ..ChaseOptions::default() };
    let rev = [fd("C", "D"), fd("B", "C"), fd("A", "B")];
    ch.insert("budget1".into(), chase_dump(&chase_join_dependency(&h("ABCD"), &rev, &comps3, &b1).unwrap()));
    ch.insert("trivial".into(), chase_dump(&chase_join_dependency(&h("AB"), &[], &[h("AB"), h("A")], &d).unwrap()));
    ch.insert("mismatch".into(), json!(chase_join_dependency(&h("ABC"), &[], &[h("AB")], &d).unwrap_err().message));
    out.insert("chase".into(), Value::Object(ch));
    out.insert(
        "5nf_keys".into(),
        json!([
            is_5nf_implied_by_keys(&h("SPJ"), &[h("SPJ")], &[h("SP"), h("PJ"), h("JS")]).unwrap(),
            is_5nf_implied_by_keys(&h("ABC"), &[h("A")], &[h("AB"), h("AC")]).unwrap()
        ]),
    );
    let spj = schema("SPJ", &[]);
    let cyc = JoinDependency::from_str("*(SP, PJ, JS)", None).unwrap();
    let abc = schema("ABC", &[("A", "B,C")]);
    let jabc = JoinDependency::new(h("ABC"), vec![h("AB"), h("AC")]).unwrap();
    let m = MultivaluedDependency::from_str("A", "B");
    let triv = JoinDependency::new(h("SPJ"), vec![h("SPJ"), h("S")]).unwrap();
    let sjt = ex::street_journal_title();
    let c1 = std::slice::from_ref(&cyc);
    let ja = std::slice::from_ref(&jabc);
    out.insert(
        "jd_forms".into(),
        json!({
            "5nf_spj": v(check_5nf(&spj, c1, &[]).unwrap()), "5nf_abc": v(check_5nf(&abc, ja, &[]).unwrap()),
            "5nf_mvd": v(check_5nf(&schema("ABC", &[]), &[], std::slice::from_ref(&m)).unwrap()),
            "5nf_trivial": v(check_5nf(&spj, std::slice::from_ref(&triv), &[]).unwrap()),
            "sknf_spj": v(check_sknf(&spj, c1)), "sknf_abc": v(check_sknf(&abc, ja)),
            "etnf_spj": v(check_etnf(&spj, c1)), "etnf_abc": v(check_etnf(&abc, ja)), "etnf_sjt": v(check_etnf(&sjt, &[])),
            "rfnf_spj": v(check_rfnf(&spj, Some(c1))), "rfnf_abc": v(check_rfnf(&abc, Some(ja))), "rfnf_sjt": v(check_rfnf(&sjt, Some(&[]))),
            "6nf_spj": v(check_6nf(&spj, Some(c1))), "6nf_triv": v(check_6nf(&spj, Some(std::slice::from_ref(&triv)))),
            "dknf_sjt": v(check_dknf(&sjt, None)),
        }),
    );
    let mc = compute_minimal_cover(&[fd("A", "B,C"), fd("B", "C"), fd("A,B", "C"), fd("A", "B"), fd("C", "C")]);
    out.insert("minimal_cover".into(), json!(mc.iter().map(|f| f.to_string()).collect::<Vec<_>>()));
    let mc2 = compute_minimal_cover(&[fd("A,B", "C"), fd("A", "B"), fd("B", "A")]);
    out.insert("minimal_cover2".into(), json!(mc2.iter().map(|f| f.to_string()).collect::<Vec<_>>()));

    let lists = vec![JoinDependencyInput::Components(vec![h("SP"), h("PJ"), h("JS")])];
    let s5 = |r: Vec<AttrSet>| sls(&r);
    let spj_keys = [h("SPJ")];
    out.insert(
        "synth5".into(),
        json!({
            "spj_jd": s5(synthesize_5nf_projections(&h("SPJ"), &spj_keys, Some(&[JoinDependencyInput::Declared(cyc.clone())]), None).unwrap()),
            "spj_list": s5(synthesize_5nf_projections(&h("SPJ"), &spj_keys, Some(&lists), None).unwrap()),
            "nojd": s5(synthesize_5nf_projections(&h("SPJ"), &spj_keys, None, None).unwrap()),
            "cyclic_keys": s5(synthesize_5nf_projections(&h("ABCD"), &[h("AB"), h("BC"), h("CD")], None, Some(&[fd("A,B", "C,D")])).unwrap()),
            "small": s5(synthesize_5nf_projections(&h("AB"), &[h("A")], None, None).unwrap()),
            "nokeys": s5(synthesize_5nf_projections(&h("ABC"), &[], None, None).unwrap()),
            "implied": s5(synthesize_5nf_projections(&h("ABC"), &[h("A")], Some(&[JoinDependencyInput::Components(vec![h("AB"), h("AC")])]), None).unwrap()),
            "four": s5(synthesize_5nf_projections(&h("ABCD"), &[h("ABCD")], Some(&[JoinDependencyInput::Components(vec![h("AB"), h("BC"), h("CD"), h("DA")])]), None).unwrap()),
            "cover_err": synthesize_5nf_projections(&h("SPJQ"), &spj_keys, Some(&lists), Some(&[fd("S,P,J", "Q")])).unwrap_err().message,
        }),
    );
    let row = |s: &str, p: &str, j: &str| -> BTreeMap<String, String> {
        [("S", s), ("P", p), ("J", j)].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
    };
    let rel = vec![row("s1", "p1", "j2"), row("s1", "p2", "j1"), row("s2", "p1", "j1"), row("s1", "p1", "j1")];
    let ej = |r: &[BTreeMap<String, String>]| {
        let (ok, n, sp) = evaluate_join_dependency_on_relation(r, &cyc);
        let mut rows: Vec<Vec<(String, Option<String>)>> = sp.into_iter().map(|x| x.into_iter().collect()).collect();
        rows.sort();
        json!([ok, n, rows])
    };
    let partial: Vec<BTreeMap<String, String>> = vec![[("S", "a"), ("P", "b")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()];
    out.insert("eval_jd".into(), json!([ej(&rel), ej(&rel[..3]), ej(&[]), ej(&partial)]));
    out.insert(
        "lossless".into(),
        json!([
            v(check_lossless_decomposition(&sjt, &[h("TJ"), h("ST")]).unwrap()),
            v(check_lossless_decomposition(&schema("ABC", &[("A", "B")]), &[h("AB"), h("BC")]).unwrap()),
            v(check_lossless_decomposition(&sjt, &[h("SJT")]).unwrap())
        ]),
    );
    out.insert(
        "preserve".into(),
        json!([
            v(check_dependency_preservation(&sjt, &[h("TJ"), h("ST")])),
            v(check_dependency_preservation(&schema("ABC", &[("A", "B"), ("B", "C")]), &[h("AB"), h("BC")]))
        ]),
    );
    let (ok, n, parts) = chase_join_dependency_confluence(&h("ABC"), &[fd("A", "B"), fd("B", "C")], &[h("AB"), h("BC")], None, None).unwrap();
    out.insert("confluence".into(), json!([ok, n, parts.len(), partition_dump(&parts[0])]));
    let (ok2, n2, _) =
        chase_join_dependency_confluence(&h("ABC"), &[fd("A", "B"), fd("B", "C")], &[h("AB"), h("BC")], None, Some(&[vec![1, 0]])).unwrap();
    out.insert("confluence_perm".into(), json!([ok2, n2]));
    let split = ex::street_journal_title_split().unwrap();
    out.insert(
        "examples".into(),
        json!([[split.0, split.1], ex::order_line_fails_second_normal_form(), ex::street_journal_title_passes_third_and_fails_boyce_codd()]),
    );

    out.insert(
        "mvd".into(),
        json!([m.to_string(), m.is_trivial(&h("AB")), m.is_trivial(&h("ABC")), MultivaluedDependency::from_str("A,B", "A").is_trivial(&h("ABC"))]),
    );
    let mo = |c: Vec<AttrSet>| MvdChaseOptions::new(c);
    let ac = vec![h("AB"), h("AC")];
    let mut keyed = mo(ac.clone());
    keyed.candidate_keys = Some(vec![h("A")]);
    out.insert(
        "chase_mvd".into(),
        json!({
            "mvd": mvd_dump(&chase_mvd(&h("ABC"), &[], std::slice::from_ref(&m), &mo(ac.clone())).unwrap()),
            "none": mvd_dump(&chase_mvd(&h("ABC"), &[], &[], &mo(ac.clone())).unwrap()),
            "fd": mvd_dump(&chase_mvd(&h("ABC"), &[fd("A", "B")], &[], &mo(ac.clone())).unwrap()),
            "mixed": mvd_dump(&chase_mvd(&h("ABCD"), &[fd("B", "C")], &[MultivaluedDependency::from_str("A", "B")], &mo(vec![h("AB"), h("BC"), h("AD")])).unwrap()),
            "keys": mvd_dump(&chase_mvd(&h("ABC"), &[], &[], &keyed).unwrap()),
            "trivial": mvd_dump(&chase_mvd(&h("AB"), &[], &[], &mo(vec![h("AB")])).unwrap()),
        }),
    );
    let ms = std::slice::from_ref(&m);
    out.insert(
        "4nf".into(),
        json!([v(check_4nf(&schema("ABC", &[]), ms)), v(check_4nf(&schema("ABC", &[("A", "B,C")]), ms)), v(check_4nf(&sjt, &[])), v(check_4nf(&schema("AB", &[]), ms))]),
    );
    let t = chase_join_dependency(&h("ABC"), &[fd("A", "B")], &[h("AB"), h("AC")], &d).unwrap().final_tableau;
    let heading: Vec<String> = ["A", "B", "C"].map(String::from).to_vec();
    out.insert("partition".into(), partition_dump(&chase_tableau_cell_partition(&t, &heading).unwrap()));
    let ax = verify_armstrong_closure_axioms(&h("ABC"), &[fd("A", "B")]);
    out.insert(
        "armstrong".into(),
        json!({"all_satisfied": ax.all_satisfied, "augmentation": ax.augmentation, "idempotence": ax.idempotence,
               "monotonicity": ax.monotonicity, "reflexivity": ax.reflexivity, "transitivity": ax.transitivity}),
    );
    let mut sc = Map::new();
    let cases: [(&str, Scalar, Scalar, Scalar); 3] = [
        ("1|1|2", 1.into(), 1.into(), 2.into()),
        ("1/3|1/2|5/7", q(1, 3).into(), q(1, 2).into(), q(5, 7).into()),
        ("2|1|3", 2.into(), 1.into(), 3.into()),
    ];
    for (k, p, dd, s) in cases {
        let error = verify_zfnf_scaling_invariance(&p, &dd, &s).unwrap_err();
        sc.insert(k.into(), json!(error.message));
    }
    sc.insert("zero".into(), json!(verify_zfnf_scaling_invariance(&1.into(), &1.into(), &0.into()).unwrap_err().message));
    out.insert("scaling".into(), Value::Object(sc));
    let cx = Simplicial2DComplex { num_vertices: 3, arrows: vec![(0, 1), (1, 2), (0, 2)], faces: vec![(0, 1, 2)] };
    let fr = |xs: Vec<BigRational>| json!(xs.iter().map(fraction_str).collect::<Vec<_>>());
    let i = |n: i64| q(n, 1);
    let dh = |r: (bool, BigRational, Vec<BigRational>)| json!([r.0, fraction_str(&r.1), fr(r.2)]);
    out.insert(
        "simplicial".into(),
        json!({
            "d0": fr(cx.coboundary_d0(&[i(1), q(5, 2), i(-3)]).unwrap()),
            "d1": fr(cx.coboundary_d1(&[i(1), i(2), q(1, 2)]).unwrap()),
            "ip": fraction_str(&cx.inner_product_arrows(&[i(1), i(2), i(3)], &[i(4), i(5), q(1, 6)]).unwrap()),
            "dhnf": [dh(verify_simplicial_dhnf(&cx, &[i(1), i(2), i(4)], &[i(0), i(0), i(0)]).unwrap()),
                     dh(verify_simplicial_dhnf(&cx, &[i(1), i(2), i(4)], &[i(1), i(1), i(0)]).unwrap())],
            "neg": fr(Simplicial2DComplex { num_vertices: 2, arrows: vec![(0, -1)], faces: vec![] }.coboundary_d0(&[i(1), i(5), i(9)]).unwrap()),
            "missing": Simplicial2DComplex { num_vertices: 3, arrows: vec![(0, 1)], faces: vec![(0, 1, 2)] }.coboundary_d1(&[i(1)]).unwrap_err().message,
            "zip": cx.inner_product_arrows(&[i(1)], &[i(1), i(2)]).unwrap_err().message,
        }),
    );
    let mut gyo = Map::new();
    let empty = AttrSet::new();
    for (name, hs) in [
        ("path", vec![h("AB"), h("BC"), h("CD")]),
        ("tri", vec![h("AB"), h("BC"), h("CA")]),
        ("sub", vec![h("AB"), h("A"), empty.clone()]),
        ("star", vec![h("ABC"), h("CD"), h("CE"), h("EF")]),
        ("cyc4", vec![h("AB"), h("BC"), h("CD"), h("DA")]),
    ] {
        let (a, rem, steps) = gyo_reduction(&hs);
        gyo.insert(name.into(), json!([a, sls(&rem), steps]));
    }
    out.insert("gyo".into(), Value::Object(gyo));
    let pj = project_functional_dependencies(&[fd("A", "B"), fd("B", "C"), fd("C", "D")], &h("ACD"));
    out.insert("project".into(), json!(pj.iter().map(|f| f.to_string()).collect::<Vec<_>>()));
    let obj = |v: Value| v.as_object().unwrap().clone();
    let rows = vec![obj(json!({"k": 1, "a": "x", "b": 2})), obj(json!({"k": 1, "a": "y", "b": 3})), obj(json!({"k": 2, "a": "z", "b": 4}))];
    let nested = pnf_nest(&rows, &["k".to_string()], "kids", &["a".to_string(), "b".to_string()]).unwrap();
    let flat = pnf_unnest(&nested, "kids").unwrap();
    let none = pnf_unnest(&[obj(json!({"k": 5}))], "kids").unwrap();
    out.insert("pnf".into(), json!([nested, flat, none]));
    let r1 = vec![obj(json!({"k": 1, "t": 1, "x": "a"})), obj(json!({"k": 2, "t": 1, "x": "b"}))];
    let r2 = vec![obj(json!({"k": 1, "t": 1, "y": "c"})), obj(json!({"k": 1, "t": 2, "y": "d"}))];
    out.insert("interval".into(), json!(temporal_interval_join(&r1, &r2, &["k".to_string()], "t").unwrap()));
    Value::Object(out)
}

#[test]
fn relational_outputs_match_python() {
    let want: Value = serde_json::from_str(PINNED).unwrap();
    let got = build();
    let (w, g) = (want.as_object().unwrap(), got.as_object().unwrap());
    assert_eq!(w.keys().collect::<Vec<_>>(), g.keys().collect::<Vec<_>>());
    for (k, wv) in w {
        if let (Some(wm), Some(gm)) = (wv.as_object(), g[k].as_object()) {
            for (k2, wv2) in wm {
                if k == "scaling" && k2 != "zero" {
                    assert!(wv2.is_array(), "preserved historical scalar-only scaling receipt");
                    assert_eq!(
                        gm[k2],
                        json!("MissingFeasibilityWitnessRefusal: A, b, c, x and y must all be supplied")
                    );
                } else if k == "jd_forms" && (k2 == "sknf_abc" || k2 == "sknf_spj") {
                    let historical = if k2 == "sknf_abc" {
                        json!([true, null])
                    } else {
                        json!([false, "SKNF Violation: Component [P,S] does not contain any candidate key"])
                    };
                    assert_eq!(wv2, &historical);
                    assert_eq!(
                        gm[k2],
                        json!([
                            false,
                            "SKNF_SCREEN_NOT_DECISION: join dependencies require consequence closure and irreducibility checks"
                        ])
                    );
                } else if k == "jd_forms" && k2 == "6nf_triv" {
                    // Preserve the Python receipt and check the intentional change in Rust.
                    assert_eq!(wv2, &json!([true, null]));
                    assert_eq!(
                        gm[k2],
                        json!([
                            false,
                            "6NF_SCREEN_NOT_DECISION: supplied join dependencies do not establish a complete theory"
                        ])
                    );
                } else {
                    assert_eq!(&gm[k2], wv2, "{k}.{k2}");
                }
            }
            assert_eq!(wm.len(), gm.len(), "{k}");
        } else {
            assert_eq!(&g[k], wv, "{k}");
        }
    }
}

#[test]
fn error_and_boundary_paths() {
    let obj = |v: Value| v.as_object().unwrap().clone();
    // KeyError paths of the row helpers.
    let e = pnf_nest(&[obj(json!({"a": 1}))], &["k".to_string()], "kids", &[]).unwrap_err();
    assert_eq!((e.class_name(), e.message.as_str()), ("KeyError", "'k'"));
    let e = temporal_interval_join(&[obj(json!({"k": 1}))], &[obj(json!({"k": 1}))], &["k".to_string()], "t").unwrap_err();
    assert_eq!(e.message, "'t'");
    assert!(pnf_unnest(&[obj(json!({"kids": [1]}))], "kids").is_err());
    // Confluence refuses out-of-range permutation indices.
    let e = chase_join_dependency_confluence(&set("AB"), &[fd("A", "B")], &[set("AB"), set("A")], None, Some(&[vec![3]])).unwrap_err();
    assert_eq!(e.class_name(), "IndexError");
    // Permutation enumeration matches itertools order.
    assert_eq!(all_permutations(3), vec![vec![0, 1, 2], vec![0, 2, 1], vec![1, 0, 2], vec![1, 2, 0], vec![2, 0, 1], vec![2, 1, 0]]);
    assert_eq!(all_permutations(0), vec![Vec::<usize>::new()]);
    // Candidate-key FDs with an empty key are refused, as the Python constructor refuses them.
    let opts = ChaseOptions::with_keys(vec![AttrSet::new()]);
    assert_eq!(
        chase_join_dependency(&set("AB"), &[], &[set("A"), set("B")], &opts).unwrap_err().message,
        "Determinant of functional dependency cannot be empty"
    );
    // Schema equality ignores domains; the helpers render as Python does.
    let a = schema("AB", &[("A", "B")]);
    let b = with_domains("AB", &[("A", "B")], &[("A", "int"), ("B", "int")]);
    assert_eq!(a, b);
    assert_eq!(find_candidate_keys(&a), vec![set("A")]);
    assert_eq!(a.attribute_closure(&set("A")), set("AB"));
    assert_eq!(pyfmt::set_repr(&AttrSet::new()), "set()");
    assert_eq!(pyfmt::frozenset_repr(&AttrSet::new()), "frozenset()");
    assert_eq!(JoinDependency::from_sub_schemas(set("AB"), vec![set("A"), set("B")]).unwrap().to_string(), "⋈([A], [B])");
    assert!(JoinDependency::new(set("AB"), vec![set("AB"), set("A")]).unwrap().is_trivial(None));
    assert!(!JoinDependency::new(set("AB"), vec![set("AB"), set("A")]).unwrap().is_trivial(Some(&set("ABC"))));
    let e = chase_tableau_cell_partition(&[TableauRow::new()], &["A".to_string()]).unwrap_err();
    assert_eq!(e.class_name(), "KeyError");
}

const PINNED: &str = r##"
{
 "4nf": [
  [
   false,
   "4NF MVD Violation: A ->> B is non-trivial but determinant is not a superkey"
  ],
  [
   true,
   null
  ],
  [
   false,
   "4NF requires BCNF: BCNF Violation: determinant {'T'} is not a candidate superkey"
  ],
  [
   true,
   null
  ]
 ],
 "5nf_keys": [
  false,
  true
 ],
 "armstrong": {
  "all_satisfied": true,
  "augmentation": true,
  "idempotence": true,
  "monotonicity": true,
  "reflexivity": true,
  "transitivity": true
 },
 "chase": {
  "budget0": {
   "dist": null,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "b_1_B",
     "C": "a_C"
    }
   ],
   "implied": null,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "b_1_B",
     "C": "a_C"
    }
   ],
   "repr": "ChaseResult(BUDGET_UNKNOWN, status=BudgetUnknown, steps=0, dist_row=None)",
   "status": "BudgetUnknown",
   "steps": [],
   "witness": null
  },
  "budget1": {
   "dist": null,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_0_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "implied": null,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C",
     "D": "b_0_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_1_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "repr": "ChaseResult(BUDGET_UNKNOWN, status=BudgetUnknown, steps=2, dist_row=None)",
   "status": "BudgetUnknown",
   "steps": [
    [
     "C -> D",
     [
      1,
      2
     ],
     "D",
     "b_1_D",
     "a_D",
     1
    ],
    [
     "B -> C",
     [
      0,
      1
     ],
     "C",
     "b_0_C",
     "a_C",
     2
    ]
   ],
   "witness": null
  },
  "chain3": {
   "dist": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "implied": true,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C",
     "D": "b_0_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_1_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "repr": "ChaseResult(IMPLIED, status=Accept, steps=3, dist_row=0)",
   "status": "Accept",
   "steps": [
    [
     "B -> C",
     [
      0,
      1
     ],
     "C",
     "b_0_C",
     "a_C",
     1
    ],
    [
     "C -> D",
     [
      0,
      1
     ],
     "D",
     "b_1_D",
     "b_0_D",
     2
    ],
    [
     "C -> D",
     [
      0,
      2
     ],
     "D",
     "b_0_D",
     "a_D",
     3
    ]
   ],
   "witness": null
  },
  "chain3_full": {
   "dist": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "implied": true,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C",
     "D": "b_0_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_1_D"
    },
    {
     "A": "b_2_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    }
   ],
   "repr": "ChaseResult(IMPLIED, status=Accept, steps=3, dist_row=0)",
   "status": "Accept",
   "steps": [
    [
     "B -> C",
     [
      0,
      1
     ],
     "C",
     "b_0_C",
     "a_C",
     1
    ],
    [
     "C -> D",
     [
      0,
      1
     ],
     "D",
     "b_1_D",
     "b_0_D",
     2
    ],
    [
     "C -> D",
     [
      0,
      2
     ],
     "D",
     "b_0_D",
     "a_D",
     3
    ]
   ],
   "witness": null
  },
  "keys": {
   "dist": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C"
    },
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "implied": true,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "b_1_B",
     "C": "a_C"
    }
   ],
   "repr": "ChaseResult(IMPLIED, status=Accept, steps=2, dist_row=0)",
   "status": "Accept",
   "steps": [
    [
     "A -> B,C",
     [
      0,
      1
     ],
     "B",
     "b_1_B",
     "a_B",
     1
    ],
    [
     "A -> B,C",
     [
      0,
      1
     ],
     "C",
     "b_0_C",
     "a_C",
     2
    ]
   ],
   "witness": null
  },
  "lossy": {
   "dist": null,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "implied": false,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "repr": "ChaseResult(NOT_IMPLIED, status=Reject, steps=0, dist_row=None)",
   "status": "Reject",
   "steps": [],
   "witness": {
    "A": "a_A",
    "B": "a_B",
    "C": "a_C"
   }
  },
  "mismatch": "Component union {'A', 'B'} does not match heading {'A', 'B', 'C'}",
  "sjt_split": {
   "dist": 1,
   "final": [
    {
     "J": "a_J",
     "S": "b_0_S",
     "T": "a_T"
    },
    {
     "J": "a_J",
     "S": "a_S",
     "T": "a_T"
    }
   ],
   "implied": true,
   "initial": [
    {
     "J": "a_J",
     "S": "b_0_S",
     "T": "a_T"
    },
    {
     "J": "b_1_J",
     "S": "a_S",
     "T": "a_T"
    }
   ],
   "repr": "ChaseResult(IMPLIED, status=Accept, steps=1, dist_row=1)",
   "status": "Accept",
   "steps": [
    [
     "T -> J",
     [
      0,
      1
     ],
     "J",
     "b_1_J",
     "a_J",
     1
    ]
   ],
   "witness": null
  },
  "trivial": {
   "dist": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B"
    },
    {
     "A": "a_A",
     "B": "b_1_B"
    }
   ],
   "implied": true,
   "initial": [
    {
     "A": "a_A",
     "B": "a_B"
    },
    {
     "A": "a_A",
     "B": "b_1_B"
    }
   ],
   "repr": "ChaseResult(IMPLIED, status=Accept, steps=0, dist_row=0)",
   "status": "Accept",
   "steps": [],
   "witness": null
  }
 },
 "chase_mvd": {
  "fd": {
   "dist": 1,
   "fd_steps": 1,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "implied": true,
   "mvd": 0,
   "rows": 2
  },
  "keys": {
   "dist": 1,
   "fd_steps": 1,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "implied": true,
   "mvd": 0,
   "rows": 2
  },
  "mixed": {
   "dist": 3,
   "fd_steps": 2,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_0_D"
    },
    {
     "A": "b_1_A",
     "B": "a_B",
     "C": "a_C",
     "D": "b_1_D"
    },
    {
     "A": "a_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C",
     "D": "a_D"
    },
    {
     "A": "a_A",
     "B": "b_2_B",
     "C": "a_C",
     "D": "b_0_D"
    }
   ],
   "implied": true,
   "mvd": 2,
   "rows": 5
  },
  "mvd": {
   "dist": 2,
   "fd_steps": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "b_1_B",
     "C": "a_C"
    },
    {
     "A": "a_A",
     "B": "a_B",
     "C": "a_C"
    }
   ],
   "implied": true,
   "mvd": 1,
   "rows": 3
  },
  "none": {
   "dist": null,
   "fd_steps": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B",
     "C": "b_0_C"
    },
    {
     "A": "a_A",
     "B": "b_1_B",
     "C": "a_C"
    }
   ],
   "implied": false,
   "mvd": 0,
   "rows": 2
  },
  "trivial": {
   "dist": 0,
   "fd_steps": 0,
   "final": [
    {
     "A": "a_A",
     "B": "a_B"
    }
   ],
   "implied": true,
   "mvd": 0,
   "rows": 1
  }
 },
 "confluence": [
  true,
  2,
  2,
  [
   [
    [
     0,
     "A"
    ]
   ],
   [
    [
     0,
     "B"
    ],
    [
     1,
     "B"
    ]
   ],
   [
    [
     0,
     "C"
    ],
    [
     1,
     "C"
    ]
   ],
   [
    [
     1,
     "A"
    ]
   ]
  ]
 ],
 "confluence_perm": [
  true,
  1
 ],
 "eval_jd": [
  [
   true,
   0,
   []
  ],
  [
   false,
   1,
   [
    [
     [
      "J",
      "j1"
     ],
     [
      "P",
      "p1"
     ],
     [
      "S",
      "s1"
     ]
    ]
   ]
  ],
  [
   true,
   0,
   []
  ],
  [
   true,
   0,
   []
  ]
 ],
 "examples": [
  [
   true,
   false
  ],
  true,
  true
 ],
 "fd_errors": {
  "A| , ": "Dependent of functional dependency cannot be empty",
  "|A": "Determinant of functional dependency cannot be empty"
 },
 "fd_repr": [
  "A,B -> C",
  true,
  false
 ],
 "gyo": {
  "cyc4": [
   false,
   [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ],
    [
     "C",
     "D"
    ],
    [
     "A",
     "D"
    ]
   ],
   []
  ],
  "path": [
   true,
   [],
   [
    "eliminate_ear ['A', 'B'] (shared ['B'])",
    "eliminate_ear ['B', 'C'] (shared ['C'])"
   ]
  ],
  "star": [
   true,
   [],
   [
    "eliminate_ear ['A', 'B', 'C'] (shared ['C'])",
    "eliminate_ear ['C', 'D'] (shared ['C'])",
    "eliminate_ear ['C', 'E'] (shared ['E'])"
   ]
  ],
  "sub": [
   true,
   [],
   [
    "eliminate_subset ['A'] <= ['A', 'B']"
   ]
  ],
  "tri": [
   false,
   [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ],
    [
     "A",
     "C"
    ]
   ],
   []
  ]
 },
 "interval": [
  {
   "k": 1,
   "t": 1,
   "x": "a",
   "y": "c"
  }
 ],
 "jd_errors": {
  "emptyh": "Join dependency heading cannot be empty",
  "one": "Join dependency must have at least two components",
  "union": "Union of components {'A', 'B'} does not equal declared heading {'A', 'B', 'C'}"
 },
 "jd_forms": {
  "5nf_abc": [
   true,
   null
  ],
  "5nf_mvd": [
   false,
   "5NF requires 4NF: 4NF MVD Violation: A ->> B is non-trivial but determinant is not a superkey"
  ],
  "5nf_spj": [
   false,
   "5NF Join Dependency Violation: JD ⋈([P,S], [J,P], [J,S]) is not logically implied by candidate keys [frozenset({'J', 'P', 'S'})]"
  ],
  "5nf_trivial": [
   true,
   null
  ],
  "6nf_spj": [
   false,
   "6NF Violation: non-trivial join dependency ⋈([P,S], [J,P], [J,S])"
  ],
  "6nf_triv": [
   true,
   null
  ],
  "dknf_sjt": [
   false,
   "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'T'} is not a candidate superkey"
  ],
  "etnf_abc": [
   true,
   null
  ],
  "etnf_sjt": [
   false,
   "ETNF requires BCNF: BCNF Violation: determinant {'T'} is not a candidate superkey"
  ],
  "etnf_spj": [
   false,
   "ETNF Violation: join dependency ⋈([P,S], [J,P], [J,S]) has no superkey component"
  ],
  "rfnf_abc": [
   true,
   null
  ],
  "rfnf_sjt": [
   false,
   "RFNF requires BCNF: BCNF Violation: determinant {'T'} is not a candidate superkey"
  ],
  "rfnf_spj": [
   false,
   "RFNF Join Dependency Violation: ⋈([P,S], [J,P], [J,S]) superkey components do not cover the heading"
  ],
  "sknf_abc": [
   true,
   null
  ],
  "sknf_spj": [
   false,
   "SKNF Violation: Component [P,S] does not contain any candidate key"
  ]
 },
 "jd_parse": {
  "(SP)": {
   "err": "ValueError",
   "msg": "Join dependency must have at least two components"
  },
  "*(SP, PJ, JS)": {
   "comps": [
    [
     "P",
     "S"
    ],
    [
     "J",
     "P"
    ],
    [
     "J",
     "S"
    ]
   ],
   "heading": [
    "J",
    "P",
    "S"
   ],
   "repr": "⋈([P,S], [J,P], [J,S])",
   "trivial": false
  },
  "*⋈(A,B;B,C)": {
   "comps": [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ]
   ],
   "heading": [
    "A",
    "B",
    "C"
   ],
   "repr": "⋈([A,B], [B,C])",
   "trivial": false
  },
  "AB, BC": {
   "comps": [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ]
   ],
   "heading": [
    "A",
    "B",
    "C"
   ],
   "repr": "⋈([A,B], [B,C])",
   "trivial": false
  },
  "SP": {
   "err": "ValueError",
   "msg": "Join dependency must have at least two components"
  },
  "[A B] [B C]": {
   "comps": [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ]
   ],
   "heading": [
    "A",
    "B",
    "C"
   ],
   "repr": "⋈([A,B], [B,C])",
   "trivial": false
  },
  "[a\nb] [c]": {
   "err": "ValueError",
   "msg": "Join dependency must have at least two components"
  },
  "x,y": {
   "comps": [
    [
     "x"
    ],
    [
     "y"
    ]
   ],
   "heading": [
    "x",
    "y"
   ],
   "repr": "⋈([x], [y])",
   "trivial": false
  },
  "⋈([S, P], [P, J], [J, S])": {
   "comps": [
    [
     "P",
     "S"
    ],
    [
     "J",
     "P"
    ],
    [
     "J",
     "S"
    ]
   ],
   "heading": [
    "J",
    "P",
    "S"
   ],
   "repr": "⋈([P,S], [J,P], [J,S])",
   "trivial": false
  }
 },
 "lossless": [
  [
   true,
   null
  ],
  [
   false,
   "Chase algorithm found no row with complete attribute recovery"
  ],
  [
   true,
   null
  ]
 ],
 "minimal_cover": [
  "A -> B",
  "B -> C"
 ],
 "minimal_cover2": [
  "A -> B",
  "B -> A",
  "B -> C"
 ],
 "mvd": [
  "A ->> B",
  true,
  false,
  true
 ],
 "override": [
  false,
  "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'set of int'"
 ],
 "partition": [
  [
   [
    0,
    "A"
   ],
   [
    1,
    "A"
   ]
  ],
  [
   [
    0,
    "B"
   ],
   [
    1,
    "B"
   ]
  ],
  [
   [
    0,
    "C"
   ]
  ],
  [
   [
    1,
    "C"
   ]
  ]
 ],
 "pnf": [
  [
   {
    "k": 1,
    "kids": [
     {
      "a": "x",
      "b": 2
     },
     {
      "a": "y",
      "b": 3
     }
    ]
   },
   {
    "k": 2,
    "kids": [
     {
      "a": "z",
      "b": 4
     }
    ]
   }
  ],
  [
   {
    "a": "x",
    "b": 2,
    "k": 1
   },
   {
    "a": "y",
    "b": 3,
    "k": 1
   },
   {
    "a": "z",
    "b": 4,
    "k": 2
   }
  ],
  []
 ],
 "preserve": [
  [
   false,
   "Dependency Preservation Violation: original dependency J,S -> T is not implied by projections"
  ],
  [
   true,
   null
  ]
 ],
 "project": [
  "A -> C",
  "C -> D"
 ],
 "scaling": {
  "1/3|1/2|5/7": [
   true,
   "SuboptimalPositiveGap",
   "SuboptimalPositiveGap",
   "5/21",
   "5/14"
  ],
  "1|1|2": [
   true,
   "CertifiedOptimalZeroGap",
   "CertifiedOptimalZeroGap",
   "2",
   "2"
  ],
  "2|1|3": [
   true,
   "InfeasibleDualViolationRefusal",
   "InfeasibleDualViolationRefusal",
   "6",
   "3"
  ],
  "zero": "Scaling factor must be strictly positive rational"
 },
 "schemas": {
  "all_key": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B",
      "C"
     ],
     []
    ]
   ],
   "bernstein": [
    [
     "A",
     "B",
     "C"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    true,
    null
   ],
   "dknf": [
    false,
    "DKNF_SCREEN_NOT_DECISION: absence of the five screened keywords and a BCNF pass are not a DKNF decision"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A",
     "B",
     "C"
    ]
   ],
   "primes": [
    "A",
    "B",
    "C"
   ],
   "rfnf_empty": [
    true,
    null
   ],
   "rfnf_none": [
    false,
    "RFNF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not an RFNF decision"
   ],
   "t6nf": [
    [
     "A",
     "B",
     "C"
    ]
   ]
  },
  "bad_attr": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B[]"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B[]"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B[]"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "check_2nf": [
    false,
    "1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "check_3nf": [
    false,
    "1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "check_bcnf": [
    false,
    "1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Attribute Violation: attribute 'B[]' declares nested/collection structure"
   ],
   "t6nf": [
    [
     "A",
     "B[]"
    ]
   ]
  },
  "blank": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      " ",
      "A"
     ],
     []
    ]
   ],
   "bernstein": [
    [
     " ",
     "A"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Violation: invalid or blank attribute name ' '"
   ],
   "check_2nf": [
    false,
    "1NF Violation: invalid or blank attribute name ' '"
   ],
   "check_3nf": [
    false,
    "1NF Violation: invalid or blank attribute name ' '"
   ],
   "check_bcnf": [
    false,
    "1NF Violation: invalid or blank attribute name ' '"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Violation: invalid or blank attribute name ' '"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     " ",
     "A"
    ]
   ],
   "primes": [
    " ",
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Violation: invalid or blank attribute name ' '"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Violation: invalid or blank attribute name ' '"
   ],
   "t6nf": [
    [
     " ",
     "A"
    ]
   ]
  },
  "chain": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "B",
      "C"
     ],
     [
      [
       [
        "B"
       ],
       [
        "C"
       ]
      ]
     ]
    ],
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ],
    [
     "B",
     "C"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    false,
    "3NF Transitive Dependency Violation: {'B'} -> C (not superkey and attribute not prime)"
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    false,
    "EKNF Violation: {'B'} -> C (determinant is not a superkey and attribute 'C' is not an elementary key attribute)"
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ],
    [
     "A",
     "C"
    ]
   ]
  },
  "dom_bad": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "check_2nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "check_3nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "check_bcnf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'json_array of text'"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_blank": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "check_2nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "check_3nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "check_bcnf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '  '"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_bracket": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "check_2nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "check_3nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "check_bcnf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain 'int[]'"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_extra": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "check_2nf": [
    false,
    "1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "check_3nf": [
    false,
    "1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "check_bcnf": [
    false,
    "1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Violation: domain declared for undeclared attribute(s) ['C']"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_missing": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "check_2nf": [
    false,
    "1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "check_3nf": [
    false,
    "1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "check_bcnf": [
    false,
    "1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Violation: missing domain declaration for attribute(s) ['B']"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_ok": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    true,
    null
   ],
   "dknf": [
    false,
    "DKNF_SCREEN_NOT_DECISION: absence of the five screened keywords and a BCNF pass are not a DKNF decision"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    true,
    null
   ],
   "rfnf_none": [
    false,
    "RFNF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not an RFNF decision"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "dom_punct": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "check_2nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "check_3nf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "check_bcnf": [
    false,
    "1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: 1NF Non-Atomic Domain Violation: attribute 'B' has non-atomic domain '---'"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "eknf_case": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "B",
      "C"
     ],
     [
      [
       [
        "C"
       ],
       [
        "B"
       ]
      ]
     ]
    ],
    [
     [
      "A",
      "C",
      "D"
     ],
     [
      [
       [
        "A",
        "C"
       ],
       [
        "D"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B",
     "C"
    ],
    [
     "A",
     "C",
     "D"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'C'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'C'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A",
     "B"
    ],
    [
     "A",
     "C"
    ]
   ],
   "primes": [
    "A",
    "B",
    "C"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'C'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'C'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "A",
     "B",
     "C",
     "D"
    ]
   ]
  },
  "eknf_fail": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "B",
      "C"
     ],
     [
      [
       [
        "B"
       ],
       [
        "C"
       ]
      ]
     ]
    ],
    [
     [
      "A",
      "B",
      "D"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ],
      [
       [
        "A"
       ],
       [
        "D"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "B",
     "C"
    ],
    [
     "A",
     "B",
     "D"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    false,
    "3NF Transitive Dependency Violation: {'B'} -> C (not superkey and attribute not prime)"
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    false,
    "EKNF Violation: {'B'} -> C (determinant is not a superkey and attribute 'C' is not an elementary key attribute)"
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ],
    [
     "A",
     "C"
    ],
    [
     "A",
     "D"
    ]
   ]
  },
  "empty": {
   "6nf_empty": [
    false,
    "No candidate keys found"
   ],
   "6nf_none": [
    false,
    "No candidate keys found"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [],
     []
    ]
   ],
   "bernstein": [],
   "check_1nf": [
    false,
    "Schema has no declared attributes"
   ],
   "check_2nf": [
    false,
    "Schema has no declared attributes"
   ],
   "check_3nf": [
    false,
    "Schema has no declared attributes"
   ],
   "check_bcnf": [
    false,
    "Schema has no declared attributes"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: Schema has no declared attributes"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    false,
    "No candidate keys found"
   ],
   "keys": [],
   "primes": [],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: Schema has no declared attributes"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: Schema has no declared attributes"
   ],
   "t6nf": [
    []
   ]
  },
  "key_only": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "A",
      "B"
     ],
     [
      [
       [
        "A"
       ],
       [
        "B"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "A",
     "B"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    true,
    null
   ],
   "dknf": [
    false,
    "DKNF_SCREEN_NOT_DECISION: absence of the five screened keywords and a BCNF pass are not a DKNF decision"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "A"
    ]
   ],
   "primes": [
    "A"
   ],
   "rfnf_empty": [
    true,
    null
   ],
   "rfnf_none": [
    false,
    "RFNF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not an RFNF decision"
   ],
   "t6nf": [
    [
     "A",
     "B"
    ]
   ]
  },
  "order_line": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "OrderDate",
      "OrderId"
     ],
     [
      [
       [
        "OrderId"
       ],
       [
        "OrderDate"
       ]
      ]
     ]
    ],
    [
     [
      "LineNo",
      "OrderId"
     ],
     []
    ]
   ],
   "bernstein": [
    [
     "LineNo",
     "OrderId"
    ],
    [
     "OrderDate",
     "OrderId"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    false,
    "2NF Partial Dependency Violation: {'OrderId'} -> {'OrderDate'}"
   ],
   "check_3nf": [
    false,
    "2NF Partial Dependency Violation: {'OrderId'} -> {'OrderDate'}"
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'OrderId'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'OrderId'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    false,
    "EKNF Violation: {'OrderId'} -> OrderDate (determinant is not a superkey and attribute 'OrderDate' is not an elementary key attribute)"
   ],
   "keys": [
    [
     "LineNo",
     "OrderId"
    ]
   ],
   "primes": [
    "LineNo",
    "OrderId"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'OrderId'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'OrderId'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "LineNo",
     "OrderDate",
     "OrderId"
    ]
   ]
  },
  "partial": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "B",
      "D"
     ],
     [
      [
       [
        "B"
       ],
       [
        "D"
       ]
      ]
     ]
    ],
    [
     [
      "A",
      "B",
      "C"
     ],
     [
      [
       [
        "A",
        "B"
       ],
       [
        "C"
       ]
      ]
     ]
    ]
   ],
   "bernstein": [
    [
     "B",
     "D"
    ],
    [
     "A",
     "B",
     "C"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    false,
    "2NF Partial Dependency Violation: {'B'} -> {'D'}"
   ],
   "check_3nf": [
    false,
    "2NF Partial Dependency Violation: {'B'} -> {'D'}"
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    false,
    "EKNF Violation: {'B'} -> D (determinant is not a superkey and attribute 'D' is not an elementary key attribute)"
   ],
   "keys": [
    [
     "A",
     "B"
    ]
   ],
   "primes": [
    "A",
    "B"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'B'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "A",
     "B",
     "C"
    ],
    [
     "A",
     "B",
     "D"
    ]
   ]
  },
  "sjt": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "J",
      "T"
     ],
     [
      [
       [
        "T"
       ],
       [
        "J"
       ]
      ]
     ]
    ],
    [
     [
      "S",
      "T"
     ],
     []
    ]
   ],
   "bernstein": [
    [
     "J",
     "S",
     "T"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    false,
    "BCNF Violation: determinant {'T'} is not a candidate superkey"
   ],
   "dknf": [
    false,
    "DKNF requires all functional dependencies to be key consequences: BCNF Violation: determinant {'T'} is not a candidate superkey"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "J",
     "S"
    ],
    [
     "S",
     "T"
    ]
   ],
   "primes": [
    "J",
    "S",
    "T"
   ],
   "rfnf_empty": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'T'} is not a candidate superkey"
   ],
   "rfnf_none": [
    false,
    "RFNF requires BCNF: BCNF Violation: determinant {'T'} is not a candidate superkey"
   ],
   "t6nf": [
    [
     "J",
     "S",
     "T"
    ]
   ]
  },
  "spj": {
   "6nf_empty": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "6nf_none": [
    false,
    "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision"
   ],
   "antichain": true,
   "bcnf_tree": [
    [
     [
      "J",
      "P",
      "S"
     ],
     []
    ]
   ],
   "bernstein": [
    [
     "J",
     "P",
     "S"
    ]
   ],
   "check_1nf": [
    true,
    null
   ],
   "check_2nf": [
    true,
    null
   ],
   "check_3nf": [
    true,
    null
   ],
   "check_bcnf": [
    true,
    null
   ],
   "dknf": [
    false,
    "DKNF_SCREEN_NOT_DECISION: absence of the five screened keywords and a BCNF pass are not a DKNF decision"
   ],
   "dknf_kw": [
    false,
    "DKNF Violation: General constraint 'Totals must AGGREGATE per day' exceeds domain and key boundaries"
   ],
   "eknf": [
    true,
    null
   ],
   "keys": [
    [
     "J",
     "P",
     "S"
    ]
   ],
   "primes": [
    "J",
    "P",
    "S"
   ],
   "rfnf_empty": [
    true,
    null
   ],
   "rfnf_none": [
    false,
    "RFNF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not an RFNF decision"
   ],
   "t6nf": [
    [
     "J",
     "P",
     "S"
    ]
   ]
  }
 },
 "simplicial": {
  "d0": [
   "3/2",
   "-11/2",
   "-4"
  ],
  "d1": [
   "5/2"
  ],
  "dhnf": [
   [
    true,
    "0",
    [
     "0"
    ]
   ],
   [
    false,
    "3",
    [
     "0"
    ]
   ]
  ],
  "ip": "29/2",
  "missing": "Face edge (1, 2) not declared in edges",
  "neg": [
   "8"
  ],
  "zip": "zip() argument 2 is longer than argument 1"
 },
 "synth5": {
  "cover_err": "Component union {'J', 'P', 'S'} does not match heading {'J', 'P', 'Q', 'S'}",
  "cyclic_keys": [
   [
    "A",
    "B"
   ],
   [
    "B",
    "C"
   ],
   [
    "C",
    "D"
   ]
  ],
  "four": [
   [
    "A",
    "B"
   ],
   [
    "A",
    "D"
   ],
   [
    "B",
    "C"
   ],
   [
    "C",
    "D"
   ]
  ],
  "implied": [
   [
    "A",
    "B",
    "C"
   ]
  ],
  "nojd": [
   [
    "J",
    "P",
    "S"
   ]
  ],
  "nokeys": [
   [
    "A",
    "B",
    "C"
   ]
  ],
  "small": [
   [
    "A",
    "B"
   ]
  ],
  "spj_jd": [
   [
    "J",
    "P"
   ],
   [
    "J",
    "S"
   ],
   [
    "P",
    "S"
   ]
  ],
  "spj_list": [
   [
    "J",
    "P"
   ],
   [
    "J",
    "S"
   ],
   [
    "P",
    "S"
   ]
  ]
 }
}

"##;
