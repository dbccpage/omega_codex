//! Reference replay for the tower forms, topology, fermion-sign and quantile
//! forms, reconciliation and ASRF.
//!
//! The expected JSON was produced by the Python source (`python3 -I`, commit
//! 17a9adf) on the same inputs. One Python value is hash-order dependent (the
//! account list in the reconciliation refusal reason); the pinned value is the
//! sorted order this port uses, which is one of the orders Python produces.

use std::collections::{BTreeMap, HashMap};

use normal_forms::domain::asrf::{verify_asrf, AsrfResult, CallGraph};
use normal_forms::domain::pyfmt::fraction_str;
use normal_forms::domain::quantum_forms::*;
use normal_forms::domain::reconciliation::*;
use normal_forms::domain::scalar::Scalar;
use normal_forms::domain::topology::*;
use normal_forms::domain::tower_forms::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Map, Value};

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}
fn si(n: i64) -> Scalar {
    Scalar::from(n)
}
fn sv(xs: &[i64]) -> Vec<Scalar> {
    xs.iter().map(|&x| si(x)).collect()
}
fn err_json(e: normal_forms::domain::DomainError) -> Value {
    json!({"err": e.class_name(), "msg": e.message})
}
fn zj(r: &ZfnfResult) -> Value {
    json!([r.terminal, fraction_str(&r.primal_obj), fraction_str(&r.dual_obj), fraction_str(&r.duality_gap), r.primal_feasible, r.dual_feasible])
}
fn zres(r: Result<ZfnfResult, normal_forms::domain::DomainError>) -> Value {
    match r {
        Ok(r) => json!({"ok": zj(&r)}),
        Err(e) => err_json(e),
    }
}

fn zfnf() -> Value {
    let o = ZfnfOptions::default;
    let lp = |p: i64, d: i64, sol: &[i64], dual: Vec<Scalar>, b: i64| {
        let opts = ZfnfOptions {
            primal_sol: Some(sv(sol)),
            dual_sol: Some(dual),
            matrix: Some(vec![sv(&[1, 1])]),
            bounds: Some(sv(&[b])),
            objective: Some(sv(&[1, 1])),
            ..o()
        };
        zres(verify_zfnf(&si(p), &si(d), &opts))
    };
    let mf = ZfnfOptions {
        primal_sol: Some(sv(&[1, 2])),
        dual_sol: Some(sv(&[1])),
        matrix: Some(vec![vec![Scalar::Float(1.0), si(1)]]),
        bounds: Some(sv(&[3])),
        objective: Some(sv(&[1, 1])),
        ..o()
    };
    json!({
        "eq": zres(verify_zfnf(&q(5, 2).into(), &q(5, 2).into(), &o())),
        "gap": zres(verify_zfnf(&si(1), &si(2), &o())),
        "neg": zres(verify_zfnf(&si(2), &si(1), &o())),
        "pf_false": zres(verify_zfnf(&si(1), &si(1), &ZfnfOptions { primal_feasible: Some(false), ..o() })),
        "df_false": zres(verify_zfnf(&si(1), &si(1), &ZfnfOptions { dual_feasible: Some(false), ..o() })),
        "float": zres(verify_zfnf(&Scalar::Float(1.0), &si(1), &o())),
        "float_sol": zres(verify_zfnf(&si(1), &si(1), &ZfnfOptions { primal_sol: Some(vec![Scalar::Float(0.5)]), ..o() })),
        "sol_neg": zres(verify_zfnf(&si(1), &si(1), &ZfnfOptions { primal_sol: Some(sv(&[-1, 2])), ..o() })),
        "sol_ok": lp(3, 3, &[1, 2], sv(&[1]), 3),
        "sol_bad_b": lp(3, 3, &[1, 2], sv(&[1]), 4),
        "dual_bad": lp(3, 3, &[1, 2], vec![q(1, 2).into()], 3),
        "matrix_float": zres(verify_zfnf(&si(3), &si(3), &mf)),
        "index": zres(verify_zfnf(&si(3), &si(3), &ZfnfOptions { primal_sol: Some(sv(&[1])), matrix: Some(vec![sv(&[1, 1])]), bounds: Some(sv(&[3])), ..o() })),
        "no_matrix": zres(verify_zfnf(&si(3), &si(3), &ZfnfOptions { primal_sol: Some(sv(&[1])), dual_sol: Some(sv(&[1])), ..o() })),
    })
}

fn dhnf() -> Value {
    let m = |pairs: &[((i64, i64), i64)]| -> ArrowCochain { pairs.iter().map(|(k, v)| (*k, q(*v, 1))).collect() };
    let dj = |r: DhnfResult| json!([r.terminal, r.exact_reconstructed, r.orthogonal, r.harmonic_zero]);
    let (e, e2) = ((0, 1), (1, 2));
    json!({
        "exact": dj(verify_dhnf(&m(&[(e, 3)]), &m(&[(e, 3)]), &m(&[(e, 0)]), &m(&[(e, 0)]), false)),
        "drift": dj(verify_dhnf(&m(&[(e, 3)]), &m(&[(e, 2)]), &m(&[(e, 0)]), &m(&[(e, 0)]), false)),
        "nonorth": dj(verify_dhnf(&m(&[(e, 2)]), &m(&[(e, 1)]), &m(&[(e, 1)]), &m(&[]), false)),
        "harm": dj(verify_dhnf(&m(&[(e, 1), (e2, 1)]), &m(&[(e, 1)]), &m(&[(e2, 1)]), &m(&[]), false)),
        "harm_ok": dj(verify_dhnf(&m(&[(e, 1), (e2, 1)]), &m(&[(e, 1)]), &m(&[(e2, 1)]), &m(&[]), true)),
        "coexact": dj(verify_dhnf(&m(&[(e, 1), (e2, 1)]), &m(&[(e, 1)]), &m(&[]), &m(&[(e2, 1)]), false)),
    })
}

fn snf() -> Value {
    let mats: Vec<(&str, Vec<Vec<i64>>)> = vec![
        ("[[2, 0], [0, 3]]", vec![vec![2, 0], vec![0, 3]]),
        ("[[2, 4, 4], [-6, 6, 12], [10, -4, -16]]", vec![vec![2, 4, 4], vec![-6, 6, 12], vec![10, -4, -16]]),
        ("[[0, 0], [0, 0]]", vec![vec![0, 0], vec![0, 0]]),
        ("[]", vec![]),
        ("[[]]", vec![vec![]]),
        ("[[6]]", vec![vec![6]]),
        ("[[-4, 6], [10, -15]]", vec![vec![-4, 6], vec![10, -15]]),
        ("[[1, 2, 3], [4, 5, 6], [7, 8, 9]]", vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 9]]),
        ("[[0, 2], [3, 0]]", vec![vec![0, 2], vec![3, 0]]),
        ("[[2, 3], [3, 5], [4, 7]]", vec![vec![2, 3], vec![3, 5], vec![4, 7]]),
    ];
    let mut out = Map::new();
    for (k, m) in mats {
        let d: Vec<String> = compute_smith_normal_form_i64(&m).unwrap().iter().map(|x| x.to_string()).collect();
        let d: Vec<i64> = d.iter().map(|s| s.parse().unwrap()).collect();
        out.insert(k.to_string(), json!(d));
    }
    Value::Object(out)
}

fn tsnf() -> Value {
    let ts = |r: TsnfResult| {
        let torsion: Vec<i64> = r.torsion_coefficients.iter().map(|t| t.to_string().parse().unwrap()).collect();
        json!({"is": r.is_tsnf, "status": r.status, "canon": r.canonical_vertex_order, "stokes": r.stokes_nilpotent,
               "div": r.smith_invariant_divisibility, "euler_ok": r.euler_poincare_consistent, "betti": r.betti_numbers,
               "torsion": torsion, "chi": r.euler_characteristic, "defects": r.defects})
    };
    let tri = [(0, 1), (0, 2), (1, 2)];
    let tet_f = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
    let tet_e = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    json!({
        "circle": ts(verify_tsnf(&[0, 1, 2], &tri, &[], &[])),
        "disk": ts(verify_tsnf(&[0, 1, 2], &tri, &[(0, 1, 2)], &[])),
        "sphere": ts(verify_tsnf(&[0, 1, 2, 3], &tet_e, &tet_f, &[])),
        "ball": ts(verify_tsnf(&[0, 1, 2, 3], &tet_e, &tet_f, &[(0, 1, 2, 3)])),
        "unsorted": ts(verify_tsnf(&[1, 0, 2], &tri, &[], &[])),
        "dup": ts(verify_tsnf(&[0, 1, 1], &[(0, 1), (0, 1), (1, 0)], &[(0, 1, 2), (0, 1, 2)], &[(0, 1, 2, 3), (0, 1, 2, 3)])),
        "missing_arrow": ts(verify_tsnf(&[0, 1, 2], &[(0, 1)], &[(0, 1, 2)], &[])),
        "missing_face": ts(verify_tsnf(&[0, 1, 2, 3], &tet_e, &[(0, 1, 2)], &[(0, 1, 2, 3)])),
        "reversed_edge": ts(verify_tsnf(&[0, 1, 2], &[(0, 1), (2, 0), (1, 2)], &[(0, 1, 2)], &[])),
        "badface": ts(verify_tsnf(&[0, 1, 2], &tri, &[(2, 1, 0)], &[])),
        "points": ts(verify_tsnf(&[0, 1], &[], &[], &[])),
        "empty": ts(verify_tsnf(&[], &[], &[], &[])),
        "foreign_vertex": ts(verify_tsnf(&[0, 1], &[(0, 5)], &[], &[])),
    })
}

fn bssnf() -> Value {
    let bs = |r: Result<BssnfResult, normal_forms::domain::DomainError>| match r {
        Ok(r) => {
            let m = r.transformed_matrix.map(|m| m.iter().map(|row| row.iter().map(fraction_str).collect::<Vec<_>>()).collect::<Vec<_>>());
            json!({"t": r.terminal, "g": r.gaugeable, "gauge": r.gauge, "cycle": r.odd_cycle, "m": m})
        }
        Err(e) => err_json(e),
    };
    let im = |rows: &[&[i64]]| -> Vec<Vec<Scalar>> { rows.iter().map(|r| sv(r)).collect() };
    let mut tri_ok = im(&[&[1, 1, -1], &[1, 2, -1], &[-1, -1, 0]]);
    tri_ok[2][2] = q(1, 2).into();
    json!({
        "stoq": bs(verify_bssnf(&im(&[&[0, -1], &[-1, 0]]))),
        "flip": bs(verify_bssnf(&im(&[&[0, 1], &[1, 0]]))),
        "tri_frust": bs(verify_bssnf(&im(&[&[0, 1, 1], &[1, 0, 1], &[1, 1, 0]]))),
        "tri_ok": bs(verify_bssnf(&tri_ok)),
        "square_frust": bs(verify_bssnf(&im(&[&[0, 1, 0, 1], &[1, 0, 1, 0], &[0, 1, 0, -1], &[1, 0, -1, 0]]))),
        "disconnected": bs(verify_bssnf(&im(&[&[0, 1, 0, 0], &[1, 0, 0, 0], &[0, 0, 0, 1], &[0, 0, 1, 0]]))),
        "path5": bs(verify_bssnf(&im(&[&[0, 1, 0, 0, 0], &[1, 0, -2, 0, 0], &[0, -2, 0, 3, 0], &[0, 0, 3, 0, 1], &[0, 0, 0, 1, 0]]))),
        "frust5": bs(verify_bssnf(&im(&[&[0, 1, 0, 0, 1], &[1, 0, 1, 0, 0], &[0, 1, 0, 1, 0], &[0, 0, 1, 0, 1], &[1, 0, 0, 1, 0]]))),
        "empty": bs(verify_bssnf(&[])),
        "ragged": bs(verify_bssnf(&[sv(&[1, 2]), sv(&[3])])),
        "float": bs(verify_bssnf(&[vec![si(1), Scalar::Float(0.5)], vec![Scalar::Float(0.5), si(1)]])),
        "asym": bs(verify_bssnf(&im(&[&[1, 2], &[3, 1]]))),
    })
}

fn micnf() -> Value {
    let sec = |name: &str, w: Scalar, s: i64| MicnfSector { path_id: name.to_string(), weight: w, sign: s };
    let sectors = vec![sec("a", q(1, 2).into(), 1), sec("b", q(1, 2).into(), -1), sec("c", si(3), 1), sec("d", si(2), 1), sec("e", si(2), -1)];
    let ids = |xs: &[&str]| -> Vec<String> { xs.iter().map(|s| s.to_string()).collect() };
    let inv = |xs: &[(&str, &str)]| -> HashMap<String, String> { xs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect() };
    let mc = |r: Result<MicnfResult, normal_forms::domain::DomainError>| match r {
        Ok(r) => {
            let pairs: Vec<[String; 2]> = r.pairs.iter().map(|(a, b)| [a.clone(), b.clone()]).collect();
            json!([r.terminal, pairs, r.survivors, fraction_str(&r.signed_sum), fraction_str(&r.survivor_sum)])
        }
        Err(e) => err_json(e),
    };
    json!({
        "ok": mc(verify_micnf(&sectors, &ids(&["a", "b", "d", "e"]), &inv(&[("a", "b"), ("b", "a"), ("d", "e"), ("e", "d")]))),
        "fixed": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[("a", "a")]))),
        "signpres": mc(verify_micnf(&sectors, &ids(&["a", "c"]), &inv(&[("a", "c"), ("c", "a")]))),
        "weight": mc(verify_micnf(&sectors, &ids(&["a", "e"]), &inv(&[("a", "e"), ("e", "a")]))),
        "negsurv": mc(verify_micnf(&sectors, &ids(&["a", "b"]), &inv(&[("a", "b"), ("b", "a")]))),
        "missing": mc(verify_micnf(&sectors, &ids(&["zz"]), &inv(&[]))),
        "notinto": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[("a", "b")]))),
        "nopartner": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[]))),
        "notinv": mc(verify_micnf(&sectors, &ids(&["a", "b", "d"]), &inv(&[("a", "b"), ("b", "d"), ("d", "a")]))),
        "float": mc(verify_micnf(&[sec("a", Scalar::Float(0.5), 1)], &[], &inv(&[]))),
        "sign": mc(verify_micnf(&[sec("a", si(1), 2)], &[], &inv(&[]))),
        "empty": mc(verify_micnf(&[], &[], &inv(&[]))),
        "dup": mc(verify_micnf(&[sec("a", si(1), 1), sec("b", si(2), 1), sec("a", si(5), 1)], &[], &inv(&[]))),
    })
}

fn quantile() -> Value {
    let qr = |r: Result<QuantileRepairResult, normal_forms::domain::DomainError>| match r {
        Ok(r) => json!([r.terminal, r.estimated_quantile, r.true_quantile, r.error_delta, r.tolerance, r.within_tolerance, r.reason]),
        Err(e) => err_json(e),
    };
    let mut sk = QuantileSketchCochain::new(10.0);
    for x in [1.0, 5.0, 12.0, 18.0, 25.0, 33.0, 47.0, 47.0, 49.0, 51.0] {
        sk.add(x).unwrap();
    }
    for x in [51.0, 999.0, 25.0] {
        sk.remove(x).unwrap();
    }
    let vals = [1.0, 5.0, 12.0, 18.0, 33.0, 47.0, 47.0, 49.0];
    let mut s2 = QuantileSketchCochain::new(0.5);
    for x in [-1.25, -0.2, 0.1, 0.7, 3.3] {
        s2.add(x).unwrap();
    }
    let est: Vec<Option<f64>> = [0.0, 0.25, 0.5, 0.9, 1.0].iter().map(|&p| sk.estimate_quantile(p)).collect();
    let buckets = |s: &QuantileSketchCochain| json!(s.buckets.iter().map(|(k, v)| [*k, *v]).collect::<Vec<_>>());
    json!({
        "buckets": buckets(&sk), "count": sk.total_count,
        "est": est,
        "repair": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.5, 15.0)),
        "tight": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.5, 0.001)),
        "q9": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.9, 2.5)),
        "none": qr(verify_quantile_sketch_repair(None, &vals, 0.5, 15.0)),
        "emptyvals": qr(verify_quantile_sketch_repair(Some(&sk), &[], 0.5, 15.0)),
        "emptysketch": qr(verify_quantile_sketch_repair(Some(&QuantileSketchCochain::default()), &vals, 0.5, 15.0)),
        "one": qr(verify_quantile_sketch_repair(Some(&sk), &[7.5], 0.3, 15.0)),
        "badq": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 1.5, 15.0)),
        "neg": [buckets(&s2), s2.estimate_quantile(0.5), s2.estimate_quantile(1.0), s2.estimate_quantile(0.0)],
        "empty_est": QuantileSketchCochain::default().estimate_quantile(0.5),
    })
}

fn observers() -> Vec<Value> {
    vec![
        json!({"observer_id": "strict", "max_lag_seconds": 1, "authorized_scopes": ["public"]}),
        json!({"observer_id": "relaxed", "max_lag_seconds": 5, "authorized_scopes": ["public"]}),
        json!({"observer_id": "noscope", "max_lag_seconds": 5}),
        json!({"observer_id": "badlag", "max_lag_seconds": -1, "authorized_scopes": ["public"]}),
        json!({"observer_id": "other", "max_lag_seconds": 5, "authorized_scopes": ["private"]}),
        json!({"max_lag_seconds": 3.0, "authorized_scopes": ["public"]}),
        json!({"observer_id": 7, "max_lag_seconds": "x", "authorized_scopes": ["public"]}),
        json!({"observer_id": "tuple", "max_lag_seconds": true, "authorized_scopes": ["public"]}),
    ]
}

fn freshness() -> Value {
    let obs = observers();
    let f = |packet: Value, o: Vec<Value>| json!(evaluate_freshness(&json!({"packet": packet, "observers": o})).unwrap());
    let mut two = obs[..2].to_vec();
    two.push(json!({}));
    json!({
        "main": f(json!({"value": 10, "replica_lag_seconds": 3, "packet_scope": "public"}), obs.clone()),
        "float_lag": f(json!({"replica_lag_seconds": 0.5, "packet_scope": "public"}), obs[..2].to_vec()),
        "noscope": f(json!({"replica_lag_seconds": 0, "packet_scope": "  "}), two),
        "nolag": f(json!({"packet_scope": "public"}), obs[..1].to_vec()),
        "neglag": f(json!({"replica_lag_seconds": -2, "packet_scope": "public"}), obs[..1].to_vec()),
        "strlag": f(json!({"replica_lag_seconds": "3", "packet_scope": "public"}), obs[..1].to_vec()),
        "empty": json!(evaluate_freshness(&json!({})).unwrap()),
    })
}

fn ledger_inputs() -> (Vec<(&'static str, Value)>, String) {
    let ents = json!([
        {"row": 1, "note": "caf\u{e9} \u{2603} \u{1F600}", "v": 1.5},
        {"row": 2, "z": null, "a": [true, false], "big": 1_000_000_000_000_000_000i64, "tiny": 1e-7, "huge": 1e16, "ctl": "\u{1}\u{7f}\t"}
    ]);
    let d1 = loss_ledger_digest(&ents, &json!(["email"]), &json!(2), &json!("trg1")).unwrap();
    let mut tamper_entries = vec![ents[0].clone()];
    tamper_entries.push(json!({"row": 3}));
    let seal = |e: Value, er: Value, rc: Value, t: Value| loss_ledger_digest(&e, &er, &rc, &t).unwrap();
    let cases = vec![
        ("ok", json!({"erased_attributes": ["email"], "entries": ents, "record_count": 2, "trigger_id": "trg1", "merkle_digest": d1, "sealed": true})),
        ("head", json!({"erased_attributes": ["email"], "entries": ents, "record_count": 2, "trigger_id": "trg1", "head_digest": d1})),
        ("tamper", json!({"erased_attributes": ["email"], "entries": tamper_entries, "record_count": 2, "trigger_id": "trg1", "merkle_digest": d1})),
        ("noerased", json!({"erased_attributes": [], "entries": ents})),
        ("sealed_noentries", json!({"erased_attributes": ["x"], "sealed": true})),
        ("is_sealed_noentries", json!({"erased_attributes": ["x"], "is_sealed": true})),
        ("no_entries", json!({"erased_attributes": ["x"]})),
        ("no_count", json!({"erased_attributes": ["x"], "entries": []})),
        ("count_mismatch", json!({"erased_attributes": ["x"], "entries": [1], "record_count": 2})),
        ("count_str", json!({"erased_attributes": ["x"], "entries": [1], "record_count": "1"})),
        ("count_float", json!({"erased_attributes": ["x"], "entries": [1], "record_count": 1.0,
                               "merkle_digest": seal(json!([1]), json!(["x"]), json!(1.0), json!(""))})),
        ("nodigest", json!({"erased_attributes": ["x"], "entries": [], "record_count": 0})),
        ("strerased", json!({"erased_attributes": "ab", "entries": [], "record_count": 0, "trigger_id": 5,
                             "merkle_digest": seal(json!([]), json!("ab"), json!(0), json!(5))})),
        ("dicterased", json!({"erased_attributes": {"k": 1}, "entries": [], "record_count": 0, "trigger_id": null,
                              "merkle_digest": seal(json!([]), json!({"k": 1}), json!(0), json!(null))})),
        ("notdict", json!([1, 2])),
    ];
    (cases, d1)
}

fn reconcile_cases(ledgers: &[(&str, Value)]) -> Vec<(&'static str, Value)> {
    let led = |k: &str| ledgers.iter().find(|(n, _)| *n == k).unwrap().1.clone();
    let ver = json!({"outcome": "verified"});
    let src = json!([{"account_id": "a", "amount_cents": 100}, {"account_id": "a", "amount_cents": 50}, {"account_id": "b", "currency": "EUR", "amount_cents": 7}]);
    let tgt_ok = json!([{"account_id": "a", "balance_cents": 150}, {"account_id": "b", "currency": "EUR", "balance_cents": 7}]);
    let tgt_off = json!([{"account_id": "a", "balance_cents": 160}, {"account_id": "b", "currency": "EUR", "balance_cents": 7}, {"account_id": "c", "balance_cents": -3}]);
    let comp = json!([{"account_id": "a", "amount_cents": 10}, {"account_id": "c", "amount_cents": -3}]);
    let comp1 = json!([comp[0]]);
    let comp3 = json!([comp[0], comp[1], {"account_id": "z", "amount_cents": 0}]);
    vec![
        ("str_verifier", json!({"case_id": "c1", "target_verifier": "trusted"})),
        ("pending", json!({"case_id": "c2", "target_verifier": {"outcome": "pending"}})),
        ("noverifier", json!({"case_id": "c3"})),
        ("emptyverifier", json!({"target_verifier": {}})),
        ("ledger_missing", json!({"case_id": "c4", "target_verifier": ver, "morphism": {"kind": "quotient_projection"}})),
        ("ledger_tampered", json!({"case_id": "c5", "target_verifier": ver, "morphism": {"kind": "quotient_projection"}, "loss_ledger": led("tamper")})),
        ("ledger_ok_exact", json!({"case_id": "c6", "target_verifier": ver, "morphism": {"kind": "quotient_projection", "source_records": src, "target_state": tgt_ok}, "loss_ledger": led("ok")})),
        ("exact", json!({"case_id": "c7", "target_verifier": ver, "morphism": {"source_records": src, "target_state": tgt_ok}})),
        ("repair", json!({"case_id": "c8", "target_verifier": ver, "morphism": {"source_records": src, "target_state": tgt_off, "pending_compensations": comp}})),
        ("refuse", json!({"case_id": "c9", "target_verifier": ver, "morphism": {"source_records": src, "target_state": tgt_off, "pending_compensations": comp1}})),
        ("refuse_extra", json!({"case_id": "c10", "target_verifier": ver, "morphism": {"source_records": src, "target_state": tgt_off, "pending_compensations": comp3}})),
        ("empty_morphism", json!({"case_id": "c11", "target_verifier": ver})),
    ]
}

fn asrf() -> Value {
    let ar = |r: AsrfResult| {
        json!([r.terminal, r.action, r.admitted, r.status, r.reason, r.cycle_detected, r.detected_cycle, r.caller_hash,
               r.target_hash, r.call_graph_nodes, r.call_graph_links])
    };
    let map = |xs: &[(&str, &[&str])]| CallGraph::Mapping(xs.iter().map(|(s, t)| (s.to_string(), t.iter().map(|x| x.to_string()).collect())).collect());
    let pairs = |xs: &[(&str, &str)]| CallGraph::Pairs(xs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect());
    json!({
        "accept": ar(verify_asrf("c", "t", &map(&[("c", &["t"]), ("t", &["x"])]))),
        "same": ar(verify_asrf(" h ", "h", &CallGraph::Absent)),
        "blank": ar(verify_asrf("  ", "t", &CallGraph::Absent)),
        "cycle": ar(verify_asrf("c", "t", &map(&[("c", &["t"]), ("t", &["m"]), ("m", &["c"])]))),
        "pairs_cycle": ar(verify_asrf("c", "t", &pairs(&[("t", "c")]))),
        "self": ar(verify_asrf("c", "t", &pairs(&[("c", "m"), ("m", "c")]))),
        "selfloop": ar(verify_asrf("c", "t", &pairs(&[("c", "c")]))),
        "none": ar(verify_asrf("c", "t", &CallGraph::default())),
        "strip": ar(verify_asrf("c", "t", &map(&[(" c ", &[" t "]), (" t", &["c "])]))),
        "bfs": ar(verify_asrf("c", "t", &map(&[("t", &["a", "b"]), ("a", &["d"]), ("b", &["c"]), ("d", &["c"])]))),
    })
}

fn build() -> Value {
    let (ledgers, digest) = ledger_inputs();
    let mut ledger_out = Map::new();
    for (k, v) in &ledgers {
        let (ok, msg) = verify_loss_ledger_integrity(v).unwrap();
        ledger_out.insert(k.to_string(), json!([ok, msg]));
    }
    let mut rec = Map::new();
    for (k, v) in reconcile_cases(&ledgers) {
        rec.insert(k.to_string(), evaluate_reconciliation(&v).unwrap());
    }
    let disc = |xs: &[(&str, i64)]| -> BTreeMap<String, i64> { xs.iter().map(|(k, v)| (k.to_string(), *v)).collect() };
    let cl = |d: BTreeMap<String, i64>, c: Value| {
        let (a, b) = classify_defect_cocycle(&d, c.as_array().unwrap()).unwrap();
        json!([a, b])
    };
    let obs = observers();
    let pk = json!({"replica_lag_seconds": 3, "packet_scope": "public"});
    let mono = |chain: Vec<Value>| {
        let (ok, v) = verify_observer_lattice_monotonicity(&chain, &pk).unwrap();
        json!([ok, v])
    };
    let o1 = ObserverSpec { observer_id: "a".into(), max_lag_seconds: 1, authorized_scopes: vec!["x".into()] };
    let o2 = ObserverSpec { observer_id: "b".into(), max_lag_seconds: 5, authorized_scopes: vec!["x".into(), "y".into()] };
    let ch: Vec<char> = "cab".chars().collect();
    json!({
        "zfnf": zfnf(),
        "dhnf": dhnf(),
        "dbcnf": [canonicalize_dbcnf(&[3, 1, 2, 1]), is_dbcnf(&[1, 2, 3]), is_dbcnf(&[2, 1]), canonicalize_dbcnf::<i32>(&[]),
                  canonicalize_dbcnf(&ch).iter().map(|c| c.to_string()).collect::<Vec<_>>()],
        "snf": snf(),
        "tsnf": tsnf(),
        "bssnf": bssnf(),
        "micnf": micnf(),
        "quantile": quantile(),
        "freshness": freshness(),
        "monotone": [mono(obs[..2].to_vec()), mono(vec![obs[1].clone(), obs[0].clone()]), mono(vec![])],
        "observer_spec": [o1.is_more_stringent_than(&o2), o2.is_more_stringent_than(&o1), o1.is_more_stringent_than(&o1)],
        "ledger": ledger_out,
        "ledger_digest": digest,
        "classify": [
            cl(disc(&[]), json!([])),
            cl(disc(&[("a:USD", 5)]), json!([{"account_id": "a", "amount_cents": 5}])),
            cl(disc(&[("a:USD", 5)]), json!([{"account_id": "a", "amount_cents": 4}])),
            cl(disc(&[("a:USD", 5)]), json!([{"account_id": "a", "amount_cents": 5}, {"account_id": "b", "currency": "EUR", "amount_cents": 1}])),
            cl(disc(&[("None:USD", 2)]), json!([{"amount_cents": 2}])),
        ],
        "reconcile": rec,
        "asrf": asrf(),
    })
}

#[test]
fn dhnf_reports_supplied_split_and_zero_harmonic() {
    let c: ArrowCochain = [((0, 1), q(1, 1))].into_iter().collect();
    let zero = ArrowCochain::new();
    let expected = DhnfResult {
        terminal: "SuppliedSplitConsistent".to_string(),
        exact_reconstructed: true,
        orthogonal: true,
        harmonic_zero: true,
    };

    let supplied_gradient = verify_dhnf(&c, &c, &zero, &zero, false);
    let supplied_coexact = verify_dhnf(&c, &zero, &zero, &c, false);
    assert_eq!(
        (supplied_gradient, supplied_coexact),
        (expected.clone(), expected),
        "W1: supplied vectors establish split consistency and both have zero harmonic part",
    );
}

#[test]
fn dhnf_harmonic_policy_preserves_split_evidence() {
    let gradient: ArrowCochain = [((0, 1), q(1, 2))].into_iter().collect();
    let h: ArrowCochain = [((1, 2), q(1, 3))].into_iter().collect();
    let c: ArrowCochain = [((0, 1), q(1, 2)), ((1, 2), q(1, 3))].into_iter().collect();
    let zero = ArrowCochain::new();

    let allowed = verify_dhnf(&c, &gradient, &h, &zero, true);
    assert_eq!(allowed, DhnfResult {
        terminal: "SuppliedSplitConsistent".to_string(),
        exact_reconstructed: true,
        orthogonal: true,
        harmonic_zero: false,
    });
    let refused = verify_dhnf(&c, &gradient, &h, &zero, false);
    assert_eq!(refused, DhnfResult {
        terminal: "HarmonicPolicyRefusal".to_string(),
        ..allowed
    });
}

#[test]
fn dhnf_reports_harmonic_zero_when_split_checks_fail() {
    let vector = |value| -> ArrowCochain { [((0, 1), q(value, 1))].into_iter().collect() };
    let zero = ArrowCochain::new();
    let c = vector(2);
    for (gradient, h, coexact, terminal, reconstructed, harmonic_zero) in [
        (vector(1), vector(0), zero.clone(), "SplitReconstructionRefusal", false, true),
        (zero.clone(), vector(1), zero.clone(), "SplitReconstructionRefusal", false, false),
        (vector(1), zero.clone(), vector(1), "SplitOrthogonalityRefusal", true, true),
        (vector(1), vector(1), zero, "SplitOrthogonalityRefusal", true, false),
    ] {
        assert_eq!(verify_dhnf(&c, &gradient, &h, &coexact, true), DhnfResult {
            terminal: terminal.to_string(),
            exact_reconstructed: reconstructed,
            orthogonal: false,
            harmonic_zero,
        });
    }
}

#[test]
fn dhnf_checks_exact_coordinate_dot_products() {
    let gradient: ArrowCochain = [((0, 1), q(1, 2)), ((1, 2), q(1, 2))].into_iter().collect();
    let coexact: ArrowCochain = [((0, 1), q(1, 3)), ((1, 2), q(-1, 3))].into_iter().collect();
    let h: ArrowCochain = [((2, 3), q(0, 1))].into_iter().collect();
    let c: ArrowCochain = [((0, 1), q(5, 6)), ((1, 2), q(1, 6))].into_iter().collect();
    assert_eq!(verify_dhnf(&c, &gradient, &h, &coexact, false), DhnfResult {
        terminal: "SuppliedSplitConsistent".to_string(),
        exact_reconstructed: true,
        orthogonal: true,
        harmonic_zero: true,
    });
}


#[test]
fn asrf_only_reports_cycles_with_declared_edges() {
    let one_way = CallGraph::Pairs(vec![("target".to_string(), "caller".to_string())]);
    let acyclic = verify_asrf("caller", "target", &one_way);
    assert!(acyclic.admitted, "W2: the single target -> caller edge does not close a cycle");
    assert!(!acyclic.cycle_detected);
    assert!(acyclic.detected_cycle.is_none());

    for edges in [
        vec![("caller", "middle"), ("middle", "target"), ("target", "caller")],
        vec![("caller", "caller")],
    ] {
        let graph = CallGraph::Pairs(
            edges.iter().map(|(source, target)| (source.to_string(), target.to_string())).collect(),
        );
        let refused = verify_asrf("caller", "target", &graph);
        assert!(!refused.admitted);
        assert!(refused.cycle_detected);
        let cycle = refused.detected_cycle.unwrap();
        assert!(cycle.len() >= 2);
        assert_eq!(cycle.first(), cycle.last());
        for edge in cycle.windows(2) {
            assert!(edges.contains(&(edge[0].as_str(), edge[1].as_str())), "invented edge {edge:?}");
        }
    }
}

#[test]
fn asrf_matches_reachability_on_all_three_vertex_graphs() {
    let vertices = ["c", "t", "x"];
    for mask in 0..1u32 << 9 {
        let mut reachable = [[false; 3]; 3];
        let mut edges = Vec::new();
        for source in 0..3 {
            for target in 0..3 {
                if mask & (1 << (source * 3 + target)) != 0 {
                    reachable[source][target] = true;
                    edges.push((vertices[source].to_string(), vertices[target].to_string()));
                }
            }
        }
        for middle in 0..3 {
            for source in 0..3 {
                for target in 0..3 {
                    reachable[source][target] |= reachable[source][middle] && reachable[middle][target];
                }
            }
        }
        let cyclic = (0..3).any(|vertex| reachable[vertex][vertex]);
        let result = verify_asrf("c", "t", &CallGraph::Pairs(edges.clone()));
        assert_eq!(result.admitted, !cyclic, "graph mask {mask}");
        assert_eq!(result.cycle_detected, cyclic, "graph mask {mask}");
        if let Some(cycle) = result.detected_cycle {
            assert!(cycle.len() >= 2);
            assert_eq!(cycle.first(), cycle.last(), "graph mask {mask}");
            for edge in cycle.windows(2) {
                assert!(edges.contains(&(edge[0].clone(), edge[1].clone())), "graph mask {mask}: {edge:?}");
            }
            assert_eq!(result.status, "SelfReferenceRefusal_CallGraphCycle");
        } else {
            assert!(!cyclic, "graph mask {mask}");
            assert_eq!(result.status, "Accept");
        }
    }
}

#[test]
fn asrf_distinguishes_hash_refusal_and_normalized_graph_cycles() {
    let same = verify_asrf(" h ", "h", &CallGraph::Absent);
    assert!(!same.admitted);
    assert_eq!(same.status, "SelfReferenceRefusal_IdenticalHashes");
    assert!(!same.cycle_detected);
    assert!(same.detected_cycle.is_none());

    let mapping = CallGraph::Mapping(vec![
        (" c ".to_string(), vec![" t".to_string()]),
        ("t ".to_string(), vec![" c ".to_string()]),
    ]);
    let pairs = CallGraph::Pairs(vec![
        ("c".to_string(), "t".to_string()),
        ("t".to_string(), "c".to_string()),
    ]);
    assert_eq!(verify_asrf(" c ", " t ", &mapping), verify_asrf("c", "t", &pairs));
}


#[test]
fn zfnf_requires_witnesses_and_accepts_feasible_slack() {
    assert!(
        verify_zfnf(&si(1), &si(1), &ZfnfOptions::default()).is_err(),
        "W3: equal objective declarations without LP witnesses cannot certify optimality",
    );

    let options = ZfnfOptions {
        matrix: Some(vec![sv(&[1]), sv(&[1])]),
        bounds: Some(sv(&[1, 0])),
        objective: Some(sv(&[1])),
        primal_sol: Some(sv(&[1])),
        dual_sol: Some(sv(&[1, 0])),
        ..ZfnfOptions::default()
    };
    let result = verify_zfnf(&si(1), &si(1), &options).unwrap();
    assert_eq!(result.terminal, "CertifiedOptimalZeroGap");
    assert_eq!(result.primal_obj, q(1, 1));
    assert_eq!(result.dual_obj, q(1, 1));
    assert_eq!(result.duality_gap, q(0, 1));
    assert!(result.primal_feasible && result.dual_feasible);
}

#[test]
fn zfnf_refuses_incomplete_and_contradictory_evidence() {
    let base = ZfnfOptions {
        matrix: Some(vec![sv(&[1]), sv(&[1])]),
        bounds: Some(sv(&[1, 0])),
        objective: Some(sv(&[1])),
        primal_sol: Some(sv(&[1])),
        dual_sol: Some(sv(&[1, 0])),
        ..ZfnfOptions::default()
    };
    for missing in [
        ZfnfOptions { matrix: None, ..base.clone() },
        ZfnfOptions { bounds: None, ..base.clone() },
        ZfnfOptions { objective: None, ..base.clone() },
        ZfnfOptions { primal_sol: None, ..base.clone() },
        ZfnfOptions { dual_sol: None, ..base.clone() },
    ] {
        assert!(verify_zfnf(&si(1), &si(1), &missing).unwrap_err().message.contains("MissingFeasibilityWitnessRefusal"));
    }
    for (p, d) in [(2, 1), (1, 2), (7, 7)] {
        assert!(verify_zfnf(&si(p), &si(d), &base).unwrap_err().message.contains("ObjectiveMismatchRefusal"));
    }
    for declarations in [
        ZfnfOptions { primal_feasible: Some(false), ..base.clone() },
        ZfnfOptions { dual_feasible: Some(false), ..base.clone() },
        ZfnfOptions { primal_sol: Some(sv(&[0])), primal_feasible: Some(true), ..base.clone() },
        ZfnfOptions { dual_sol: Some(sv(&[-1, 0])), dual_feasible: Some(true), ..base.clone() },
    ] {
        assert!(verify_zfnf(&si(1), &si(1), &declarations).unwrap_err().message.contains("FeasibilityDeclarationMismatchRefusal"));
    }
    let declared = ZfnfOptions { primal_feasible: Some(true), dual_feasible: Some(true), ..base };
    assert_eq!(verify_zfnf(&si(1), &si(1), &declared).unwrap().terminal, "CertifiedOptimalZeroGap");
}

#[test]
fn zfnf_checks_dimensions_and_exact_scalar_inputs() {
    let base = ZfnfOptions {
        matrix: Some(vec![sv(&[1]), sv(&[1])]),
        bounds: Some(sv(&[1, 0])),
        objective: Some(sv(&[1])),
        primal_sol: Some(sv(&[1])),
        dual_sol: Some(sv(&[1, 0])),
        ..ZfnfOptions::default()
    };
    for malformed in [
        ZfnfOptions { matrix: Some(vec![sv(&[1])]), ..base.clone() },
        ZfnfOptions { matrix: Some(vec![sv(&[1, 2]), sv(&[1])]), ..base.clone() },
        ZfnfOptions { bounds: Some(sv(&[1])), ..base.clone() },
        ZfnfOptions { objective: Some(sv(&[1, 2])), ..base.clone() },
        ZfnfOptions { primal_sol: Some(sv(&[1, 2])), ..base.clone() },
        ZfnfOptions { dual_sol: Some(sv(&[1])), ..base.clone() },
    ] {
        assert!(verify_zfnf(&si(1), &si(1), &malformed).unwrap_err().message.contains("DimensionMismatchRefusal"));
    }
    for number in [1.0, f64::NAN, f64::INFINITY] {
        let matrix_float = ZfnfOptions {
            matrix: Some(vec![vec![Scalar::Float(number)], sv(&[1])]),
            ..base.clone()
        };
        assert!(verify_zfnf(&si(1), &si(1), &matrix_float).unwrap_err().message.contains("FloatContaminationRefusal"));
    }
    for float_input in [
        ZfnfOptions { bounds: Some(vec![Scalar::Float(1.0), si(0)]), ..base.clone() },
        ZfnfOptions { objective: Some(vec![Scalar::Float(1.0)]), ..base.clone() },
        ZfnfOptions { primal_sol: Some(vec![Scalar::Float(1.0)]), ..base.clone() },
        ZfnfOptions { dual_sol: Some(vec![Scalar::Float(1.0), si(0)]), ..base.clone() },
    ] {
        assert!(verify_zfnf(&si(1), &si(1), &float_input).unwrap_err().message.contains("FloatContaminationRefusal"));
    }
    assert!(verify_zfnf(&Scalar::Float(1.0), &si(1), &base).is_err());
    assert!(verify_zfnf(&si(1), &Scalar::Float(1.0), &base).is_err());
    for (numerator, denominator) in [(2, 2), (1, -1), (1, 0)] {
        let raw = Scalar::Rational(BigRational::new_raw(BigInt::from(numerator), BigInt::from(denominator)));
        assert!(verify_zfnf(&raw, &si(1), &base).unwrap_err().message.contains("InvalidRationalRefusal"));
        let raw_matrix = ZfnfOptions { matrix: Some(vec![vec![raw], sv(&[1])]), ..base.clone() };
        assert!(verify_zfnf(&si(1), &si(1), &raw_matrix).unwrap_err().message.contains("InvalidRationalRefusal"));
    }
}

#[test]
fn zfnf_matches_integer_feasibility_on_small_lps() {
    for a in -2..=2 {
        for b in -2..=2 {
            for cost in -2..=2 {
                for x in -1..=2 {
                    for y in -1..=2 {
                        let options = ZfnfOptions {
                            matrix: Some(vec![sv(&[a])]),
                            bounds: Some(sv(&[b])),
                            objective: Some(sv(&[cost])),
                            primal_sol: Some(sv(&[x])),
                            dual_sol: Some(sv(&[y])),
                            ..ZfnfOptions::default()
                        };
                        let p = cost * x;
                        let d = b * y;
                        let primal_ok = x >= 0 && a * x >= b;
                        let dual_ok = y >= 0 && a * y <= cost;
                        let result = verify_zfnf(&si(p), &si(d), &options).unwrap();
                        assert_eq!(result.primal_feasible, primal_ok);
                        assert_eq!(result.dual_feasible, dual_ok);
                        assert_eq!(result.primal_obj, q(p, 1));
                        assert_eq!(result.dual_obj, q(d, 1));
                        assert_eq!(result.duality_gap, q(p - d, 1));
                        let terminal = if !primal_ok {
                            "InfeasiblePrimalViolationRefusal"
                        } else if !dual_ok {
                            "InfeasibleDualViolationRefusal"
                        } else if p == d {
                            "CertifiedOptimalZeroGap"
                        } else {
                            assert!(p > d);
                            "SuboptimalPositiveGap"
                        };
                        assert_eq!(result.terminal, terminal, "A={a}, b={b}, c={cost}, x={x}, y={y}");
                    }
                }
            }
        }
    }
}

#[test]
fn zfnf_accepts_explicit_zero_dimensions() {
    for (matrix, bounds, objective, primal, dual, p, d) in [
        (vec![], vec![], vec![], vec![], vec![], 0, 0),
        (vec![], vec![], sv(&[1]), sv(&[2]), vec![], 2, 0),
        (vec![vec![]], sv(&[-1]), vec![], vec![], sv(&[1]), 0, -1),
    ] {
        let options = ZfnfOptions {
            matrix: Some(matrix),
            bounds: Some(bounds),
            objective: Some(objective),
            primal_sol: Some(primal),
            dual_sol: Some(dual),
            ..ZfnfOptions::default()
        };
        let result = verify_zfnf(&si(p), &si(d), &options).unwrap();
        assert!(result.primal_feasible && result.dual_feasible);
        assert_eq!(result.duality_gap, q(p - d, 1));
        assert_eq!(result.terminal, if p == d { "CertifiedOptimalZeroGap" } else { "SuboptimalPositiveGap" });
    }
}


#[test]
fn forms_outputs_match_python() {
    let want: Value = serde_json::from_str(PINNED).unwrap();
    let got = build();
    let (w, g) = (want.as_object().unwrap(), got.as_object().unwrap());
    assert_eq!(w.keys().collect::<Vec<_>>(), g.keys().collect::<Vec<_>>());
    for (k, wv) in w {
        match (wv.as_object(), g[k].as_object()) {
            (Some(wm), Some(gm)) => {
                assert_eq!(wm.keys().collect::<Vec<_>>(), gm.keys().collect::<Vec<_>>(), "{k}");
                for (k2, wv2) in wm {
                    if k == "dhnf" {
                        // Keep the Python receipt and check the revised supplied-split results.
                        let (historical, current) = match k2.as_str() {
                            "exact" => (
                                json!(["HodgeDecomposedExact", true, true, true]),
                                json!(["SuppliedSplitConsistent", true, true, true]),
                            ),
                            "coexact" => (
                                json!(["HodgeDecomposedExact", true, true, false]),
                                json!(["SuppliedSplitConsistent", true, true, true]),
                            ),
                            "drift" => (
                                json!(["RoundingDriftRefusal", false, false, false]),
                                json!(["SplitReconstructionRefusal", false, false, true]),
                            ),
                            "nonorth" => (
                                json!(["RoundingDriftRefusal", true, false, false]),
                                json!(["SplitOrthogonalityRefusal", true, false, false]),
                            ),
                            "harm" => (
                                json!(["HarmonicObstructionDetected", true, true, false]),
                                json!(["HarmonicPolicyRefusal", true, true, false]),
                            ),
                            "harm_ok" => (
                                json!(["HodgeDecomposedWithHarmonic", true, true, false]),
                                json!(["SuppliedSplitConsistent", true, true, false]),
                            ),
                            other => panic!("unrecognized DHNF reference case: {other}"),
                        };
                        assert_eq!(wv2, &historical, "{k}.{k2} historical receipt");
                        assert_eq!(&gm[k2], &current, "{k}.{k2} current supplied split");
                    } else if k == "zfnf" {
                        let current = match k2.as_str() {
                            "eq" | "gap" | "neg" | "pf_false" | "df_false" | "sol_neg" | "index" | "no_matrix" => {
                                json!({"err": "ValueError", "msg": "MissingFeasibilityWitnessRefusal: A, b, c, x and y must all be supplied"})
                            }
                            "float" | "float_sol" | "matrix_float" => {
                                json!({"err": "ValueError", "msg": "FloatContaminationRefusal: floating-point type in Zero-Float pipeline"})
                            }
                            "sol_ok" => json!({"ok": ["CertifiedOptimalZeroGap", "3", "3", "0", true, true]}),
                            "sol_bad_b" => {
                                json!({"err": "ValueError", "msg": "ObjectiveMismatchRefusal: declared (3, 3), recomputed (3, 4)"})
                            }
                            "dual_bad" => {
                                json!({"err": "ValueError", "msg": "ObjectiveMismatchRefusal: declared (3, 3), recomputed (3, 3/2)"})
                            }
                            other => panic!("unrecognized ZFNF reference case: {other}"),
                        };
                        assert_eq!(&gm[k2], &current, "{k}.{k2} current LP certificate");
                    } else if k == "asrf" {
                        let mut current = wv2.clone();
                        let fields = current.as_array_mut().unwrap();
                        match k2.as_str() {
                            "accept" | "none" | "pairs_cycle" | "bfs" => {
                                let historical_cycle = match k2.as_str() {
                                    "pairs_cycle" => json!(["c", "t", "c"]),
                                    "bfs" => json!(["c", "t", "b", "c"]),
                                    _ => Value::Null,
                                };
                                assert_eq!(wv2[6], historical_cycle);
                                fields[0] = json!("Accept");
                                fields[1] = json!("Preserve");
                                fields[2] = json!(true);
                                fields[3] = json!("Accept");
                                fields[4] = json!("Caller hash differs from target hash and the declared call graph is acyclic.");
                                fields[5] = json!(false);
                                fields[6] = Value::Null;
                            }
                            "same" => {
                                assert_eq!(wv2[5], json!(true));
                                assert_eq!(wv2[6], json!(["h", "h"]));
                                fields[4] = json!("Caller hash equals target hash: identical declarations refused.");
                                fields[5] = json!(false);
                                fields[6] = Value::Null;
                            }
                            "cycle" | "self" | "selfloop" | "strip" => {
                                let cycle = fields[6].as_array().unwrap();
                                let path: Vec<&str> = cycle.iter().map(|node| node.as_str().unwrap()).collect();
                                fields[4] = json!(format!("Directed cycle detected in declared call graph: {}", path.join(" -> ")));
                            }
                            "blank" => {}
                            other => panic!("unrecognized ASRF reference case: {other}"),
                        }
                        assert_eq!(&gm[k2], &current, "{k}.{k2} current graph screen");
                    } else {
                        assert_eq!(&gm[k2], wv2, "{k}.{k2}");
                    }
                }
            }
            _ => assert_eq!(&g[k], wv, "{k}"),
        }
    }
}

#[test]
fn tbnf_and_dbcnf_properties_over_small_boxes() {
    // DBCNF: the canonical form is a rotation, is itself canonical, and is shared by every rotation.
    for n in 0..6usize {
        for code in 0..3usize.pow(n as u32) {
            let seq: Vec<usize> = (0..n).map(|i| code / 3usize.pow(i as u32) % 3).collect();
            let c = canonicalize_dbcnf(&seq);
            assert!(is_dbcnf(&c));
            for k in 0..n {
                let rot: Vec<usize> = seq[k..].iter().chain(&seq[..k]).copied().collect();
                assert_eq!(canonicalize_dbcnf(&rot), c);
                assert!(c <= rot);
            }
        }
    }
    // TBNF agrees with the parser over every string of length <= 4 on a small alphabet.
    let alphabet = ['<', '>', '0', 'o', 'p', ','];
    let mut count = 0;
    for n in 0..=4u32 {
        for code in 0..6usize.pow(n) {
            let s: String = (0..n).map(|i| alphabet[code / 6usize.pow(i) % 6]).collect();
            let (ok, msg) = check_tbnf(&s);
            assert_eq!(ok, normal_forms::domain::tower::parse_packet(&s).is_ok(), "{s:?}");
            assert_eq!(ok, msg.is_none());
            count += 1;
        }
    }
    assert_eq!(count, 1 + 6 + 36 + 216 + 1296);
}

#[test]
fn homology_properties_over_small_complexes() {
    // Every simple graph on 4 vertices: b0 = components, b1 = cycle rank, chi = V - E, always TSNF.
    let all = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    for mask in 0..64u32 {
        let arrows: Vec<(i64, i64)> = all.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, e)| *e).collect();
        let mut parent: Vec<usize> = (0..4).collect();
        fn find(p: &mut Vec<usize>, x: usize) -> usize {
            if p[x] != x {
                let r = find(p, p[x]);
                p[x] = r;
            }
            p[x]
        }
        for &(u, v) in &arrows {
            let (a, b) = (find(&mut parent, u as usize), find(&mut parent, v as usize));
            parent[a] = b;
        }
        let comps = (0..4).filter(|&x| find(&mut parent, x) == x).count() as i64;
        let r = verify_tsnf(&[0, 1, 2, 3], &arrows, &[], &[]);
        assert!(r.is_tsnf, "{arrows:?}: {:?}", r.defects);
        assert_eq!(r.betti_numbers["b0"], comps);
        assert_eq!(r.betti_numbers["b1"], arrows.len() as i64 - 4 + comps);
        assert_eq!(r.euler_characteristic, 4 - arrows.len() as i64);
        assert!(r.torsion_coefficients.is_empty());
    }
    // Smith normal form of diagonal matrices: invariant factors divide each other and preserve |det|.
    for a in 1..7i64 {
        for b in 1..7i64 {
            let d = compute_smith_normal_form_i64(&[vec![a, 0], vec![0, b]]).unwrap();
            assert_eq!(d.len(), 2);
            assert!((&d[1] % &d[0]) == BigInt::from(0));
            assert_eq!(&d[0] * &d[1], BigInt::from(a * b));
        }
    }
    assert!(compute_smith_normal_form_i64(&[vec![1, 2], vec![3]]).is_err());
}

#[test]
fn bssnf_property_over_sign_patterns() {
    // Triangle sign patterns: frustrated iff an odd number of positive off-diagonal entries.
    for signs in 0..8u32 {
        let s = |bit: u32| if signs >> bit & 1 == 1 { 1 } else { -1 };
        let m = [[0, s(0), s(1)], [s(0), 0, s(2)], [s(1), s(2), 0]];
        let rows: Vec<Vec<Scalar>> = m.iter().map(|r| sv(r)).collect();
        let r = verify_bssnf(&rows).unwrap();
        assert_eq!(r.gaugeable, signs.count_ones() % 2 == 0, "{m:?}");
        if let Some(t) = r.transformed_matrix {
            for i in 0..3 {
                for j in 0..3 {
                    if i != j {
                        assert!(t[i][j] <= q(0, 1));
                    }
                }
            }
        } else {
            let c = r.odd_cycle.unwrap();
            assert_eq!(c.first(), c.last());
        }
    }
}

#[test]
fn reconciliation_shape_errors() {
    assert_eq!(evaluate_freshness(&json!([])).unwrap_err().class_name(), "TypeError");
    assert_eq!(evaluate_reconciliation(&json!({"target_verifier": [1]})).unwrap_err().class_name(), "TypeError");
    let bad = json!({"target_verifier": {"outcome": "verified"}, "morphism": {"source_records": [{"account_id": "a", "amount_cents": 1.5}]}});
    assert_eq!(evaluate_reconciliation(&bad).unwrap_err().class_name(), "TypeError");
    assert_eq!(verify_loss_ledger_integrity(&json!({"erased_attributes": ["x"], "entries": 3, "record_count": 1})).unwrap_err().class_name(), "TypeError");
    let mut s = QuantileSketchCochain::new(1.0);
    assert!(s.add(f64::NAN).is_err());
    assert!(s.add(f64::INFINITY).is_err());
    assert!(s.remove(f64::NAN).is_err());
}

const PINNED: &str = r##"
{
 "asrf": {
  "accept": [
   "Accept",
   "Preserve",
   true,
   "Accept",
   "Caller hash differs from target hash and call graph contains no cycle through caller and target.",
   false,
   null,
   "c",
   "t",
   3,
   2
  ],
  "bfs": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed cycle detected through caller and target: c -> t -> b -> c",
   true,
   [
    "c",
    "t",
    "b",
    "c"
   ],
   "c",
   "t",
   5,
   5
  ],
  "blank": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_MalformedDeclaration",
   "Caller and target hashes must be nonempty strings.",
   false,
   null,
   "  ",
   "t",
   0,
   0
  ],
  "cycle": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed cycle detected through caller and target: c -> t -> m -> c",
   true,
   [
    "c",
    "t",
    "m",
    "c"
   ],
   "c",
   "t",
   3,
   3
  ],
  "none": [
   "Accept",
   "Preserve",
   true,
   "Accept",
   "Caller hash differs from target hash and call graph contains no cycle through caller and target.",
   false,
   null,
   "c",
   "t",
   0,
   0
  ],
  "pairs_cycle": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed cycle detected through caller and target: c -> t -> c",
   true,
   [
    "c",
    "t",
    "c"
   ],
   "c",
   "t",
   2,
   1
  ],
  "same": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_IdenticalHashes",
   "Caller hash equals target hash: direct self-certification cycle refused.",
   true,
   [
    "h",
    "h"
   ],
   "h",
   "h",
   0,
   0
  ],
  "self": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed self-loop on caller detected: c -> m -> c",
   true,
   [
    "c",
    "m",
    "c"
   ],
   "c",
   "t",
   2,
   2
  ],
  "selfloop": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed self-loop on caller detected: c -> c",
   true,
   [
    "c",
    "c"
   ],
   "c",
   "t",
   1,
   1
  ],
  "strip": [
   "SelfReferenceRefusal",
   "Refuse",
   false,
   "SelfReferenceRefusal_CallGraphCycle",
   "Directed cycle detected through caller and target: c -> t -> c",
   true,
   [
    "c",
    "t",
    "c"
   ],
   "c",
   "t",
   2,
   2
  ]
 },
 "bssnf": {
  "asym": {
   "err": "ValueError",
   "msg": "NonSymmetricRefusal: H[0][1] != H[1][0]"
  },
  "disconnected": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1,
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1",
     "0",
     "0"
    ],
    [
     "-1",
     "0",
     "0",
     "0"
    ],
    [
     "0",
     "0",
     "0",
     "-1"
    ],
    [
     "0",
     "0",
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "empty": {
   "err": "ValueError",
   "msg": "Matrix cannot be empty"
  },
  "flip": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1"
    ],
    [
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "float": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal at H[0][1]: floats forbidden"
  },
  "frust5": {
   "cycle": [
    2,
    1,
    0,
    4,
    3,
    2
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "path5": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1,
    1,
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1",
     "0",
     "0",
     "0"
    ],
    [
     "-1",
     "0",
     "-2",
     "0",
     "0"
    ],
    [
     "0",
     "-2",
     "0",
     "-3",
     "0"
    ],
    [
     "0",
     "0",
     "-3",
     "0",
     "-1"
    ],
    [
     "0",
     "0",
     "0",
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "ragged": {
   "err": "ValueError",
   "msg": "Matrix must be square: row 1 has length 1 != 2"
  },
  "square_frust": {
   "cycle": [
    3,
    0,
    1,
    2,
    3
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "stoq": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    0
   ],
   "m": [
    [
     "0",
     "-1"
    ],
    [
     "-1",
     "0"
    ]
   ],
   "t": "RestrictedSignGaugeRepair"
  },
  "tri_frust": {
   "cycle": [
    1,
    0,
    2,
    1
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "tri_ok": {
   "cycle": [
    1,
    0,
    2,
    1
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  }
 },
 "classify": [
  [
   "Preserve",
   "[0]"
  ],
  [
   "Repair",
   "[0]"
  ],
  [
   "Refuse",
   "[NonZero - UnreconciledDiscrepancy]"
  ],
  [
   "Refuse",
   "[NonZero - UnreconciledDiscrepancy]"
  ],
  [
   "Repair",
   "[0]"
  ]
 ],
 "dbcnf": [
  [
   1,
   2,
   1,
   3
  ],
  true,
  false,
  [],
  [
   "a",
   "b",
   "c"
  ]
 ],
 "dhnf": {
  "coexact": [
   "HodgeDecomposedExact",
   true,
   true,
   false
  ],
  "drift": [
   "RoundingDriftRefusal",
   false,
   false,
   false
  ],
  "exact": [
   "HodgeDecomposedExact",
   true,
   true,
   true
  ],
  "harm": [
   "HarmonicObstructionDetected",
   true,
   true,
   false
  ],
  "harm_ok": [
   "HodgeDecomposedWithHarmonic",
   true,
   true,
   false
  ],
  "nonorth": [
   "RoundingDriftRefusal",
   true,
   false,
   false
  ]
 },
 "freshness": {
  "empty": [],
  "float_lag": [
   {
    "authorized": true,
    "observer_id": "strict",
    "reason": "Replica lag (0.5s) is within the observer's max limit (1s).",
    "terminal_route": "AuthorizedFresh"
   },
   {
    "authorized": true,
    "observer_id": "relaxed",
    "reason": "Replica lag (0.5s) is within the observer's max limit (5s).",
    "terminal_route": "AuthorizedFresh"
   }
  ],
  "main": [
   {
    "authorized": false,
    "observer_id": "strict",
    "reason": "Replica lag (3s) exceeds the observer's max limit (1s).",
    "terminal_route": "RefreshRequired"
   },
   {
    "authorized": true,
    "observer_id": "relaxed",
    "reason": "Replica lag (3s) is within the observer's max limit (5s).",
    "terminal_route": "AuthorizedFresh"
   },
   {
    "authorized": false,
    "observer_id": "noscope",
    "reason": "Observer 'noscope' has missing or malformed authorized_scopes.",
    "terminal_route": "Refuse"
   },
   {
    "authorized": false,
    "observer_id": "badlag",
    "reason": "Observer 'badlag' has missing or invalid max_lag_seconds (-1).",
    "terminal_route": "ConservativeInvalidate"
   },
   {
    "authorized": false,
    "observer_id": "other",
    "reason": "Observer is not authorized for packet scope: 'public'.",
    "terminal_route": "Refuse"
   },
   {
    "authorized": true,
    "observer_id": "unknown",
    "reason": "Replica lag (3s) is within the observer's max limit (3.0s).",
    "terminal_route": "AuthorizedFresh"
   },
   {
    "authorized": false,
    "observer_id": 7,
    "reason": "Observer '7' has missing or invalid max_lag_seconds (x).",
    "terminal_route": "ConservativeInvalidate"
   },
   {
    "authorized": false,
    "observer_id": "tuple",
    "reason": "Replica lag (3s) exceeds the observer's max limit (Trues).",
    "terminal_route": "RefreshRequired"
   }
  ],
  "neglag": [
   {
    "authorized": false,
    "observer_id": "strict",
    "reason": "Replica lag is missing or null or malformed; unable to verify SLA budget.",
    "terminal_route": "ConservativeInvalidate"
   }
  ],
  "nolag": [
   {
    "authorized": false,
    "observer_id": "strict",
    "reason": "Replica lag is missing or null or malformed; unable to verify SLA budget.",
    "terminal_route": "ConservativeInvalidate"
   }
  ],
  "noscope": [
   {
    "authorized": false,
    "observer_id": "strict",
    "reason": "Packet scope is missing or malformed; freshness evaluation fails closed without explicit scope.",
    "terminal_route": "Refuse"
   },
   {
    "authorized": false,
    "observer_id": "relaxed",
    "reason": "Packet scope is missing or malformed; freshness evaluation fails closed without explicit scope.",
    "terminal_route": "Refuse"
   },
   {
    "authorized": false,
    "observer_id": "unknown",
    "reason": "Packet scope is missing or malformed; freshness evaluation fails closed without explicit scope.",
    "terminal_route": "Refuse"
   }
  ],
  "strlag": [
   {
    "authorized": false,
    "observer_id": "strict",
    "reason": "Replica lag is missing or null or malformed; unable to verify SLA budget.",
    "terminal_route": "ConservativeInvalidate"
   }
  ]
 },
 "ledger": {
  "count_float": [
   true,
   null
  ],
  "count_mismatch": [
   false,
   "Record count mismatch: declared 2, actual 1"
  ],
  "count_str": [
   false,
   "Record count mismatch: declared 1, actual 1"
  ],
  "dicterased": [
   true,
   null
  ],
  "head": [
   true,
   null
  ],
  "is_sealed_noentries": [
   false,
   "Declared sealed loss ledger is missing entries"
  ],
  "no_count": [
   false,
   "Loss ledger has entries but missing mandatory record_count"
  ],
  "no_entries": [
   true,
   null
  ],
  "nodigest": [
   false,
   "Loss ledger is unsealed (mandatory cryptographic digest merkle_digest is missing)"
  ],
  "noerased": [
   false,
   "Loss ledger has no declared erased attributes"
  ],
  "notdict": [
   false,
   "Loss ledger is not a dictionary"
  ],
  "ok": [
   true,
   null
  ],
  "sealed_noentries": [
   false,
   "Declared sealed loss ledger is missing entries"
  ],
  "strerased": [
   true,
   null
  ],
  "tamper": [
   false,
   "Digest mismatch: declared 787387e8571b109b07b4923cacf75e4b99735db0941d4082e419fc83f683575f, computed ffe3d6ee44f9eb1cb5ffccd6d57be496b0f6f43a9233d7ac464557791eb6b159"
  ]
 },
 "ledger_digest": "787387e8571b109b07b4923cacf75e4b99735db0941d4082e419fc83f683575f",
 "micnf": {
  "dup": [
   "MeronExactCancellation",
   [],
   [
    "a",
    "b"
   ],
   "7",
   "7"
  ],
  "empty": [
   "MeronExactCancellation",
   [],
   [],
   "0",
   "0"
  ],
  "fixed": [
   "FixedPointViolationRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "float": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal: weight for a must be rational"
  },
  "missing": {
   "err": "ValueError",
   "msg": "Cancellation path 'zz' not in declared sectors"
  },
  "negsurv": [
   "NegativeSurvivorRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "nopartner": {
   "err": "ValueError",
   "msg": "Involution map must map cancellation set into itself: a -> None"
  },
  "notinto": {
   "err": "ValueError",
   "msg": "Involution map must map cancellation set into itself: a -> b"
  },
  "notinv": {
   "err": "ValueError",
   "msg": "Involution property violated: Xi(Xi(a)) = d != a"
  },
  "ok": [
   "MeronExactCancellation",
   [
    [
     "a",
     "b"
    ],
    [
     "d",
     "e"
    ]
   ],
   [
    "c"
   ],
   "3",
   "3"
  ],
  "sign": {
   "err": "ValueError",
   "msg": "Sign must be +1 or -1, got 2"
  },
  "signpres": [
   "SignPreservingPairRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "weight": [
   "WeightMismatchRefusal",
   [],
   [],
   "0",
   "0"
  ]
 },
 "monotone": [
  [
   true,
   []
  ],
  [
   false,
   [
    "Monotonicity violation: relaxed authorized packet but less stringent observer strict refused"
   ]
  ],
  [
   true,
   []
  ]
 ],
 "observer_spec": [
  true,
  false,
  true
 ],
 "quantile": {
  "badq": {
   "err": "ValueError",
   "msg": "Quantile parameter q must be in [0, 1], got 1.5"
  },
  "buckets": [
   [
    0,
    2
   ],
   [
    1,
    2
   ],
   [
    3,
    1
   ],
   [
    4,
    3
   ]
  ],
  "count": 8,
  "empty_est": null,
  "emptysketch": [
   "Recompute",
   null,
   25.5,
   null,
   15.0,
   false,
   "EmptyQuantileSketch"
  ],
  "emptyvals": [
   "Recompute",
   null,
   null,
   null,
   15.0,
   false,
   "EmptyPartitionValues"
  ],
  "est": [
   0.0,
   10.0,
   20.0,
   47.333333333333336,
   50.0
  ],
  "neg": [
   [
    [
     -3,
     1
    ],
    [
     -1,
     1
    ],
    [
     0,
     1
    ],
    [
     1,
     1
    ],
    [
     6,
     1
    ]
   ],
   0.25,
   3.5,
   -1.5
  ],
  "none": [
   "Recompute",
   null,
   25.5,
   null,
   15.0,
   false,
   "MissingQuantileSketch"
  ],
  "one": [
   "Repair",
   12.0,
   7.5,
   4.5,
   15.0,
   true,
   "Quantile error 4.5000 within tolerance 15.0"
  ],
  "q9": [
   "Repair",
   47.333333333333336,
   47.599999999999994,
   0.2666666666666586,
   2.5,
   true,
   "Quantile error 0.2667 within tolerance 2.5"
  ],
  "repair": [
   "Repair",
   20.0,
   25.5,
   5.5,
   15.0,
   true,
   "Quantile error 5.5000 within tolerance 15.0"
  ],
  "tight": [
   "Recompute",
   20.0,
   25.5,
   5.5,
   0.001,
   false,
   "Quantile error 5.5000 exceeds tolerance 0.001"
  ]
 },
 "reconcile": {
  "empty_morphism": {
   "authorized": true,
   "case_id": "c11",
   "certified": true,
   "decision": "Authorized",
   "obstruction_class": "[0]",
   "reason": "Bidirectional reconciliation commute is exact with zero obstruction.",
   "reconciled": true,
   "repair": null,
   "terminal_route": "Preserve"
  },
  "emptyverifier": {
   "authorized": false,
   "case_id": "unknown",
   "certified": false,
   "decision": "NotAuthorized",
   "obstruction_class": "[NonZero - MissingVerifier]",
   "reason": "No policy verifier is associated with target domain state.",
   "reconciled": false,
   "repair": null,
   "terminal_route": "MissingVerifier"
  },
  "exact": {
   "authorized": true,
   "case_id": "c7",
   "certified": true,
   "decision": "Authorized",
   "obstruction_class": "[0]",
   "reason": "Bidirectional reconciliation commute is exact with zero obstruction.",
   "reconciled": true,
   "repair": null,
   "terminal_route": "Preserve"
  },
  "ledger_missing": {
   "authorized": false,
   "case_id": "c4",
   "certified": false,
   "decision": "NotAuthorized",
   "obstruction_class": "[NonZero - MissingLossLedger]",
   "reason": "Lossy quotient projection erases attributes without a declared, sealed LossLedger.",
   "reconciled": false,
   "repair": null,
   "terminal_route": "LossLedgerMissing"
  },
  "ledger_ok_exact": {
   "authorized": true,
   "case_id": "c6",
   "certified": true,
   "decision": "Authorized",
   "obstruction_class": "[0]",
   "reason": "Bidirectional reconciliation commute is exact with zero obstruction.",
   "reconciled": true,
   "repair": null,
   "terminal_route": "Preserve"
  },
  "ledger_tampered": {
   "authorized": false,
   "case_id": "c5",
   "certified": false,
   "decision": "NotAuthorized",
   "obstruction_class": "[NonZero - TamperedLossLedger]",
   "reason": "Loss ledger failed cryptographic seal verification: Digest mismatch: declared 787387e8571b109b07b4923cacf75e4b99735db0941d4082e419fc83f683575f, computed ffe3d6ee44f9eb1cb5ffccd6d57be496b0f6f43a9233d7ac464557791eb6b159",
   "reconciled": false,
   "repair": null,
   "terminal_route": "LossLedgerTampered"
  },
  "noverifier": {
   "authorized": false,
   "case_id": "c3",
   "certified": false,
   "decision": "NotAuthorized",
   "obstruction_class": "[NonZero - MissingVerifier]",
   "reason": "No policy verifier is associated with target domain state.",
   "reconciled": false,
   "repair": null,
   "terminal_route": "MissingVerifier"
  },
  "pending": {
   "authorized": false,
   "case_id": "c2",
   "certified": true,
   "decision": "NotAuthorized",
   "obstruction_class": "[0]",
   "reason": "Morphism has valid structure but active target verifier has not completed verification.",
   "reconciled": false,
   "repair": null,
   "terminal_route": "AuthorityLaundering"
  },
  "refuse": {
   "authorized": false,
   "case_id": "c9",
   "certified": false,
   "decision": "NotAuthorized",
   "discrepancies": {
    "a:USD": 10,
    "c:USD": -3
   },
   "obstruction_class": "[NonZero - UnreconciledDiscrepancy]",
   "reason": "Morphism exhibits non-trivial homological obstruction across accounts: ['a:USD', 'c:USD'].",
   "reconciled": false,
   "repair": null,
   "terminal_route": "Refuse"
  },
  "refuse_extra": {
   "authorized": false,
   "case_id": "c10",
   "certified": false,
   "decision": "NotAuthorized",
   "discrepancies": {
    "a:USD": 10,
    "c:USD": -3
   },
   "obstruction_class": "[NonZero - UnreconciledDiscrepancy]",
   "reason": "Morphism exhibits non-trivial homological obstruction across accounts: ['a:USD', 'c:USD'].",
   "reconciled": false,
   "repair": null,
   "terminal_route": "Refuse"
  },
  "repair": {
   "authorized": true,
   "case_id": "c8",
   "certified": true,
   "decision": "Authorized",
   "obstruction_class": "[0]",
   "reason": "Defect cochain is coboundary exact; resolved via verified compensating witness.",
   "reconciled": true,
   "repair": {
    "compensating_cochains": [
     {
      "account_id": "a",
      "amount_cents": 10
     },
     {
      "account_id": "c",
      "amount_cents": -3
     }
    ],
    "reconciled_balances": {
     "a:USD": 160,
     "b:EUR": 7,
     "c:USD": -3
    }
   },
   "terminal_route": "Repair"
  },
  "str_verifier": {
   "authorized": false,
   "case_id": "c1",
   "certified": false,
   "decision": "NotAuthorized",
   "obstruction_class": "[NonZero - UnauthenticatedVerifierString]",
   "reason": "Target verifier 'trusted' is a bare string claim; authenticated execution record is required.",
   "reconciled": false,
   "repair": null,
   "terminal_route": "MissingVerifier"
  }
 },
 "snf": {
  "[[-4, 6], [10, -15]]": [
   1
  ],
  "[[0, 0], [0, 0]]": [],
  "[[0, 2], [3, 0]]": [
   1,
   6
  ],
  "[[1, 2, 3], [4, 5, 6], [7, 8, 9]]": [
   1,
   3
  ],
  "[[2, 0], [0, 3]]": [
   1,
   6
  ],
  "[[2, 3], [3, 5], [4, 7]]": [
   1,
   1
  ],
  "[[2, 4, 4], [-6, 6, 12], [10, -4, -16]]": [
   2,
   6,
   12
  ],
  "[[6]]": [
   6
  ],
  "[[]]": [],
  "[]": []
 },
 "tsnf": {
  "badface": {
   "betti": {
    "b0": 1,
    "b1": 0,
    "b2": 0
   },
   "canon": false,
   "chi": 1,
   "defects": [
    "Non-canonical face orientation or duplicate: (2, 1, 0)"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Reject",
   "stokes": true,
   "torsion": []
  },
  "ball": {
   "betti": {
    "b0": 1,
    "b1": 0,
    "b2": 0,
    "b3": 0
   },
   "canon": true,
   "chi": 1,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "circle": {
   "betti": {
    "b0": 1,
    "b1": 1,
    "b2": 0
   },
   "canon": true,
   "chi": 0,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "disk": {
   "betti": {
    "b0": 1,
    "b1": 0,
    "b2": 0
   },
   "canon": true,
   "chi": 1,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "dup": {
   "betti": {
    "b0": 2,
    "b1": 1,
    "b2": 0,
    "b3": 1
   },
   "canon": false,
   "chi": 0,
   "defects": [
    "Non-canonical vertex list (unsorted or duplicates): [0, 1, 1]",
    "Duplicate edges declared in 1-skeleton",
    "Duplicate faces declared in 2-skeleton",
    "Duplicate tetrahedra declared in 3-skeleton",
    "Non-canonical edge orientation or duplicate: (1, 0)",
    "Face boundary edge (1, 2) not present in edge list",
    "Face boundary edge (0, 2) not present in edge list",
    "Face boundary edge (1, 2) not present in edge list",
    "Face boundary edge (0, 2) not present in edge list",
    "Tetrahedron boundary face (1, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 1, 3) not present in face list",
    "Tetrahedron boundary face (1, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 1, 3) not present in face list",
    "Stokes nilpotency failure at d1.d2 (vertex 0, face 0): prod=-1"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Reject",
   "stokes": false,
   "torsion": []
  },
  "empty": {
   "betti": {
    "b0": 0,
    "b1": 0,
    "b2": 0
   },
   "canon": true,
   "chi": 0,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "foreign_vertex": {
   "betti": {
    "b0": 2,
    "b1": 1,
    "b2": 0
   },
   "canon": true,
   "chi": 1,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "missing_arrow": {
   "betti": {
    "b0": 2,
    "b1": -1,
    "b2": 0
   },
   "canon": true,
   "chi": 3,
   "defects": [
    "Face boundary edge (1, 2) not present in edge list",
    "Face boundary edge (0, 2) not present in edge list",
    "Stokes nilpotency failure at d1.d2 (vertex 0, face 0): prod=-1"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Refuse",
   "stokes": false,
   "torsion": []
  },
  "missing_face": {
   "betti": {
    "b0": 1,
    "b1": 2,
    "b2": -1,
    "b3": 0
   },
   "canon": true,
   "chi": -2,
   "defects": [
    "Tetrahedron boundary face (1, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 2, 3) not present in face list",
    "Tetrahedron boundary face (0, 1, 3) not present in face list",
    "Stokes nilpotency failure at d2.d3 (edge 0, tetrahedron 0): prod=-1"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Refuse",
   "stokes": false,
   "torsion": []
  },
  "points": {
   "betti": {
    "b0": 2,
    "b1": 0,
    "b2": 0
   },
   "canon": true,
   "chi": 2,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "reversed_edge": {
   "betti": {
    "b0": 1,
    "b1": 0,
    "b2": 0
   },
   "canon": false,
   "chi": 1,
   "defects": [
    "Non-canonical edge orientation or duplicate: (2, 0)"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Reject",
   "stokes": true,
   "torsion": []
  },
  "sphere": {
   "betti": {
    "b0": 1,
    "b1": 0,
    "b2": 1
   },
   "canon": true,
   "chi": 2,
   "defects": [],
   "div": true,
   "euler_ok": true,
   "is": true,
   "status": "Accept",
   "stokes": true,
   "torsion": []
  },
  "unsorted": {
   "betti": {
    "b0": 1,
    "b1": 1,
    "b2": 0
   },
   "canon": false,
   "chi": 0,
   "defects": [
    "Non-canonical vertex list (unsorted or duplicates): [1, 0, 2]"
   ],
   "div": true,
   "euler_ok": true,
   "is": false,
   "status": "Reject",
   "stokes": true,
   "torsion": []
  }
 },
 "zfnf": {
  "df_false": [
   "InfeasibleDualViolationRefusal",
   "1",
   "1",
   "0",
   true,
   false
  ],
  "dual_bad": [
   "InfeasibleDualViolationRefusal",
   "3",
   "3",
   "0",
   true,
   false
  ],
  "eq": [
   "CertifiedOptimalZeroGap",
   "5/2",
   "5/2",
   "0",
   true,
   true
  ],
  "float": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal: floating-point type in Zero-Float pipeline"
  },
  "float_sol": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal: floating-point type in Zero-Float pipeline"
  },
  "gap": [
   "SuboptimalPositiveGap",
   "1",
   "2",
   "1",
   true,
   true
  ],
  "index": {
   "err": "IndexError",
   "msg": "list index out of range"
  },
  "matrix_float": [
   "CertifiedOptimalZeroGap",
   "3",
   "3",
   "0",
   true,
   true
  ],
  "neg": [
   "InfeasibleDualViolationRefusal",
   "2",
   "1",
   "-1",
   true,
   false
  ],
  "no_matrix": [
   "CertifiedOptimalZeroGap",
   "3",
   "3",
   "0",
   true,
   true
  ],
  "pf_false": [
   "InfeasiblePrimalViolationRefusal",
   "1",
   "1",
   "0",
   false,
   true
  ],
  "sol_bad_b": [
   "InfeasiblePrimalViolationRefusal",
   "3",
   "3",
   "0",
   false,
   true
  ],
  "sol_neg": [
   "InfeasiblePrimalViolationRefusal",
   "1",
   "1",
   "0",
   false,
   true
  ],
  "sol_ok": [
   "CertifiedOptimalZeroGap",
   "3",
   "3",
   "0",
   true,
   true
  ]
 }
}

"##;
