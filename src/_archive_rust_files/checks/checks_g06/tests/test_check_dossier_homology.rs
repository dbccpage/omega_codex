//! Tests for the dossier homology check. FINITE_COMPUTATION, PFP@8050c66.

use checks_g06::dossier_homology as m;
use checks_g06::jobj;
use checks_g06::pyjson::J;
use num_bigint::BigInt;

fn result() -> J {
    m::run_checks(&m::expected(), &m::dossiers())
}

#[test]
fn pass() {
    let r = result();
    assert_eq!(r["ok"], J::Bool(true), "{}", r["mismatches"].dumps(None, false));
}

#[test]
fn four_betti_mismatches() {
    let r = result();
    let total: usize = r["results"]["dossiers"].as_arr().unwrap().iter().map(|d| d["declared_mismatches"].len()).sum();
    assert_eq!(total, 4);
}

#[test]
fn torsion_carrier_chain_h2() {
    let r = m::analyse(&m::dossiers()[5]).unwrap();
    assert_eq!(r.dimensions, vec![4, 6, 4, 1]);
    assert_eq!(r.free_ranks, vec![1, 0, 0, 0]);
    assert_eq!(r.chain_torsion, vec![("H2".to_string(), vec![BigInt::from(2)])]);
    assert_eq!(r.mod2, vec![1, 0, 1, 1]);
    assert!(r.uct_agrees);
}

#[test]
fn smith_certificate_replays() {
    let mut replayed = 0;
    for case in m::dossiers() {
        let (_, mats) = m::admit(&case.mats).unwrap();
        for mat in &mats {
            let a = m::transpose(mat);
            let (u, d, v) = m::smith(&a);
            let inv = m::check_certificate(&a, &u, &d, &v).unwrap();
            assert_eq!(inv.len(), m::rank_q(mat));
            replayed += 1;
        }
    }
    assert_eq!(replayed, 22);
}

#[test]
fn refusals() {
    let r = result();
    let rows = r["results"]["refusals"].as_arr().unwrap();
    assert_eq!(rows.len(), 13);
    for row in rows {
        assert_eq!(row["raised"], row["expected"], "{:?}", row["name"]);
    }
}

#[test]
fn changed_data_refused_by_run() {
    let mut changed = m::dossiers();
    changed[0].mats[0][0][0] = m::Entry::int(1);
    let r = m::run_checks(&m::expected(), &changed);
    assert_eq!(r["ok"], J::Bool(false));
    assert_eq!(r["mismatches"][0]["got"], J::s("R_DATA_DIGEST"));
}

#[test]
fn mutated_expectation_fails() {
    let mut mutated = m::expected();
    let mut torsion = mutated["chain_torsion"].as_arr().unwrap().to_vec();
    assert_eq!(torsion[5], jobj! { "H2" => vec![2] });
    torsion[5] = J::Obj(vec![]);
    mutated.set("chain_torsion", J::Arr(torsion));
    let r = m::run_checks(&mutated, &m::dossiers());
    assert_eq!(r["ok"], J::Bool(false));
    assert!(r["mismatches"].as_arr().unwrap().iter().any(|x| x["count"] == J::s("chain_torsion")));
}

#[test]
fn main_reports_pass() {
    let (text, code) = m::main_report();
    assert_eq!(code, 0);
    assert!(text.contains("PASS"));
}
