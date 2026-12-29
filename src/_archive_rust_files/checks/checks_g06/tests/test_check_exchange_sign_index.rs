//! Tests for the two-occupant exchange sign index on 1,098 labelled graphs.
//! FINITE_COMPUTATION at the stated bound only.

use checks_g06::exchange_sign_index as cesi;
use checks_g06::exchange_sign_index::{Edge, Verdict};
use checks_g06::pyjson::J;
use std::sync::OnceLock;

const SQUARE: [Edge; 4] = [(0, 1), (0, 2), (1, 3), (2, 3)];
const PATH4: [Edge; 3] = [(0, 1), (1, 2), (2, 3)];
const STAR4: [Edge; 3] = [(0, 1), (0, 2), (0, 3)];

fn result() -> &'static J {
    static RESULT: OnceLock<J> = OnceLock::new();
    RESULT.get_or_init(|| cesi::run_checks().unwrap())
}

fn odd_walk(verdict: Verdict) -> (usize, Vec<cesi::Step>) {
    match verdict {
        Verdict::Odd { start, steps } => (start, steps),
        Verdict::Gauge(_) => panic!("expected an odd closed walk"),
    }
}

fn gauge(verdict: Verdict) -> Vec<bool> {
    match verdict {
        Verdict::Gauge(alpha) => alpha,
        Verdict::Odd { .. } => panic!("expected a rephasing"),
    }
}

#[test]
fn control_path_rephasable_square_obstructed() {
    assert!(cesi::controls().unwrap());
    let (cfg, le) = cesi::config_graph(4, &PATH4).unwrap();
    let alpha = gauge(cesi::search(cfg.len(), &le));
    assert!(cesi::verify_gauge(cfg.len(), &le, &alpha));
    let (cfg, le) = cesi::config_graph(4, &SQUARE).unwrap();
    let (start, steps) = odd_walk(cesi::search(cfg.len(), &le));
    assert!(cesi::verify_odd_walk(&le, start, &steps));
}

#[test]
fn negative_cases_all_refused() {
    let cases = cesi::negative_cases().unwrap();
    assert_eq!(cases.len(), 6);
    for (name, refused) in cases {
        assert!(refused, "{name}");
    }
}

#[test]
fn corrupted_rephasing_refused() {
    let (cfg, le) = cesi::config_graph(4, &PATH4).unwrap();
    let mut alpha = gauge(cesi::search(cfg.len(), &le));
    alpha[0] = !alpha[0];
    assert!(!cesi::verify_gauge(cfg.len(), &le, &alpha));
    // a rephasing of the wrong length is refused as well
    alpha[0] = !alpha[0];
    alpha.pop();
    assert!(!cesi::verify_gauge(cfg.len(), &le, &alpha));
}

#[test]
fn odd_walk_with_step_removed_refused() {
    let (cfg, le) = cesi::config_graph(4, &SQUARE).unwrap();
    let (start, steps) = odd_walk(cesi::search(cfg.len(), &le));
    assert!(cesi::verify_odd_walk(&le, start, &steps));
    for i in 0..steps.len() {
        let mut cut = steps.clone();
        cut.remove(i);
        assert!(!cesi::verify_odd_walk(&le, start, &cut));
    }
    // an empty walk and a step along an edge that does not exist are no certificate
    assert_eq!(cesi::closed_walk_parity(&le, start, &[]), None);
    assert_eq!(cesi::closed_walk_parity(&le, start, &[(le.len(), true)]), None);
}

#[test]
fn bipartite_alone_disagrees_on_star() {
    let (cfg, le) = cesi::config_graph(4, &STAR4).unwrap();
    assert!(cesi::is_bipartite(4, &STAR4));
    assert!(cesi::search(cfg.len(), &le).is_odd());
    let want = J::Arr(vec![J::Int(4), J::from(STAR4.to_vec())]);
    assert_eq!(result()["smallest_bipartite_obstructed"], want);
}

#[test]
fn every_count_matches_expected() {
    assert_eq!(result()["ok"], J::Bool(true), "{:?}", result()["mismatches"]);
    let expected = cesi::expected();
    let items = expected.as_obj().unwrap();
    assert_eq!(items.len(), 18);
    for (key, value) in items {
        assert!(cesi::json_eq(&result()[key.as_str()], value), "{key}");
    }
}

#[test]
fn headline_numbers() {
    let r = result();
    assert_eq!(r["graphs"], J::Int(1098));
    assert_eq!(
        (r["bipartite_rephasable"].as_i128(), r["bipartite_obstructed"].as_i128(), r["nonbipartite_obstructed"].as_i128()),
        (Some(249), Some(177), Some(672))
    );
    assert_eq!(r["search_vs_linear_forest_disagreements"], J::Int(0));
}

#[test]
fn end_to_end_main() {
    let mut buf = Vec::new();
    let code = cesi::main_with(&mut buf);
    let out = String::from_utf8(buf).unwrap();
    assert_eq!(code, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
}

#[test]
fn fundamental_cycles_even_on_path_and_refused_on_square() {
    let (cfg, le) = cesi::config_graph(4, &PATH4).unwrap();
    let walks = cesi::fundamental_walks(cfg.len(), &le);
    assert!(!walks.is_empty());
    for (root, steps) in &walks {
        assert!(cesi::verify_even_walk(&le, *root, steps));
    }
    let (cfg, le) = cesi::config_graph(4, &SQUARE).unwrap();
    let (start, steps) = odd_walk(cesi::search(cfg.len(), &le));
    assert!(!cesi::verify_even_walk(&le, start, &steps));
    assert_eq!(result()["even_cycles_checked"], J::Int(330));
}

#[test]
fn mutation_detected() {
    for key in ["bipartite_obstructed", "search_vs_linear_forest_disagreements", "graphs", "even_cycles_checked"] {
        let mut mutated = cesi::expected();
        let bumped = mutated[key].as_i128().unwrap() + 1;
        mutated.set(key, J::Int(bumped));
        let res = cesi::run_checks_with(&mutated).unwrap();
        assert_eq!(res["ok"], J::Bool(false), "{key}");
        let names: Vec<&str> = res["mismatches"].as_arr().unwrap().iter().filter_map(|m| m["name"].as_str()).collect();
        assert!(names.contains(&key), "{key}");
    }
}
