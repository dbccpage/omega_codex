//! Tests for the chord-square repair census. FINITE_COMPUTATION, N in {2,3,4}.
use checks_g08::chord_square as m;
use checks_g08::pyjson::J;
use std::sync::OnceLock;

fn res() -> &'static J {
    static RES: OnceLock<J> = OnceLock::new();
    RES.get_or_init(|| m::run_checks(&m::expected()))
}

fn ints(v: &[i64]) -> J {
    J::Arr(v.iter().map(|x| J::from(*x)).collect())
}

#[test]
fn test_overall() {
    assert_eq!(res()["ok"], J::Bool(true), "{:?}", res()["mismatches"]);
    assert_eq!(res()["label"].as_str(), Some("FINITE_COMPUTATION"));
}

#[test]
fn test_control() {
    assert_eq!(res()["control_ok"], J::Bool(true));
    let mut t = 0;
    assert!(m::verify_repair(&[1, 0, 0, 0, 0], &[0, 0, 0, 0, 0], 3, 1, &mut t));
}

#[test]
fn test_negative_outer_blind() {
    let mut t = 0;
    let w = [0, 0, 0, 0, 1];
    assert!(m::wrong_outer_criterion(&w, 3));
    assert!(!m::has_section_search(&w, 3, &mut t));
    assert!(!m::has_section_faces(&w, 3));
}

#[test]
fn test_negative_price_two_claim() {
    let mut t = 0;
    let w = [1, 0, 1, 0, 0];
    assert_eq!(m::price_rule(&w, 3), 2);
    for i in 0..5 {
        for v in [1, 2] {
            let mut u = w;
            u[i] = (u[i] + v) % 3;
            assert!(!m::verify_repair(&w, &u, 3, 1, &mut t));
        }
    }
    assert_eq!(res()["negatives_refused"], J::Bool(true));
}

#[test]
fn test_counts_match_expected() {
    for (k, v) in m::expected() {
        assert_eq!(res()[k.as_str()], v, "{k}");
    }
}

#[test]
fn test_legacy_receipt_numbers() {
    let col = |key: &str| -> Vec<i64> {
        [2, 3, 4].iter().map(|n| res()[format!("n{n}_{key}").as_str()].as_i64().unwrap()).collect()
    };
    assert_eq!(col("outer_blind_wrong"), [8, 54, 192]);
    assert_eq!(col("classes"), [4, 9, 16]);
    assert_eq!(res()["n4_price_class_counts"], ints(&[1, 9, 6]));
}

#[test]
fn test_main() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_chord_square_repair_census")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0));
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}

#[test]
fn test_mutation() {
    for key in ["n3_sections", "n4_outer_blind_wrong", "n3_price_counts"] {
        let mut expected = m::expected();
        let bumped = match &expected[key] {
            J::Arr(items) => {
                let mut items = items.clone();
                items[0] = J::from(items[0].as_i64().unwrap() + 1);
                J::Arr(items)
            }
            other => J::from(other.as_i64().unwrap() + 1),
        };
        expected.insert(key.to_string(), bumped);
        let r = m::run_checks(&expected);
        assert_eq!(r["ok"], J::Bool(false));
        assert!(r["mismatches"].as_arr().unwrap().iter().any(|x| x["count"].as_str() == Some(key)), "{key}");
    }
}
