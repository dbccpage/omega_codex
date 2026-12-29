//! Tests for the check_record_reading_lift module. FINITE_COMPUTATION, PFP@8050c66.

use checks_g07::check_record_reading_lift as m;
use checks_g07::pyjson::J;
use std::sync::OnceLock;

fn computed() -> &'static J {
    static C: OnceLock<J> = OnceLock::new();
    C.get_or_init(|| m::compute().expect("compute is not refused"))
}

fn result() -> &'static J {
    static R: OnceLock<J> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::expected(), Some(computed())))
}

fn at<'a>(v: &'a J, path: &[&str]) -> &'a J {
    path.iter().fold(v, |v, k| v.get(k).unwrap_or_else(|| panic!("missing key {k}")))
}

fn mismatches(r: &J) -> &Vec<J> {
    match at(r, &["mismatches"]) {
        J::Arr(a) => a,
        other => panic!("{other:?}"),
    }
}

#[test]
fn pass() {
    assert_eq!(at(result(), &["ok"]), &J::Bool(true), "{:?}", mismatches(result()));
}

#[test]
fn key_padding() {
    assert_eq!(m::key_at(&[0], 0, 3).unwrap(), vec![0, 0, 0]);
    assert_eq!(m::key_at(&[0, 1], 1, 3).unwrap(), vec![0, 0, 1]);
    assert_eq!(m::key_at(&[0, 1, 2, 0, 1], 4, 3).unwrap(), vec![2, 0, 1]);
}

#[test]
fn answers_write_their_demands() {
    assert_eq!(m::run(&m::answer0(), 2, &m::OPS, 0, 3).unwrap(), m::DEMAND0.to_vec());
    assert_eq!(m::run(&m::answer1(), 3, &m::OPS, 0, 5).unwrap(), m::DEMAND1.to_vec());
}

#[test]
fn counts() {
    let r = at(result(), &["results"]);
    assert_eq!((at(r, &["step0", "rung0_writers"]), at(r, &["step0", "rung0_programs"])), (&J::from(0), &J::from(64)));
    assert_eq!((at(r, &["step1", "rung1_writers"]), at(r, &["step1", "rung1_programs"])), (&J::from(0), &J::from(262144)));
    assert_eq!((at(r, &["step0", "tied_minima"]), at(r, &["step0", "min_cost"])), (&J::from(2), &J::from(3)));
    assert_eq!((at(r, &["step1", "tied_minima"]), at(r, &["step1", "min_cost"])), (&J::from(16), &J::from(5)));
}

#[test]
fn refusals() {
    let rows = m::refusal_controls();
    assert_eq!(rows.len(), 8);
    for (name, expected, raised) in rows {
        assert_eq!(raised, expected, "{name}");
    }
    let J::Arr(listed) = at(result(), &["results", "refusals"]) else { panic!("refusals is a list") };
    for row in listed {
        assert_eq!(at(row, &["raised"]), at(row, &["expected"]), "{:?}", at(row, &["name"]));
    }
}

#[test]
fn transcription_digest() {
    assert_eq!(m::data_digest(&m::own_transcription()), m::DATA_SHA256);
    let changed = [m::OPS[0], m::OPS[1], [1, 2, 1]];
    let t = m::transcription(m::N, &changed, &[&m::DEMAND0, &m::DEMAND1], &[&m::answer0(), &m::answer1()]);
    assert_eq!(m::admit_transcription(&t).unwrap_err().code, "R_DATA_DIGEST");
    let mut swapped = m::answer1();
    swapped.insert(vec![2, 0, 1], 0);
    let t = m::transcription(m::N, &m::OPS, &[&m::DEMAND0, &m::DEMAND1], &[&m::answer0(), &swapped]);
    assert!(m::admit_transcription(&t).is_err());
}

#[test]
fn mutated_expectation_fails() {
    let J::Obj(mut exp) = m::expected() else { panic!("expected is an object") };
    for (k, v) in exp.iter_mut() {
        if k == "step1" {
            let J::Obj(step) = v else { panic!("step1 is an object") };
            for (kk, vv) in step.iter_mut() {
                if kk == "tied_minima" {
                    *vv = J::from(15);
                }
            }
        }
    }
    let r = m::run_checks(&J::Obj(exp), Some(computed()));
    assert_eq!(at(&r, &["ok"]), &J::Bool(false));
    assert!(mismatches(&r).iter().any(|x| at(x, &["count"]) == &J::from("step1")));
}

#[test]
fn main_passes() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_record_reading_lift")).output().expect("run the binary");
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).contains("PASS"));
}
