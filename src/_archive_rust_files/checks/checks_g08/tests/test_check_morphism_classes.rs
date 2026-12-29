//! Tests for the morphism-class census. FINITE_COMPUTATION at carrier size at most 3.
//!
//! Where the Python tests patched a module function or constant, the same replacement is
//! passed here through `Hooks`.
use checks_g08::morphism_classes as m;
use checks_g08::pyjson::J;

fn ok(hooks: &m::Hooks) -> bool {
    m::run_checks(hooks)["ok"] == J::Bool(true)
}

fn int(res: &J, key: &str) -> i64 {
    res[key].as_i64().unwrap()
}

fn sorted_strings(v: &J) -> Vec<String> {
    let mut out: Vec<String> = v.as_arr().unwrap().iter().map(|s| s.as_str().unwrap().to_string()).collect();
    out.sort();
    out
}

#[test]
fn test_run_passes_counts_and_admitting_classes() {
    let res = m::run_checks(&m::Hooks::standard());
    assert_eq!(res["ok"], J::Bool(true), "{:?}", res["mismatches"]);
    assert_eq!(res["label"].as_str(), Some("FINITE_COMPUTATION"));
    assert_eq!(int(&res, "max_carrier"), 3);
    assert_eq!((int(&res, "candidates"), int(&res, "classes"), int(&res, "primary_cells")), (32, 32, 1024));
    assert_eq!((int(&res, "primary_objects"), int(&res, "secondary_objects")), (2337, 196));
    assert_eq!((int(&res, "primary_initial_cells"), int(&res, "secondary_initial_cells")), (20, 16));
    assert_eq!(sorted_strings(&res["primary_admitting"]), ["{P,E}", "{P,NE}", "{P}"]);
    assert_eq!(sorted_strings(&res["secondary_admitting"]), ["{P,E,I}", "{P,E}", "{P,I}", "{P,NE,I}", "{P,NE}", "{P}"]);
}

#[test]
fn test_main_prints_pass() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_morphism_classes")).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).trim_end().ends_with("PASS"));
}

fn always(cond: &'static str) -> impl Fn(&str, &m::Cand, &m::Obj, &[usize; 2]) -> bool {
    move |c, cand, obj, f| c == cond || m::holds(c, cand, obj, f)
}

#[test]
fn test_point_condition_that_always_holds_is_refused() {
    assert!(!ok(&m::Hooks { holds: &always("P"), ..m::Hooks::standard() }));
}

#[test]
fn test_non_edge_condition_read_as_edge_condition_is_refused() {
    let swapped = |c: &str, cand: &m::Cand, obj: &m::Obj, f: &[usize; 2]| {
        m::holds(if c == "NE" { "E" } else { c }, cand, obj, f)
    };
    assert!(!ok(&m::Hooks { holds: &swapped, ..m::Hooks::standard() }));
}

#[test]
fn test_injectivity_that_always_holds_is_refused() {
    // then {P,I} is initial over the primary class as well
    assert!(!ok(&m::Hooks { holds: &always("I"), ..m::Hooks::standard() }));
}

#[test]
fn test_surjectivity_that_always_holds_is_refused() {
    assert!(!ok(&m::Hooks { holds: &always("S"), ..m::Hooks::standard() }));
}

#[test]
fn test_bound_two_is_refused() {
    // without three-point objects the counts change and S is not excluded
    assert!(!ok(&m::Hooks { max_carrier: 2, ..m::Hooks::standard() }));
}

#[test]
fn test_objects_without_the_asserted_pair_are_refused() {
    let everything = |n: usize, irreflexive: bool, _: &m::Hooks| -> Vec<m::Obj> {
        let mut out = Vec::new();
        for r in m::relations(n) {
            for a in 0..n {
                for b in 0..n {
                    if !(irreflexive && m::has_loop(&r)) {
                        out.push((n, r, a, b));
                    }
                }
            }
        }
        out
    };
    assert!(!ok(&m::Hooks { objects: &everything, ..m::Hooks::standard() }));
}

#[test]
fn test_loop_detector_that_sees_nothing_is_refused() {
    assert!(!ok(&m::Hooks { has_loop: &|_| false, ..m::Hooks::standard() }));
}
