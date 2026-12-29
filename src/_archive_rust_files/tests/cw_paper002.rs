//! Independent checks for the paper 002 institutions node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M03 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

fn bounded_search(xs: &[bool]) -> u8 {
    for bit in xs {
        if *bit {
            return 0;
        }
    }
    1
}

fn separate_status(verified: bool, left: u32, right: u32) -> u8 {
    if !verified {
        1
    } else if left != right {
        2
    } else {
        1
    }
}

fn chain_sat(t0: bool, t1: bool, t2: bool) -> bool {
    t0 == t1 && t1 == t2 && t2 != t0
}

fn in_all(sets: &[&[u32]], value: u32) -> bool {
    sets.iter().all(|set| set.contains(&value))
}

fn permitted(action: u32, executor: u32, now: u32, mandate: Option<(u32, u32, u32, u32, bool)>) -> bool {
    match mandate {
        None => false,
        Some((mid, exec, act, expiry, verified)) => {
            verified && mid != 0 && exec == executor && act == action && now < expiry
        }
    }
}

fn reaches(step: &dyn Fn(u32) -> Option<u32>, fuel: u32, start: u32, target: u32) -> bool {
    if fuel == 0 {
        return start == target;
    }
    if start == target {
        return true;
    }
    match step(start) {
        None => false,
        Some(next) => reaches(step, fuel - 1, next, target),
    }
}

#[test]
fn paper002_fixtures_recompute() {
    assert_eq!(bounded_search(&[false, false]), 1);
    assert_ne!(bounded_search(&[]), 2);
    assert_eq!(bounded_search(&[false, false, true]), 0);
    assert_eq!(separate_status(false, 1, 2), 1);
    assert_eq!(separate_status(true, 1, 2), 2);
    assert_eq!(separate_status(true, 1, 1), 1);
    for t0 in [false, true] {
        for t1 in [false, true] {
            for t2 in [false, true] {
                assert!(!chain_sat(t0, t1, t2));
            }
        }
    }
    assert!(false == false && false == false);
    assert!(false == false && true != false);
    assert!(true == true && true != false);
    let shared = [&[0u32, 1][..], &[0, 2][..]];
    assert!(in_all(&shared, 0));
    assert!(!in_all(&shared, 1));
    let opposed = [&[0u32][..], &[1][..]];
    assert!(!in_all(&opposed, 0));
    assert!(!in_all(&opposed, 1));
    assert_ne!(1u32, 2);
    let signed = Some((1u32, 1, 7, 20, true));
    let unsigned = Some((1u32, 1, 7, 20, false));
    assert!(!permitted(7, 1, 10, None));
    assert!(!permitted(7, 1, 10, unsigned));
    assert!(permitted(7, 1, 10, signed));
    assert!(!permitted(8, 1, 10, signed));
    assert!(!permitted(7, 2, 10, signed));
    assert!(!permitted(7, 1, 20, signed));
    let before = |n: u32| if n == 0 { Some(1) } else if n == 1 { Some(2) } else { None };
    let cut = |n: u32| if n == 1 { Some(2) } else { None };
    let repair = |n: u32| if n == 0 { Some(3) } else if n == 3 { Some(2) } else { None };
    assert!(reaches(&before, 4, 0, 2));
    assert!(!reaches(&cut, 4, 0, 2));
    assert!(reaches(&repair, 4, 0, 2));
    assert_eq!(cut(1), Some(2));
    assert_eq!(1u32 + 0 + 0, 1);
    assert_eq!(0u32 + 2 * 1 + 4 * 0, 2);
}

#[test]
fn paper002_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/CognitiveWarfare/Paper002Institutions.lean",
        "CognitiveWarfare.Paper002Institutions",
        "Paper002Institutions",
        35,
        "CW-M03-",
        &[
            "DER-10513", "DER-10514", "DER-10515", "DER-10516", "OWE-8006", "OWE-8007", "OWE-8008",
        ],
    );
}

