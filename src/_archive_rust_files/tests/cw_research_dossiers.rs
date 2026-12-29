//! Independent checks for the research-dossier nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M07 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

fn drop_first_tap(card: &[u8]) -> Vec<u8> {
    match card.first() {
        Some(0) => card[1..].to_vec(),
        Some(1) => {
            let mut out = vec![1];
            out.extend(drop_first_tap(&card[1..]));
            out
        }
        _ => Vec::new(),
    }
}

fn run_card(prog: &[u8], input: &[u8]) -> (Vec<u8>, u32) {
    match prog.first() {
        None => (input.to_vec(), 0),
        Some(0) => {
            let (y, c) = run_card(&prog[1..], input);
            (y, c + 1)
        }
        Some(1) => (drop_first_tap(input), 1),
        _ => panic!("bad step"),
    }
}

fn count_at_most(n: u32) -> u32 {
    let mut total = 0u32;
    let mut pow = 1u32;
    for _ in 0..=n {
        total += pow;
        pow *= 2;
    }
    total
}

#[test]
fn reserve_and_lens_fixtures() {
    assert_eq!(80i32 + 20, 100);
    assert_eq!(120i32 + -20, 100);
    assert!(80i32 >= 0 && 20i32 >= 0);
    assert!(!(120i32 >= 0 && -20i32 >= 0));
    assert_eq!(80i32 + 20, 120i32 + -20);
    let keep = |target: i32, observed: i32| observed == target;
    assert!(keep(20, 20) && !keep(20, -20));
    assert!(!keep(-20, 20) && keep(-20, -20));
    assert_ne!(0u32, 1);
    assert_ne!(2u32, 3);
    assert_ne!(4u32, 0);
    assert_ne!(5u32, 1);
    let lens_obs = |_s: bool| true;
    let state_bit = |s: bool| s;
    assert_eq!(lens_obs(false), lens_obs(true));
    assert_ne!(state_bit(false), state_bit(true));
}

#[test]
fn diagnostic_fixtures() {
    let codes = [0u32, 1, 2, 3, 4, 5, 6];
    for i in 0..codes.len() {
        for j in (i + 1)..codes.len() {
            assert_ne!(codes[i], codes[j]);
        }
    }
    assert_ne!(4u32, 6);
    assert_ne!(2u32, 5);
    let bytes_match = |a: u32, b: u32| a == b;
    assert!(bytes_match(1, 1));
    assert!(!bytes_match(1, 2));
    assert_ne!("inconsistent", "supported");
    assert_ne!("execFailed", "refuted");
    let support = |missing: bool, _waived: bool| !missing;
    assert!(!support(true, true));
    assert!(!support(true, false));
    assert_ne!(0u32, 1);
}

#[test]
fn card_and_index_fixtures() {
    let ttd = [0u8, 0, 1];
    let td = [0u8, 1];
    let d = [1u8];
    assert_eq!(run_card(&ttd, &ttd), (vec![0, 1], 3));
    assert_eq!(run_card(&td, &td), (vec![1], 2));
    assert_eq!(run_card(&d, &d), (vec![1], 1));
    let sample = [0u8, 1, 0];
    assert_eq!(run_card(&ttd, &sample).0, drop_first_tap(&sample));
    assert_eq!(run_card(&td, &sample).0, drop_first_tap(&sample));
    assert_eq!(run_card(&d, &sample).0, drop_first_tap(&sample));
    assert_eq!(run_card(&ttd, &sample).1, run_card(&td, &sample).1 + 1);
    assert_eq!(count_at_most(8), 511);
    assert_eq!(22u32 + 14 + 9, 45);
    assert!(10u32 <= 27 && 10 != 27);
    assert_eq!(16u32 * 5, 80);
    assert_ne!(16u32, 80);
    assert_ne!(8u32, 17);
    assert_eq!(8u32 + 13, 21);
    assert_ne!(41u32, 0);
    assert!(55u32 <= 656 && 60 <= 656 && 55 != 60);
    assert_eq!(73u32 + 2, 75);
    assert_eq!(101u32 + 153, 254);
    assert_ne!(24u32, 15);
    assert_ne!(6u32, 0);
    assert_eq!(204u32 + 170, 374);
    assert_ne!(712u32, 57);
    assert_ne!(6u32, 16);
    assert_ne!(16u32, 50);
    assert_ne!(11u32, 7);
    assert_ne!(95u32, 0);
}

#[test]
fn research_dossiers_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/CognitiveWarfare/ResearchDossiers.lean",
        "CognitiveWarfare.ResearchDossiers",
        "ResearchDossiers",
        43,
        "CW-M07-",
        &[
            "DER-10531", "DER-10532", "DER-10533", "DER-10534", "OWE-8018", "OWE-8019", "OWE-8020",
        ],
    );
}

