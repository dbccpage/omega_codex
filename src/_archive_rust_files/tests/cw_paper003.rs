//! Independent checks for the paper 003 Bell node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M04 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

fn bxor(a: bool, b: bool) -> bool {
    if !a {
        b
    } else if !b {
        true
    } else {
        false
    }
}

fn xor3(a: bool, b: bool, c: bool) -> bool {
    bxor(bxor(a, b), c)
}

fn quad_xor(x1: bool, y1: bool, x2: bool, y2: bool, x3: bool, y3: bool) -> bool {
    bxor(
        bxor(
            bxor(xor3(x1, y2, y3), xor3(y1, x2, y3)),
            xor3(y1, y2, x3),
        ),
        xor3(x1, x2, x3),
    )
}

fn hit(actual: bool, want: bool) -> u32 {
    if actual == want { 1 } else { 0 }
}

fn ghz_hits(x1: bool, y1: bool, x2: bool, y2: bool, x3: bool, y3: bool) -> u32 {
    hit(xor3(x1, y2, y3), false)
        + hit(xor3(y1, x2, y3), false)
        + hit(xor3(y1, y2, x3), false)
        + hit(xor3(x1, x2, x3), true)
}

fn d(a: bool, b: bool) -> u32 {
    if a == b { 0 } else { 1 }
}

fn cleared(k: u32) -> u32 {
    (3 * k - 4) * (k + 1) + 3
}

fn poly_num(k: u32) -> u32 {
    3 * k * k - k - 1
}

#[test]
fn paper003_fixtures_recompute() {
    let bits = [false, true];
    for &x1 in &bits {
        for &y1 in &bits {
            for &x2 in &bits {
                for &y2 in &bits {
                    for &x3 in &bits {
                        for &y3 in &bits {
                            assert!(!quad_xor(x1, y1, x2, y2, x3, y3));
                            assert!(ghz_hits(x1, y1, x2, y2, x3, y3) <= 3);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(ghz_hits(false, false, false, false, false, false), 3);
    assert!(!xor3(false, false, false));
    for &t0 in &bits {
        for &t1 in &bits {
            for &t2 in &bits {
                for &t3 in &bits {
                    for &t4 in &bits {
                        let c5 = d(t0, t1) + d(t1, t2) + d(t2, t3) + d(t3, t4) + d(t4, t0);
                        assert_eq!(c5 % 2, 0);
                        assert!(c5 <= 4);
                    }
                }
            }
        }
    }
    assert_eq!(d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, false), 4);
    assert_eq!(d(false, true) + d(true, false) + d(false, true) + d(true, false), 4);
    assert_eq!(
        d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, true) + d(true, false),
        6
    );
    for &t0 in &bits {
        for &t1 in &bits {
            for &t2 in &bits {
                for &t3 in &bits {
                    for &t4 in &bits {
                        for &t5 in &bits {
                            for &t6 in &bits {
                                let c7 = d(t0, t1) + d(t1, t2) + d(t2, t3) + d(t3, t4) + d(t4, t5) + d(t5, t6) + d(t6, t0);
                                assert_eq!(c7 % 2, 0);
                                assert!(c7 <= 6);
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, false),
        6
    );
    let nums = [9u32, 23, 43, 69, 101, 139];
    for (i, k) in (2u32..=7).enumerate() {
        assert_eq!(cleared(k), nums[i]);
        assert_eq!(poly_num(k), nums[i]);
    }
    assert_eq!(poly_num(2), 3 * 3);
    assert!(poly_num(2) * 4 < poly_num(3) * 3);
    assert!(poly_num(3) * 5 < poly_num(4) * 4);
    assert!(poly_num(4) * 6 < poly_num(5) * 5);
    assert!(poly_num(5) * 7 < poly_num(6) * 6);
    assert!(poly_num(6) * 8 < poly_num(7) * 7);
    assert_eq!(0u32, 0);
    assert_ne!(0u32, 1);
}

#[test]
fn paper003_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/Math/CognitiveWarfare/Paper003Bell.lean",
        "CognitiveWarfare.Paper003Bell",
        "Paper003Bell",
        27,
        "CW-M04-",
        &[
            "DER-10517", "DER-10518", "DER-10519", "DER-10520", "OWE-8009", "OWE-8010", "OWE-8011",
        ],
    );
}

