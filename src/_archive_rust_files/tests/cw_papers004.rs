//! Independent checks for the papers 004-008 node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M05 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

fn idx3(l: bool, c: bool, r: bool) -> u32 {
    (if l { 4 } else { 0 }) + (if c { 2 } else { 0 }) + (if r { 1 } else { 0 })
}

fn on(rule: u32, l: bool, c: bool, r: bool) -> bool {
    (rule / (1u32 << idx3(l, c, r))) % 2 == 1
}

fn step4(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> (bool, bool, bool, bool) {
    (
        on(rule, a, b, c),
        on(rule, b, c, d),
        on(rule, c, d, e),
        on(rule, d, e, f),
    )
}

fn step2(rule: u32, a: bool, b: bool, c: bool, d: bool) -> (bool, bool) {
    (on(rule, a, b, c), on(rule, b, c, d))
}

fn evolve(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> (bool, bool) {
    let (w, x, y, z) = step4(rule, a, b, c, d, e, f);
    step2(rule, w, x, y, z)
}

fn fut_or(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> bool {
    let (x, y) = evolve(rule, a, b, c, d, e, f);
    x || y
}

fn pop3(a: bool, b: bool, c: bool) -> u32 {
    u32::from(a) + u32::from(b) + u32::from(c)
}

fn connected(a: bool, b: bool, c: bool) -> bool {
    pop3(a, b, c) >= 2
}

fn edge01(a: bool) -> bool {
    a
}

fn par3(a: bool, b: bool, c: bool) -> u32 {
    pop3(a, b, c) % 2
}

fn reachable(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> bool {
    (a == d && b == e && c == f)
        || (a == d && b == f && c == e)
        || (a == f && b == e && c == d)
        || (a == e && b == d && c == f)
        || (a == e && b == f && c == d)
        || (a == f && b == d && c == e)
}

fn sym_pop(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> u32 {
    pop3(a != d, b != e, c != f)
}

fn signed(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> i32 {
    pop3(d, e, f) as i32 - pop3(a, b, c) as i32
}

fn bits6(i: u32) -> (bool, bool, bool, bool, bool, bool) {
    (
        i & 1 != 0,
        i & 2 != 0,
        i & 4 != 0,
        i & 8 != 0,
        i & 16 != 0,
        i & 32 != 0,
    )
}

#[test]
fn papers004_fixtures_recompute() {
    assert_eq!(80 + 20, 100);
    assert_eq!(120 + -20, 100);
    assert_eq!(80 + 20, 120 + -20);
    assert!(0 <= 80 && 0 <= 20);
    assert!(!(0 <= 120 && 0 <= -20));

    assert_eq!(
        (false || false, false || true, false || false),
        (false || false, true || false, false || false)
    );
    assert!(fut_or(30, false, false, false, true, false, false));
    assert!(!fut_or(30, false, false, true, false, false, false));
    assert_eq!(
        (false || false, false || true, false || true),
        (false || false, true || false, true || false)
    );
    assert!(fut_or(110, false, false, false, true, false, true));
    assert!(!fut_or(110, false, false, true, false, true, false));

    for i in 0..64u32 {
        let (a, b, c, d, e, f) = bits6(i);
        assert_eq!(evolve(90, a, b, c, d, e, f).0, on(90, a, c, e));
        assert_eq!(!evolve(90, a, b, c, d, e, f).0, on(165, !a, !c, !e));
        assert_eq!(reachable(a, b, c, d, e, f), pop3(a, b, c) == pop3(d, e, f));
        if (a, b, c) != (d, e, f) {
            let s = sym_pop(a, b, c, d, e, f);
            assert!(s == 1 || s == 2 || s == 3);
        }
        assert_eq!(signed(a, b, c, d, e, f).rem_euclid(2), (sym_pop(a, b, c, d, e, f) as i32).rem_euclid(2));
        if pop3(a, b, c) == pop3(d, e, f) {
            assert_eq!(connected(a, b, c), connected(d, e, f));
            assert_eq!(par3(a, b, c), par3(d, e, f));
        }
    }

    assert_eq!(2 * 2 * 2, 8);
    assert_eq!(pop3(false, false, false), 0);
    assert_eq!(pop3(true, false, false), 1);
    assert_eq!(pop3(true, true, false), 2);
    assert_eq!(pop3(true, true, true), 3);
    for i in 0..8u32 {
        let (a, b, c, _, _, _) = bits6(i);
        assert!(pop3(a, b, c) <= 3);
    }
    assert_eq!(connected(false, false, false), connected(true, false, false));
    assert_ne!(pop3(false, false, false), pop3(true, false, false));
    assert_eq!(pop3(true, false, false), pop3(false, true, false));
    assert_ne!(edge01(true), edge01(false));
    assert_eq!(edge01(true), edge01(true));
    assert_ne!(pop3(true, false, false), pop3(true, true, false));
    assert_eq!(par3(false, false, false), par3(true, true, false));
    assert_ne!(pop3(false, false, false), pop3(true, true, false));

    let mut seen = [false; 8];
    let mut stack = vec![0u32];
    seen[0] = true;
    while let Some(i) = stack.pop() {
        let (a, b, c, _, _, _) = bits6(i);
        for j in 0..8u32 {
            if seen[j as usize] {
                continue;
            }
            let (d, e, f, _, _, _) = bits6(j);
            if pop3(a, b, c) == pop3(d, e, f) || edge01(a) == edge01(d) {
                seen[j as usize] = true;
                stack.push(j);
            }
        }
    }
    assert!(seen.iter().all(|flag| *flag));

    assert_eq!(sym_pop(false, false, false, true, false, false), 1);
    assert_eq!(sym_pop(false, false, false, true, true, false), 2);
    assert_eq!(sym_pop(false, false, false, true, true, true), 3);
    assert_eq!(
        sym_pop(false, false, false, true, false, false),
        sym_pop(true, true, true, true, true, false)
    );
    assert_eq!(signed(false, false, false, true, false, false), 1);
    assert_eq!(signed(true, true, true, true, true, false), -1);
}

#[test]
fn papers004_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/CognitiveWarfare/Papers004to008.lean",
        "CognitiveWarfare.Papers004to008",
        "Papers004to008",
        34,
        "CW-M05-",
        &[
            "DER-10521", "DER-10522", "DER-10523", "DER-10524", "OWE-8012", "OWE-8013", "OWE-8014",
        ],
    );
}

