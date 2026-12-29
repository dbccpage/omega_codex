//! Bounded integer witnesses for seed twentythird.
//!
//! Ordered-pair `Phi_1` is the shift sum on the complete directed window.
//! On `triOpposite` that minimum is 2. The unit 3-cycle with claims `(1, -1, 0)`
//! has holonomy 0, so its `cycle_unit_minimum` value is 0.
//! `a b; arb arb` costs 4. `a b; arb bsa` has least shift 0, so its result costs 2.
//! The search is a finite box. It is not the Lean proof.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
    R,
    S,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Atom {
    q: Rel,
    x: u32,
    y: u32,
}

fn r(x: u32, y: u32) -> Atom {
    Atom { q: Rel::R, x, y }
}

fn s(x: u32, y: u32) -> Atom {
    Atom { q: Rel::S, x, y }
}

fn excess(atoms: &[Atom], x: u32, y: u32) -> i64 {
    let rr = atoms.iter().filter(|a| a.q == Rel::R && a.x == x && a.y == y).count() as i64;
    let ss = atoms.iter().filter(|a| a.q == Rel::S && a.x == x && a.y == y).count() as i64;
    rr - ss
}

/// `|e(x, y) + g(x) − g(y)|` summed over `x, y < n`, loops included.
fn shift_sum(n: u32, atoms: &[Atom], g: &[i64]) -> u64 {
    let mut total = 0u64;
    for x in 0..n {
        for y in 0..n {
            let d = excess(atoms, x, y) + g[x as usize] - g[y as usize];
            total += d.unsigned_abs();
        }
    }
    total
}

fn residual_two(atoms: &[Atom]) -> u64 {
    excess(atoms, 0, 0).unsigned_abs()
        + excess(atoms, 1, 1).unsigned_abs()
        + (excess(atoms, 0, 1) + excess(atoms, 1, 0)).unsigned_abs()
}

fn residual_three(atoms: &[Atom]) -> u64 {
    excess(atoms, 0, 0).unsigned_abs()
        + excess(atoms, 1, 1).unsigned_abs()
        + excess(atoms, 2, 2).unsigned_abs()
        + (excess(atoms, 0, 1) + excess(atoms, 1, 0)).unsigned_abs()
        + (excess(atoms, 1, 2) + excess(atoms, 2, 1)).unsigned_abs()
        + (excess(atoms, 0, 2) + excess(atoms, 2, 0)).unsigned_abs()
}

/// Least shift sum with `g(0) = 0` and every other value in `-bound..=bound`.
fn least_shift_in_box(n: u32, atoms: &[Atom], bound: i64) -> u64 {
    let mut best = u64::MAX;
    match n {
        2 => {
            for g1 in -bound..=bound {
                best = best.min(shift_sum(2, atoms, &[0, g1]));
            }
        }
        3 => {
            for g1 in -bound..=bound {
                for g2 in -bound..=bound {
                    best = best.min(shift_sum(3, atoms, &[0, g1, g2]));
                }
            }
        }
        _ => panic!("box search is written for two or three terms"),
    }
    best
}

fn tri_claims(e: u32) -> i64 {
    if e == 0 {
        1
    } else if e == 1 {
        -1
    } else {
        0
    }
}

fn cycle_cobd(u: &[i64], e: u32) -> i64 {
    u[((e + 1) % 3) as usize] - u[(e % 3) as usize]
}

fn cycle_cost(u: &[i64]) -> u64 {
    (0..3u32).map(|e| (tri_claims(e) - cycle_cobd(u, e)).unsigned_abs()).sum()
}

fn count_atom(a: Atom, xs: &[Atom]) -> usize {
    xs.iter().filter(|b| **b == a).count()
}

fn same_atoms(xs: &[Atom], ys: &[Atom]) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut seen = xs.to_vec();
    for a in ys {
        if !seen.contains(a) {
            seen.push(*a);
        }
    }
    seen.into_iter().all(|a| count_atom(a, xs) == count_atom(a, ys))
}

/// Drop block comments and `--` tails so a prose ban on `sorry` is not a proof hole.
fn code_without_comments(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '-' && chars.peek() == Some(&'-') {
            chars.next();
            for d in chars.by_ref() {
                if d == '\n' {
                    out.push('\n');
                    break;
                }
            }
        } else if c == '/' && chars.peek() == Some(&'-') {
            chars.next();
            let mut depth = 1;
            while depth > 0 {
                match chars.next() {
                    Some('/') if chars.peek() == Some(&'-') => {
                        chars.next();
                        depth += 1;
                    }
                    Some('-') if chars.peek() == Some(&'/') => {
                        chars.next();
                        depth -= 1;
                    }
                    Some(_) => {}
                    None => break,
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[test]
fn module_names_map_and_the_two_phi1_readings() {
    let path = codex_check_common::repo_path("fm/lean/WitnessedDifference/H3SeedTwentythird.lean");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let text = text.replace("\r\n", "\n");
    for needle in [
        "e38945d146faaa2c60dcae96cb6b6c6c5123bf38",
        "lean4_core/Twentythird/Map.lean",
        "paper/twentythird/paper.md",
        "def phi1Ordered",
        "def triOpposite",
        "def triCycleClaims",
        "structure St7",
        "def ReadBack3",
        "def arbTwice",
        "def raisedPair",
        "theorem phi1Ordered_eq_shiftSum",
        "theorem shiftSum_three_ge_residual",
        "theorem cost_eq_n_plus_ordered_phi1",
        "theorem ordered_phi1_ne_cycle_phi1",
        "theorem seventh_pair_apart",
        "theorem seventh_pair_merge",
        "theorem twentysecond_pair_apart",
        "theorem ninth_pair_apart",
        "theorem first_pair_states",
        "theorem first_pair_apart",
        "theorem first_pair_merge",
        "theorem carried_additions_merge3",
        "theorem ReadBack3.functional",
        "theorem ReadBack3.congr",
        "theorem readBack3_raisedPair",
        "theorem readBack3_some_of_cost_le_three",
        "theorem cost3_arbTwice",
        "theorem readBack3_none",
        "theorem readBack3_arb",
        "theorem ofR_same_iff",
        "theorem ofR_sameW_iff",
    ] {
        assert!(text.contains(needle), "missing {needle}");
    }
    let body = code_without_comments(&text);
    assert!(!body.contains("sorry"), "sorry is not a proof");
    assert!(!body.contains("admit"), "admit is not a proof");
    assert!(!text.contains("import Mathlib"));
    let der97 = codex_check_common::repo_path("fm/lean/WitnessedDifference/GaugeCostDistance.lean");
    let host = std::fs::read_to_string(&der97).unwrap_or_else(|e| panic!("{}: {e}", der97.display()));
    assert!(!host.contains("Twentythird/Map.lean"), "DER-97 does not name Map.lean");
    assert!(host.contains("no equality with"), "DER-97 records that Phi_1 is unstated");
    assert!(host.contains("Phi_1"));
}

#[test]
fn ordered_window_cost_and_cycle_holonomy_differ_on_the_triangle() {
    let tri = [r(0, 1), s(1, 2)];
    assert_eq!(excess(&tri, 0, 1), 1);
    assert_eq!(excess(&tri, 1, 2), -1);
    assert_eq!(excess(&tri, 1, 0), 0);
    assert_eq!(excess(&tri, 2, 1), 0);
    assert_eq!(residual_three(&tri), 2);
    assert_eq!(shift_sum(3, &tri, &[0, 0, 0]), 2);
    let least = least_shift_in_box(3, &tri, 3);
    assert_eq!(least, 2);
    for g1 in -3..=3 {
        for g2 in -3..=3 {
            assert!(residual_three(&tri) <= shift_sum(3, &tri, &[0, g1, g2]));
        }
    }
    let holonomy: i64 = (0..3).map(tri_claims).sum();
    assert_eq!(holonomy, 0);
    assert_eq!(cycle_cost(&[0, 1, 0]), 0);
    assert_ne!(shift_sum(3, &tri, &[0, 0, 0]), cycle_cost(&[0, 1, 0]));
}

#[test]
fn map_back_costs_four_two_and_three() {
    let twice = [r(0, 1), r(0, 1)];
    let bra = [r(0, 1), r(1, 0)];
    let raised = [r(0, 1), s(1, 0)];
    let once = [r(0, 1)];
    assert_eq!(residual_two(&twice), 2);
    assert_eq!(least_shift_in_box(2, &twice, 4), 2);
    assert_eq!(2 + least_shift_in_box(2, &twice, 4), 4);
    assert_eq!(residual_two(&bra), 2);
    assert_eq!(2 + least_shift_in_box(2, &bra, 4), 4);
    assert_eq!(least_shift_in_box(2, &raised, 4), 0);
    assert_eq!(2 + least_shift_in_box(2, &raised, 4), 2);
    // |e + g(x) - g(y)|. e(0,1)=1 and e(1,0)=-1, so g(1) - g(0) = 1 cancels both.
    assert_eq!(shift_sum(2, &raised, &[0, 1]), 0);
    assert_eq!(residual_two(&once), 1);
    assert_eq!(2 + least_shift_in_box(2, &once, 4), 3);
    for f0 in 0..4 {
        for f1 in 0..4 {
            let image = [r(f0, f1), r(f0, f1)];
            assert!(!same_atoms(&image, &bra));
        }
    }
    assert_ne!((0u32, 1u32), (1, 0));
}
