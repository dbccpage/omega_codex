//! Star-shaped swap-loop contraction, the winding of the square loop around its
//! removed center, and the six axis orders through the unit 3-cube.
//!
//! Port of `code/python/src/wdp/swap_coherence.py` (reconstructed from the Python).
//!
//! Changes from the Python:
//! - `contract_swap_loop` refuses `BUDGET_EXHAUSTED` when the loop has not reached the
//!   center within max distance + 5 steps; Python returned the partial history.
//! - `punctured_square_obstruction` returned a literal winding number 1 and summed the
//!   literal list [1, 1, -1, -1]. This port computes the winding number of the corner
//!   loop around the center (exact quadrant counting) and the sum of the loop's edge
//!   displacements.
//! - `guarded_3cube_paths` returned a literal `face_boundary_d2_d1_zero = True`; that
//!   field is dropped (see `cochains::check_nilpotence_d2_d1` for a computed check).
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use num_traits::{Signed, Zero};

use super::core_types::{invalid, rat, rint, Outcome, Rat, RefusalCode, Refused};

/// A guarded swap system with a designated center schedule. `adj_swap` is part of the
/// declared system; no function here calls it.
pub struct StarShapedSwapSystem<S> {
    pub center: S,
    pub legal_pred: Box<dyn Fn(&S) -> bool>,
    pub adj_swap: Box<dyn Fn(&S, i64) -> S>,
    pub inv_dist: Box<dyn Fn(&S) -> u64>,
    pub step_to_center: Box<dyn Fn(&S) -> S>,
}

/// Moves every non-center schedule of the loop one `step_to_center` at a time and
/// returns each stage. Refuses an illegal schedule (`INVALID_INPUT`) and a loop not
/// contracted within max `inv_dist` + 5 steps (`BUDGET_EXHAUSTED`).
pub fn contract_swap_loop<S: Clone + PartialEq>(
    system: &StarShapedSwapSystem<S>,
    loop_: &[S],
) -> Outcome<Vec<Vec<S>>> {
    if loop_.iter().any(|s| !(system.legal_pred)(s)) {
        return Err(invalid("Illegal schedule in loop"));
    }
    let mut current: Vec<S> = loop_.to_vec();
    let mut history = vec![current.clone()];
    let max_dist = loop_.iter().map(|s| (system.inv_dist)(s)).max().unwrap_or(0);
    for _ in 0..max_dist.saturating_add(5) {
        if current.iter().all(|s| *s == system.center) {
            break;
        }
        current = current
            .iter()
            .map(|s| {
                if *s != system.center {
                    (system.step_to_center)(s)
                } else {
                    s.clone()
                }
            })
            .collect();
        history.push(current.clone());
    }
    if !current.iter().all(|s| *s == system.center) {
        return Err(Refused::new(
            RefusalCode::BudgetExhausted,
            "Loop not contracted to the center within the step budget",
        ));
    }
    Ok(history)
}

fn quadrant(p: &(Rat, Rat), c: &(Rat, Rat)) -> Outcome<i64> {
    let (dx, dy) = (&p.0 - &c.0, &p.1 - &c.1);
    if dx.is_zero() && dy.is_zero() {
        return Err(invalid("Loop passes through the center"));
    }
    // Half-open quadrants by angle: [0, 90), [90, 180), [180, 270), [270, 360).
    Ok(if dx.is_positive() && !dy.is_negative() {
        0
    } else if !dx.is_positive() && dy.is_positive() {
        1
    } else if dx.is_negative() && !dy.is_positive() {
        2
    } else {
        3
    })
}

/// Winding number of the closed polygon `loop_` around `center` (vertices in order,
/// last joined to first), by summing signed quadrant changes. Refuses a vertex at
/// the center and an edge passing through it.
pub fn winding_number(loop_: &[(Rat, Rat)], center: &(Rat, Rat)) -> Outcome<i64> {
    let n = loop_.len();
    let mut quarter_turns = 0i64;
    for i in 0..n {
        let (p, q) = (&loop_[i], &loop_[(i + 1) % n]);
        let (qa, qb) = (quadrant(p, center)?, quadrant(q, center)?);
        let mut d = (qb - qa).rem_euclid(4);
        if d == 3 {
            d = -1;
        }
        if d == 2 {
            // Opposite quadrants: the sign of the cross product decides the direction.
            let cross = (&p.0 - &center.0) * (&q.1 - &center.1) - (&p.1 - &center.1) * (&q.0 - &center.0);
            if cross.is_zero() {
                return Err(invalid("Loop edge passes through the center"));
            }
            d = if cross.is_positive() { 2 } else { -2 };
        }
        quarter_turns += d;
    }
    Ok(quarter_turns / 4)
}

/// Result of [`punctured_square_obstruction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PuncturedSquare {
    pub loop_edges: Vec<((i64, i64), (i64, i64))>,
    pub displacement_sum: (i64, i64),
    pub winding_number_around_center: i64,
    pub is_punctured_obstructed: bool,
}

/// The loop (0,0) -> (1,0) -> (1,1) -> (0,1) -> (0,0): its edge displacements sum to
/// (0, 0), and its winding number around the removed center (1/2, 1/2) is computed.
/// A nonzero winding number means the loop is not null-homotopic in the square minus
/// its center; that implication is the standard homotopy invariance, not checked here.
pub fn punctured_square_obstruction() -> Outcome<PuncturedSquare> {
    let corners = [(0i64, 0i64), (1, 0), (1, 1), (0, 1)];
    let loop_edges: Vec<_> = (0..4).map(|i| (corners[i], corners[(i + 1) % 4])).collect();
    let displacement_sum = loop_edges.iter().fold((0i64, 0i64), |acc, (a, b)| {
        (acc.0 + b.0 - a.0, acc.1 + b.1 - a.1)
    });
    let pts: Vec<(Rat, Rat)> = corners.iter().map(|&(x, y)| (rint(x), rint(y))).collect();
    let w = winding_number(&pts, &(rat(1, 2), rat(1, 2)))?;
    Ok(PuncturedSquare {
        loop_edges,
        displacement_sum,
        winding_number_around_center: w,
        is_punctured_obstructed: w != 0,
    })
}

/// Result of [`guarded_3cube_paths`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CubePaths {
    pub paths: BTreeMap<String, (i64, i64, i64)>,
    pub all_paths_commute: bool,
    pub terminal_state: Option<(i64, i64, i64)>,
}

/// Applies the unit increments X, Y, Z from (0,0,0) in all six orders and compares the
/// end states.
pub fn guarded_3cube_paths() -> CubePaths {
    let step = |s: (i64, i64, i64), axis: char| match axis {
        'X' => (s.0 + 1, s.1, s.2),
        'Y' => (s.0, s.1 + 1, s.2),
        _ => (s.0, s.1, s.2 + 1),
    };
    let mut paths = BTreeMap::new();
    for order in ["XYZ", "XZY", "YXZ", "YZX", "ZXY", "ZYX"] {
        let end = order.chars().fold((0, 0, 0), step);
        paths.insert(order.to_owned(), end);
    }
    let ends: BTreeSet<_> = paths.values().copied().collect();
    CubePaths {
        all_paths_commute: ends.len() == 1,
        terminal_state: if ends.len() == 1 { ends.into_iter().next() } else { None },
        paths,
    }
}
