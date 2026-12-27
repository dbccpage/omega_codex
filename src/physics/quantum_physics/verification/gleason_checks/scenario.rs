//! Finite measurement scenarios: a list of rays and a list of 3-frames among them.
//!
//! AuthorityEffect: None. Mirrors `FiniteFrameScenario` in
//! `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`.

use crate::exact::{q0, q1, Q};
use crate::gauss::{is_frame, GVec};
use crate::rays::*;
use crate::{ensure, Check};
use num_traits::Signed;
use std::collections::{HashMap, HashSet};

/// A ray function on Q(i)^3.
pub type RayFn<'a> = &'a dyn Fn(&GVec) -> Q;

/// A finite measurement scenario.
#[derive(Clone, Debug)]
pub struct FiniteFrameScenario {
    pub name: String,
    pub rays: Vec<GVec>,
    pub frames: Vec<[GVec; 3]>,
}

impl FiniteFrameScenario {
    /// A scenario whose rays are nonzero and whose frames are orthogonal 3-frames among its rays.
    pub fn new(name: &str, rays: Vec<GVec>, frames: Vec<[GVec; 3]>) -> Check<Self> {
        let s = FiniteFrameScenario { name: name.to_string(), rays, frames };
        let ray_set: HashSet<&GVec> = s.rays.iter().collect();
        for v in &s.rays {
            ensure!(v.is_non_zero(), "Scenario {} contains zero ray", s.name);
        }
        for [u, v, w] in &s.frames {
            ensure!(
                ray_set.contains(u) && ray_set.contains(v) && ray_set.contains(w),
                "Scenario {} frame vector not in rays",
                s.name
            );
            ensure!(is_frame(u, v, w), "Scenario {} contains invalid 3-frame", s.name);
        }
        Ok(s)
    }
}

/// `f` sums to 1 on every frame of the scenario.
pub fn is_scenario_valuation(s: &FiniteFrameScenario, f: RayFn) -> bool {
    s.frames.iter().all(|[u, v, w]| f(u) + f(v) + f(w) == q1())
}

/// A valuation that is nonnegative on every ray.
pub fn is_nonneg_scenario_valuation(s: &FiniteFrameScenario, f: RayFn) -> bool {
    is_scenario_valuation(s, f) && s.rays.iter().all(|v| !f(v).is_negative())
}

/// A valuation that takes only the values 0 and 1.
pub fn is_zero_one_scenario_valuation(s: &FiniteFrameScenario, f: RayFn) -> bool {
    is_scenario_valuation(s, f)
        && s.rays.iter().all(|v| {
            let x = f(v);
            x == q0() || x == q1()
        })
}

/// `indicatorXAxisVal`: 1 on nonzero multiples of `e1`, else 0.
pub fn indicator_x_axis_val(v: &GVec) -> Q {
    if !v.x.is_zero() && v.y.is_zero() && v.z.is_zero() {
        q1()
    } else {
        q0()
    }
}

/// `tomoPositiveXAnchorVal`: 1 on the five positive-x anchors, 0 elsewhere.
pub fn tomo_positive_x_anchor_val(v: &GVec) -> Q {
    if [tomo_e1(), tomo_e12(), tomo_e12i(), tomo_e13(), tomo_e13i()].contains(v) {
        q1()
    } else {
        q0()
    }
}

/// `nineAnchorSingleFrameScenario`: the 9 anchors and the single frame `(e1, e2, e3)`.
pub fn nine_anchor_single_frame_scenario() -> Check<FiniteFrameScenario> {
    FiniteFrameScenario::new(
        "nineAnchorSingleFrameScenario",
        nine_anchor_list(),
        vec![[tomo_e1(), tomo_e2(), tomo_e3()]],
    )
}

/// `fifteenAnchorBisectorScenario`: the 15 anchor-bisector rays and their 7 frames.
pub fn fifteen_anchor_bisector_scenario() -> Check<FiniteFrameScenario> {
    FiniteFrameScenario::new(
        "fifteenAnchorBisectorScenario",
        fifteen_rays(),
        vec![
            [tomo_e1(), tomo_e2(), tomo_e3()],
            [tomo_e3(), tomo_e12(), partner_e12_minus()],
            [tomo_e3(), tomo_e12i(), partner_e12i_minus()],
            [tomo_e2(), tomo_e13(), partner_e13_minus()],
            [tomo_e2(), tomo_e13i(), partner_e13i_minus()],
            [tomo_e1(), tomo_e23(), partner_e23_minus()],
            [tomo_e1(), tomo_e23i(), partner_e23i_minus()],
        ],
    )
}

/// The exact number of {0, 1} valuations of a scenario, by backtracking over the rays in
/// decreasing order of frame degree.
pub fn count_zero_one_scenario_valuations(s: &FiniteFrameScenario) -> u64 {
    let idx: HashMap<&GVec, usize> = s.rays.iter().enumerate().map(|(i, v)| (v, i)).collect();
    let n = s.rays.len();
    let mut adj: Vec<Vec<[usize; 3]>> = vec![Vec::new(); n];
    for [u, v, w] in &s.frames {
        let tr = [idx[u], idx[v], idx[w]];
        for &r in &tr {
            adj[r].push(tr);
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|a, b| adj[*b].len().cmp(&adj[*a].len()));
    let mut assignment: Vec<Option<u8>> = vec![None; n];

    fn consistent(var: usize, adj: &[Vec<[usize; 3]>], a: &[Option<u8>]) -> bool {
        for &[i, j, k] in &adj[var] {
            let s = a[i].unwrap_or(0) + a[j].unwrap_or(0) + a[k].unwrap_or(0);
            if s > 1 {
                return false;
            }
            if a[i].is_some() && a[j].is_some() && a[k].is_some() && s != 1 {
                return false;
            }
        }
        true
    }

    fn backtrack(pos: usize, order: &[usize], adj: &[Vec<[usize; 3]>], a: &mut Vec<Option<u8>>) -> u64 {
        if pos == order.len() {
            return 1;
        }
        let var = order[pos];
        let mut total = 0;
        for val in [0u8, 1u8] {
            a[var] = Some(val);
            if consistent(var, adj, a) {
                total += backtrack(pos + 1, order, adj, a);
            }
        }
        a[var] = None;
        total
    }

    backtrack(0, &order, &adj, &mut assignment)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::padic::exotic_qi3;

    #[test]
    fn small_scenarios_and_their_binary_valuations() {
        let s9 = nine_anchor_single_frame_scenario().unwrap();
        let s15 = fifteen_anchor_bisector_scenario().unwrap();
        assert!(is_zero_one_scenario_valuation(&s9, &indicator_x_axis_val));
        assert!(is_zero_one_scenario_valuation(&s15, &tomo_positive_x_anchor_val));
        assert!(!is_zero_one_scenario_valuation(&s15, &indicator_x_axis_val));
        assert!(is_nonneg_scenario_valuation(&s15, &exotic_qi3));
        assert_eq!(count_zero_one_scenario_valuations(&s9), 192);
        assert_eq!(count_zero_one_scenario_valuations(&s15), 48);
    }

    #[test]
    fn invalid_scenarios_are_refused() {
        assert!(FiniteFrameScenario::new("z", vec![GVec::ints(0, 0, 0)], vec![]).is_err());
        let bad = FiniteFrameScenario::new(
            "b",
            vec![tomo_e1(), tomo_e12(), tomo_e3()],
            vec![[tomo_e1(), tomo_e12(), tomo_e3()]],
        );
        assert!(bad.is_err());
        let missing = FiniteFrameScenario::new("m", vec![tomo_e1()], vec![[tomo_e1(), tomo_e2(), tomo_e3()]]);
        assert!(missing.is_err());
    }
}
