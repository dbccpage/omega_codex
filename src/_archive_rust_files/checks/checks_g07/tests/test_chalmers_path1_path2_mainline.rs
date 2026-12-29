//! Exact zero-float mainline integration replay for Chalmers Unification Paths 1 & 2:
//! - Path 1: `fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean` +
//!   `omega_general_relativity::{metric_hinge_transport, certified_dihedral}`.
//! - Path 2: `fm/lean/WitnessedDifference/ValidTimelikeJunction.lean` +
//!   exact `S_3` 1,296-regauging and `EncounterClocks` `(u, v)` replay.
//!
//! Holds on declared `terms` (`Terms`, `supplies_terms`, `holds_on`); does not assert
//! continuum GR or live trials.

use codex_check_common::repo_root;
use engine_number_theory::rational::{ri, rq, Rational};
use omega_general_relativity::certified_dihedral::{GeometryError, MetricHingeStar};
use omega_general_relativity::metric_hinge_transport::{
    plane_rotation_so4, so4_commutator, so4_trace, CoarseMetricArmView, HingePlane,
    MetricPlaneHingeTransport, MetricSimplexArmLoop, Orientation, PhaseMu4, So4, TimelikeArmLeg,
    TransportError,
};
use std::collections::BTreeMap;

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if block_depth > 0 {
            if ch == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
            } else if ch == '-' && next == Some('/') {
                block_depth -= 1;
                i += 2;
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if ch == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
        } else if ch == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(ch);
            i += 1;
        }
    }
    out
}

fn contains_lean_token(code: &str, token: &str) -> bool {
    let mut start = 0;
    while let Some(rel) = code[start..].find(token) {
        let idx = start + rel;
        let end = idx + token.len();
        let prev_ok = code[..idx]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'));
        let next_ok = code[end..]
            .chars()
            .next()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        if prev_ok && next_ok {
            return true;
        }
        start = idx + token.len().max(1);
    }
    false
}

fn verify_core_only_lean_file(rel_path: &str, required_tokens: &[&str]) {
    let root = repo_root();
    let full_path = root.join(rel_path);
    let raw = std::fs::read_to_string(&full_path)
        .unwrap_or_else(|e| panic!("failed to read {rel_path} at {}: {e}", full_path.display()));
    assert!(
        !raw.contains('\r'),
        "{rel_path} must use LF line endings without CR bytes"
    );
    let code = strip_lean_comments(&raw);
    assert!(
        !contains_lean_token(&code, "sorry"),
        "{rel_path} must contain zero sorry"
    );
    assert!(
        !contains_lean_token(&code, "admit"),
        "{rel_path} must contain zero admit"
    );
    assert!(
        !code.contains("sorryAx"),
        "{rel_path} must not reference sorryAx"
    );
    assert!(
        !code.contains("Classical.choice"),
        "{rel_path} must avoid Classical.choice"
    );
    assert!(
        !code.contains("Mathlib"),
        "{rel_path} must be Lean 4 core-only without Mathlib"
    );
    assert!(
        !code.contains("@[implemented_by") && !code.contains("@[extern"),
        "{rel_path} must not use @[implemented_by] or @[extern]"
    );
    assert!(
        !contains_lean_token(&code, "axiom"),
        "{rel_path} must declare zero custom axioms"
    );
    for token in required_tokens {
        assert!(
            contains_lean_token(&code, token),
            "{rel_path} missing expected declaration `{token}`"
        );
    }
}

#[test]
fn lean_mainline_modules_present_core_only_and_axiom_clean() {
    verify_core_only_lean_file(
        "fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean",
        &[
            "WitnessedDifference.FiniteHermitianization",
            "WitnessedDifference.CayleyMengerSchlafli",
            "WitnessedDifference.FiniteGravityObstructions",
            "WitnessedDifference.NonabelianCurvatureShadow",
            "HingePlane",
            "So4Q",
            "MetricHingeSector",
            "sectorsMetricCompatibleB",
            "MetricHingeStar",
            "ungluable_five_asymmetric_sectors_rejected",
            "MetricSimplexArmLoop",
            "eraseMetricHinges",
            "flatMetricLoop",
            "curvedMetricLoop",
            "metric_induced_loop_sep",
            "hostile_drop_pythagorean_normal_rotation",
            "hostile_drop_clock_phase_calibration",
            "hostile_drop_hinge_orientation_gluing",
            "So4Q.detector_invariance",
            "MetricSimplexArmLoop.legacy_regauge_escapes_validPyth",
            "CovariantMetricLoop",
            "CovariantMetricLoop.validPyth_regaugeCovariant",
            "CovariantMetricLoop.inducedPPlus_regaugeCovariant",
            "CovariantMetricLoop.ofBase_pPlus_eq",
        ],
    );
    verify_core_only_lean_file(
        "fm/lean/WitnessedDifference/ValidTimelikeJunction.lean",
        &[
            "Reasoning.EncounterClocks",
            "LorentzLeg",
            "LorentzLeg.validTimelike",
            "S3",
            "PhaseMu4",
            "TimelikeInterferometerPi",
            "ValidTimelikePi",
            "q_bag_bare",
            "piFlatD",
            "piFlatB",
            "piTidalD",
            "valid_timelike_junction_sep",
            "regauge_invariance_across_all_vertex_gauges",
            "encounter_clocks_uv_calibration_bridge",
        ],
    );
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum S3 {
    E,
    S01,
    S12,
    S02,
    C012,
    C021,
}

const ALL_S3: [S3; 6] = [S3::E, S3::S01, S3::S12, S3::S02, S3::C012, S3::C021];

fn eval_s3(g: S3, p: u8) -> u8 {
    match (g, p) {
        (S3::E, p) => p,
        (S3::S01, 0) => 1,
        (S3::S01, 1) => 0,
        (S3::S01, 2) => 2,
        (S3::S12, 0) => 0,
        (S3::S12, 1) => 2,
        (S3::S12, 2) => 1,
        (S3::S02, 0) => 2,
        (S3::S02, 1) => 1,
        (S3::S02, 2) => 0,
        (S3::C012, 0) => 1,
        (S3::C012, 1) => 2,
        (S3::C012, 2) => 0,
        (S3::C021, 0) => 2,
        (S3::C021, 1) => 0,
        (S3::C021, 2) => 1,
        _ => p,
    }
}

fn mul_s3(g: S3, h: S3) -> S3 {
    match (
        eval_s3(g, eval_s3(h, 0)),
        eval_s3(g, eval_s3(h, 1)),
        eval_s3(g, eval_s3(h, 2)),
    ) {
        (0, 1, 2) => S3::E,
        (1, 0, 2) => S3::S01,
        (0, 2, 1) => S3::S12,
        (2, 1, 0) => S3::S02,
        (1, 2, 0) => S3::C012,
        (2, 0, 1) => S3::C021,
        _ => S3::E,
    }
}

fn inv_s3(g: S3) -> S3 {
    match g {
        S3::C012 => S3::C021,
        S3::C021 => S3::C012,
        other => other,
    }
}

fn sign_s3(g: S3) -> bool {
    matches!(g, S3::S01 | S3::S12 | S3::S02)
}

fn fixed_points_s3(g: S3) -> usize {
    (0u8..3).filter(|&p| eval_s3(g, p) == p).count()
}

fn e0_overlap_s3(g: S3) -> i64 {
    if eval_s3(g, 0) == 0 {
        1
    } else {
        0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PiLoop {
    legs: [TimelikeArmLeg; 4],
    conn: [S3; 4],
    recomb: PhaseMu4,
    encounter_signals: (u64, u64),
}

impl PiLoop {
    fn closes(self) -> bool {
        self.legs[0].dt + self.legs[1].dt == self.legs[2].dt + self.legs[3].dt
            && self.legs[0].dx + self.legs[1].dx == self.legs[2].dx + self.legs[3].dx
    }

    fn proper_time_diff(self) -> i64 {
        (self.legs[0].dtau + self.legs[1].dtau) - (self.legs[2].dtau + self.legs[3].dtau)
    }

    fn arm_junction_uv(self) -> ((i64, i64), (i64, i64)) {
        let u_up = (self.legs[0].dt + self.legs[0].dx) * (self.legs[1].dt + self.legs[1].dx);
        let v_up = (self.legs[0].dt - self.legs[0].dx) * (self.legs[1].dt - self.legs[1].dx);
        let u_lo = (self.legs[2].dt + self.legs[2].dx) * (self.legs[3].dt + self.legs[3].dx);
        let v_lo = (self.legs[2].dt - self.legs[2].dx) * (self.legs[3].dt - self.legs[3].dx);
        ((u_up, v_up), (u_lo, v_lo))
    }

    fn q_bag_bare(self) -> ([(i64, i64, i64); 4], (u64, u64)) {
        let mut bag = self
            .legs
            .map(|l| (l.dt, l.dx.abs(), l.dtau));
        bag.sort_unstable();
        (bag, self.encounter_signals)
    }

    fn holonomy(self) -> S3 {
        mul_s3(
            self.conn[3],
            mul_s3(self.conn[2], mul_s3(self.conn[1], self.conn[0])),
        )
    }

    fn regauge(self, g: [S3; 4]) -> Self {
        Self {
            conn: [
                mul_s3(mul_s3(g[1], self.conn[0]), inv_s3(g[0])),
                mul_s3(mul_s3(g[2], self.conn[1]), inv_s3(g[1])),
                mul_s3(mul_s3(g[3], self.conn[2]), inv_s3(g[2])),
                mul_s3(mul_s3(g[0], self.conn[3]), inv_s3(g[3])),
            ],
            ..self
        }
    }

    fn p_plus_num4(self, base_qutrit: u8) -> i64 {
        let hol = self.holonomy();
        let overlap = if eval_s3(hol, base_qutrit) == base_qutrit {
            1
        } else {
            0
        };
        let phase_re = match self.recomb {
            PhaseMu4::One => 1,
            PhaseMu4::PosI | PhaseMu4::NegI => 0,
            PhaseMu4::NegOne => -1,
        };
        2 + 2 * phase_re * overlap
    }

    fn shadow_z2_p_plus_num4(self) -> i64 {
        let ov_shadow = if !sign_s3(self.holonomy()) { 1 } else { 0 };
        let phase_re = match self.recomb {
            PhaseMu4::One => 1,
            PhaseMu4::PosI | PhaseMu4::NegI => 0,
            PhaseMu4::NegOne => -1,
        };
        2 + 2 * phase_re * ov_shadow
    }
}

#[test]
fn path2_valid_timelike_junction_and_1296_regauging_replay() {
    let l_39p = TimelikeArmLeg::try_new(65, 39, 52).expect("65, 39, 52");
    let l_39m = TimelikeArmLeg::try_new(65, -39, 52).expect("65, -39, 52");
    let l_25m = TimelikeArmLeg::try_new(65, -25, 60).expect("65, -25, 60");
    let l_25p = TimelikeArmLeg::try_new(65, 25, 60).expect("65, 25, 60");

    let pi_flat_d = PiLoop {
        legs: [l_39p, l_39m, l_25m, l_25p],
        conn: [S3::S01, S3::S12, S3::S12, S3::S01],
        recomb: PhaseMu4::One,
        encounter_signals: (10, 10),
    };
    let pi_flat_b = PiLoop {
        legs: [l_39p, l_25m, l_39p, l_25m],
        conn: [S3::E, S3::E, S3::E, S3::E],
        recomb: PhaseMu4::One,
        encounter_signals: (10, 10),
    };
    let pi_tidal_d = PiLoop {
        legs: [l_39p, l_39m, l_25m, l_25p],
        conn: [S3::S12, S3::S01, S3::S12, S3::S01],
        recomb: PhaseMu4::One,
        encounter_signals: (10, 10),
    };

    assert!(pi_flat_d.closes());
    assert!(pi_flat_b.closes());
    assert!(pi_tidal_d.closes());
    assert_eq!(pi_flat_d.proper_time_diff(), -16);
    assert_eq!(pi_flat_b.proper_time_diff(), 0);
    assert_eq!(pi_tidal_d.proper_time_diff(), -16);
    assert_ne!(pi_flat_d.arm_junction_uv(), pi_flat_b.arm_junction_uv());

    // Exact q_bag_bare collision across all three ValidTimelikePi witnesses
    assert_eq!(pi_flat_d.q_bag_bare(), pi_flat_b.q_bag_bare());
    assert_eq!(pi_flat_d.q_bag_bare(), pi_tidal_d.q_bag_bare());

    assert_eq!(pi_flat_d.holonomy(), S3::E);
    assert_eq!(pi_flat_d.p_plus_num4(0), 4);
    assert_eq!(pi_tidal_d.holonomy(), S3::C021);
    assert_eq!(e0_overlap_s3(S3::C021), 0);
    assert_eq!(pi_tidal_d.p_plus_num4(0), 2);

    // Exhaustive 6^4 = 1,296 S_3 four-vertex regaugings
    let mut gauge_count = 0usize;
    for g0 in ALL_S3 {
        for g1 in ALL_S3 {
            for g2 in ALL_S3 {
                for g3 in ALL_S3 {
                    let g = [g0, g1, g2, g3];
                    let f_g = pi_flat_d.regauge(g);
                    let t_g = pi_tidal_d.regauge(g);
                    let q_g = eval_s3(g0, 0);
                    assert_eq!(f_g.holonomy(), S3::E);
                    assert_eq!(f_g.p_plus_num4(q_g), 4);
                    assert_ne!(t_g.holonomy(), S3::E);
                    assert!(!sign_s3(t_g.holonomy()));
                    assert_eq!(fixed_points_s3(t_g.holonomy()), 0);
                    assert_eq!(t_g.p_plus_num4(q_g), 2);
                    gauge_count += 1;
                }
            }
        }
    }
    assert_eq!(gauge_count, 1_296);

    // EncounterClocks (10, 10) u*v calibration bridge
    let home = [(5u64, 5u64), (5, 5)];
    let traveler = [(2u64, 8u64), (8, 2)];
    let sum_u_home: u64 = home.iter().map(|s| s.0).sum();
    let sum_v_home: u64 = home.iter().map(|s| s.1).sum();
    let sum_u_trav: u64 = traveler.iter().map(|s| s.0).sum();
    let sum_v_trav: u64 = traveler.iter().map(|s| s.1).sum();
    assert_eq!((sum_u_home, sum_v_home), (10, 10));
    assert_eq!((sum_u_trav, sum_v_trav), (10, 10));
    let twice_mean_home: u64 = home.iter().map(|s| s.0 + s.1).sum();
    let twice_mean_trav: u64 = traveler.iter().map(|s| s.0 + s.1).sum();
    assert_eq!(twice_mean_home, 20);
    assert_eq!(twice_mean_trav, 20);
    let low_home: u64 = home.iter().map(|s| s.0.min(s.1)).sum();
    let low_trav: u64 = traveler.iter().map(|s| s.0.min(s.1)).sum();
    assert_eq!((low_home, low_trav), (10, 4));
    assert!(home.iter().all(|&(u, v)| 5 * 5 == u * v));
    assert!(traveler.iter().all(|&(u, v)| 4 * 4 == u * v));

    // Negative mutants: invalid timelike holdLeg (65, -25, 52), mismatched closure, Z/2 collapse
    assert!(matches!(
        TimelikeArmLeg::try_new(65, -25, 52),
        Err(TransportError::Kinematic)
    ));
    let non_closing = PiLoop {
        legs: [l_39p, l_25m, l_39m, l_25p],
        ..pi_flat_d
    };
    assert!(!non_closing.closes());
    assert_eq!(pi_tidal_d.shadow_z2_p_plus_num4(), 4);
}

fn build_uniform_four_star(link_sq: Rational) -> MetricHingeStar {
    let hinge = [0, 1, 2];
    let cycle = vec![3, 4, 5, 6];
    let mut edges = BTreeMap::new();
    for i in 0..cycle.len() {
        let simplex = [0, 1, 2, cycle[i], cycle[(i + 1) % cycle.len()]];
        for (a, &u) in simplex.iter().enumerate() {
            for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                let edge = (u.min(v), u.max(v));
                let len = match (a, b) {
                    (0, _) => ri(1),
                    (3, 4) => link_sq.clone(),
                    _ => ri(2),
                };
                edges.insert(edge, len);
            }
        }
    }
    MetricHingeStar::new(hinge, cycle, edges).expect("valid 4-sector MetricHingeStar")
}

fn build_curved_345_asymmetric_star() -> MetricHingeStar {
    let hinge = [0, 1, 2];
    let cycle = vec![3, 4, 5, 6];
    let mut edges = BTreeMap::new();
    for i in 0..cycle.len() {
        let v3 = cycle[i];
        let v4 = cycle[(i + 1) % cycle.len()];
        let simplex = [0, 1, 2, v3, v4];
        let sq = |a: usize, b: usize| -> Rational {
            match (a, b) {
                (0, 1) | (0, 2) => ri(1),
                (0, 3) => if i % 2 == 0 { ri(1) } else { ri(25) },
                (0, 4) => if i % 2 == 0 { ri(25) } else { ri(1) },
                (1, 2) => ri(2),
                (1, 3) | (2, 3) => if i % 2 == 0 { ri(2) } else { ri(26) },
                (1, 4) | (2, 4) => if i % 2 == 0 { ri(26) } else { ri(2) },
                (3, 4) => ri(20),
                _ => ri(0),
            }
        };
        for (a, &u) in simplex.iter().enumerate() {
            for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                edges.insert((u.min(v), u.max(v)), sq(a, b));
            }
        }
    }
    MetricHingeStar::new(hinge, cycle, edges).expect("valid asymmetric (3/5, 4/5) MetricHingeStar")
}

#[test]
fn path1_metric_induced_regge_holonomy_and_hostile_mimics() {
    let eps = rq(1, 100_000);
    let flat_star = build_uniform_four_star(ri(2));
    let curved_star = build_uniform_four_star(rq(4, 5));
    let curved_asym_star = build_curved_345_asymmetric_star();

    let flat_12 = MetricPlaneHingeTransport::new(HingePlane::Plane12, &flat_star, &eps)
        .expect("flat Plane12");
    let flat_23 = MetricPlaneHingeTransport::new(HingePlane::Plane23, &flat_star, &eps)
        .expect("flat Plane23");
    let curved_12 = MetricPlaneHingeTransport::new(HingePlane::Plane12, &curved_star, &eps)
        .expect("curved Plane12");
    let curved_23 = MetricPlaneHingeTransport::new(HingePlane::Plane23, &curved_asym_star, &eps)
        .expect("curved Plane23");

    assert!(curved_12
        .normal_rotations()
        .iter()
        .all(|r| *r == (rq(3, 5), rq(4, 5))));
    assert!(curved_23
        .normal_rotations()
        .iter()
        .all(|r| *r == (rq(3, 5), rq(4, 5))));

    let split = TimelikeArmLeg::try_new(13, 5, 12).expect("split");
    let upper = TimelikeArmLeg::try_new(13, -5, 12).expect("upper");
    let hold = TimelikeArmLeg::try_new(13, 0, 13).expect("hold");
    let lower = TimelikeArmLeg::try_new(13, 0, 13).expect("lower");

    let flat_loop = MetricSimplexArmLoop::try_new(
        split,
        upper,
        hold,
        lower,
        vec![
            (flat_12.clone(), 0, Orientation::Forward),
            (flat_23.clone(), 0, Orientation::Forward),
        ],
        2,
    )
    .expect("flatMetricLoop");

    let curved_loop = MetricSimplexArmLoop::try_new(
        split,
        upper,
        hold,
        lower,
        vec![
            (curved_12.clone(), 0, Orientation::Forward),
            (curved_23.clone(), 0, Orientation::Forward),
        ],
        2,
    )
    .expect("curvedMetricLoop");

    let coarse_flat: CoarseMetricArmView = flat_loop.erase_metric_hinges();
    let coarse_curved: CoarseMetricArmView = curved_loop.erase_metric_hinges();
    assert_eq!(coarse_flat, coarse_curved);

    let flat_hol = flat_loop.induced_holonomy().expect("flat holonomy");
    let curved_hol = curved_loop.induced_holonomy().expect("curved holonomy");
    assert!(flat_hol.is_identity());
    assert!(!curved_hol.is_identity());

    let r12 = curved_loop.star_holonomy(0).expect("R12");
    let r23 = curved_loop.star_holonomy(1).expect("R23");
    assert!(!so4_commutator(&r12, &r23).is_identity());

    assert_eq!(flat_loop.induced_p_plus_num4().expect("flat 4p+"), ri(4));
    assert_eq!(
        curved_loop.induced_p_plus_num4().expect("curved 4p+"),
        rq(1_336_708, 390_625)
    );
    assert_ne!(curved_loop.induced_p_plus_num4().expect("curved 4p+"), ri(4));
    assert_eq!(flat_loop.bianchi_residual(), 0);
    assert_eq!(curved_loop.bianchi_residual(), 0);

    // Uniform 5-sector gluable star (1, 1, 4/5) produces exact 5th-power rotation (-237/3125, 3116/3125).
    let curved_five = build_uniform_four_star(rq(4, 5));
    let _ = curved_five;
    let five_cycle = vec![3usize, 4, 5, 6, 7];
    let mut five_edges = BTreeMap::new();
    for i in 0..five_cycle.len() {
        let simplex = [0usize, 1, 2, five_cycle[i], five_cycle[(i + 1) % five_cycle.len()]];
        for (a, &u) in simplex.iter().enumerate() {
            for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                let len = match (a, b) {
                    (0, _) => ri(1),
                    (3, 4) => rq(4, 5),
                    _ => ri(2),
                };
                five_edges.insert((u.min(v), u.max(v)), len);
            }
        }
    }
    let curved_five_star = MetricHingeStar::new([0, 1, 2], five_cycle, five_edges).expect("5-star");
    let curved_five_23 =
        MetricPlaneHingeTransport::new(HingePlane::Plane23, &curved_five_star, &eps).expect("5-23");
    assert_eq!(curved_five_23.sector_cycle_residual().unwrap(), 0);
    let hol5 = curved_five_23.holonomy(0, Orientation::Forward).expect("hol5");
    assert_eq!(hol5.m[2][2], rq(-237, 3125));

    // Gauge covariance and trace / e_2-stabilizer invariance
    let g_stab = plane_rotation_so4(HingePlane::Plane03, &rq(3, 5), &rq(4, 5)).expect("g03");
    let g_rot = plane_rotation_so4(HingePlane::Plane12, &rq(3, 5), &rq(4, 5)).expect("g12");
    let gauged_stab = curved_loop.gauged_holonomy(&g_stab).expect("gauged stab");
    let gauged_rot = curved_loop.gauged_holonomy(&g_rot).expect("gauged rot");
    assert_eq!(so4_trace(&gauged_stab), so4_trace(&curved_hol));
    assert_eq!(so4_trace(&gauged_rot), so4_trace(&curved_hol));
    assert_eq!(gauged_stab.m[2][2], curved_hol.m[2][2]);
    assert!(!gauged_stab.is_identity());
    assert!(!gauged_rot.is_identity());

    // Coordinate-free detector covariance across arbitrary SO(4, Q) gauges (including non-e2-stabilizing g_rot):
    // <G v | (G R G^T) | G v> == <v | R | v>, whereas fixed e_2 axis without rotating detector fails invariance.
    let dot4 = |u: &[Rational; 4], v: &[Rational; 4]| -> Rational {
        &(&(&u[0] * &v[0]) + &(&u[1] * &v[1])) + &(&(&u[2] * &v[2]) + &(&u[3] * &v[3]))
    };
    let mat_vec4 = |m: &So4, v: &[Rational; 4]| -> [Rational; 4] {
        std::array::from_fn(|i| dot4(&m.m[i], v))
    };
    let e2_vec = [ri(0), ri(0), ri(1), ri(0)];
    for g in [&g_stab, &g_rot] {
        let gauged_r = curved_loop.gauged_holonomy(g).expect("gauged holonomy");
        let g_e2 = mat_vec4(g, &e2_vec);
        let r_e2 = mat_vec4(&curved_hol, &e2_vec);
        let grgt_ge2 = mat_vec4(&gauged_r, &g_e2);
        assert_eq!(dot4(&g_e2, &g_e2), ri(1));
        assert_eq!(dot4(&g_e2, &grgt_ge2), dot4(&e2_vec, &r_e2));
        assert_eq!(dot4(&g_e2, &grgt_ge2), rq(277_729, 390_625));
    }
    assert_ne!(gauged_rot.m[2][2], curved_hol.m[2][2]);

    // Hostile mimics
    let alg_star = build_uniform_four_star(ri(1));
    assert!(matches!(
        MetricPlaneHingeTransport::new(HingePlane::Plane12, &alg_star, &eps),
        Err(TransportError::AlgebraicRotation)
    ));
    let non_eucl_star = build_uniform_four_star(ri(5));
    assert!(matches!(
        MetricPlaneHingeTransport::new(HingePlane::Plane12, &non_eucl_star, &eps),
        Err(TransportError::Geometry(GeometryError::NotEuclidean))
    ));
    assert!(matches!(
        MetricSimplexArmLoop::try_new(
            split,
            upper,
            hold,
            lower,
            vec![
                (flat_12.clone(), 0, Orientation::Forward),
                (flat_23.clone(), 0, Orientation::Forward),
            ],
            0,
        ),
        Err(TransportError::ClockCalibration)
    ));
    let miscalibrated = MetricSimplexArmLoop::try_new(
        split,
        upper,
        hold,
        lower,
        vec![
            (flat_12, 0, Orientation::Forward),
            (flat_23, 0, Orientation::Forward),
        ],
        1,
    )
    .expect("miscalibrated flat loop");
    assert_eq!(miscalibrated.recomb_phase().expect("phase"), PhaseMu4::NegOne);
    assert_eq!(miscalibrated.induced_p_plus_num4().expect("4p+"), ri(0));

    assert!(matches!(
        MetricSimplexArmLoop::try_new(
            split,
            upper,
            hold,
            lower,
            vec![
                (curved_12, 0, Orientation::Forward),
                (curved_23, 0, Orientation::Reverse),
            ],
            2,
        ),
        Err(TransportError::OrientationMismatch)
    ));
    let bad_frames = vec![
        vec![g_stab, So4::identity(), So4::identity(), So4::identity()],
        vec![So4::identity(), So4::identity(), So4::identity(), So4::identity()],
    ];
    assert!(matches!(
        curved_loop.gauged_holonomy_from_star_frames(&bad_frames),
        Err(TransportError::OrientationMismatch)
    ));
}
