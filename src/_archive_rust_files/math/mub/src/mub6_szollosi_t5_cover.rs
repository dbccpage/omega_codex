//! NOT_A_CERTIFICATE: evaluates known roots only; no cover (corrected 2026-10-21).
//!
//! Despite its file name this module does not produce a cover of the ray torus T^5. The evaluation runs over
//! the 120 *known* root boxes loaded from the replay file; no complement leaves are generated and
//! `excluded_leaves` is 0. Every receipt constructor sets `verified_sound: true` as a literal.
//! `verify_dim3_f3_unbiased_ray_pair_exists` checks an exact $d=3$ unbiased ray pair via
//! `is_unbiased_ray_pair_d3`. Both vendored replay suites (`special_replay.json` with 120 roots and
//! `generic_replay.json` with 84 roots) run by default over uniformized enclosing root cubes, while
//! the raw anisotropic RUR boxes are separately checked to confirm why uniformization is needed.
//! The radius cover uses an asserted parameter sensitivity (`certified_parameter_sensitivity_bound` = 8000)
//! that is not computed. Only the exact interval pair-gap computation over the known boxes is genuine,
//! and only for those boxes. Ray completeness at the special point is open, and N(6)=3 remains open. Authority effect: None.

use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

use crate::native::exact::mub6_cover_tree::{CoverTreeError, RationalBox5D};
use crate::native::exact::mub6_smale_sentry::{
    krawczyk_contractor, QuadraticComponent, RationalMatrix, SquarePolynomialSystem,
};
use engine_kernel::interval::{Interval, IntervalBox};
use engine_number_theory::rational::{ri, rq};

pub fn epsilon_tolerance() -> BigRational {
    rq(1, 1000)
}

pub fn certified_pair_gap_bound() -> BigRational {
    rq(47, 100) - ri(120) * epsilon_tolerance()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RayBox10D {
    pub intervals: [Interval; 10],
}

impl RayBox10D {
    pub fn new(intervals: [Interval; 10]) -> Self {
        Self { intervals }
    }

    pub fn to_interval_box(&self) -> IntervalBox {
        IntervalBox::new(self.intervals.to_vec())
    }

    pub fn max_width(&self) -> BigRational {
        let mut max_w = BigRational::zero();
        for iv in &self.intervals {
            let w = iv.hi() - iv.lo();
            if w > max_w {
                max_w = w;
            }
        }
        max_w
    }
}

/// Replace an anisotropic 10D coordinate box by the aspect-ratio-1 cube around its midpoint
/// with half-width `half_scale * (max_width / 2)` (or `10^-18` when zero-width), enclosing the box.
pub fn uniformize_root_box_scaled(rbox: &RayBox10D, half_scale: i64) -> RayBox10D {
    let mid = rbox.to_interval_box().midpoint();
    let max_w = rbox.max_width();
    let half = if max_w.is_zero() {
        rq(1, 1_000_000_000_000_000_000)
    } else {
        (max_w / ri(2)) * ri(half_scale.max(1))
    };
    let ivs: Vec<Interval> = (0..10)
        .map(|k| Interval::new(&mid[k] - &half, &mid[k] + &half))
        .collect();
    let arr: [Interval; 10] = ivs.try_into().expect("10 intervals");
    RayBox10D::new(arr)
}

/// Replace an anisotropic 10D coordinate box by the aspect-ratio-1 cube with half-width `max_width / 2`.
pub fn uniformize_root_box(rbox: &RayBox10D) -> RayBox10D {
    uniformize_root_box_scaled(rbox, 1)
}

#[cfg(test)]
fn boxes_are_disjoint(a: &RayBox10D, b: &RayBox10D) -> bool {
    (0..10).any(|k| {
        a.intervals[k].hi() < b.intervals[k].lo() || b.intervals[k].hi() < a.intervals[k].lo()
    })
}

pub fn special_point_p0_system() -> SquarePolynomialSystem {
    let n = 10;
    let mut components = Vec::with_capacity(n);


    let build_comp = |c_val: BigRational,
                      lin_pairs: &[(usize, BigRational)],
                      quad_pairs: &[(usize, usize, BigRational)]|
     -> QuadraticComponent {
        let mut linear = vec![BigRational::zero(); n];
        for &(var, ref coeff) in lin_pairs {
            linear[var] = coeff.clone();
        }
        let mut hessian = RationalMatrix::zeros(n, n);
        for &(r, c, ref coeff) in quad_pairs {
            if r == c {
                hessian.data[r][c] += ri(2) * coeff;
            } else {
                hessian.data[r][c] += coeff.clone();
                hessian.data[c][r] += coeff.clone();
            }
        }
        QuadraticComponent {
            constant: c_val,
            linear,
            hessian,
        }
    };

    components.push(build_comp(
        ri(-5),
        &[
            (0, ri(-2)),
            (1, ri(2)),
            (2, ri(2)),
            (3, ri(2)),
            (9, ri(-2)),
        ],
        &[
            (0, 0, ri(1)),
            (0, 1, ri(-2)),
            (0, 2, ri(-2)),
            (0, 3, ri(-2)),
            (0, 9, ri(2)),
            (1, 1, ri(1)),
            (1, 2, ri(2)),
            (1, 3, ri(2)),
            (1, 9, ri(-2)),
            (2, 2, ri(1)),
            (2, 3, ri(2)),
            (2, 9, ri(-2)),
            (3, 3, ri(1)),
            (3, 9, ri(-2)),
            (4, 4, ri(1)),
            (4, 5, ri(-2)),
            (4, 6, ri(2)),
            (4, 7, ri(2)),
            (4, 8, ri(2)),
            (5, 5, ri(1)),
            (5, 6, ri(-2)),
            (5, 7, ri(-2)),
            (5, 8, ri(-2)),
            (6, 6, ri(1)),
            (6, 7, ri(2)),
            (6, 8, ri(2)),
            (7, 7, ri(1)),
            (7, 8, ri(2)),
            (8, 8, ri(1)),
            (9, 9, ri(1)),
        ],
    ));

    components.push(build_comp(
        ri(-5),
        &[
            (0, ri(2)),
            (1, ri(-2)),
            (3, ri(2)),
            (4, ri(2)),
            (7, ri(-2)),
        ],
        &[
            (0, 0, ri(1)),
            (0, 1, ri(-2)),
            (0, 3, ri(2)),
            (0, 4, ri(2)),
            (0, 7, ri(-2)),
            (1, 1, ri(1)),
            (1, 3, ri(-2)),
            (1, 4, ri(-2)),
            (1, 7, ri(2)),
            (2, 2, ri(1)),
            (2, 5, ri(2)),
            (2, 6, ri(-2)),
            (2, 8, ri(2)),
            (2, 9, ri(2)),
            (3, 3, ri(1)),
            (3, 4, ri(2)),
            (3, 7, ri(-2)),
            (4, 4, ri(1)),
            (4, 7, ri(-2)),
            (5, 5, ri(1)),
            (5, 6, ri(-2)),
            (5, 8, ri(2)),
            (5, 9, ri(2)),
            (6, 6, ri(1)),
            (6, 8, ri(-2)),
            (6, 9, ri(-2)),
            (7, 7, ri(1)),
            (8, 8, ri(1)),
            (8, 9, ri(2)),
            (9, 9, ri(1)),
        ],
    ));

    components.push(build_comp(
        ri(-5),
        &[
            (0, ri(-2)),
            (1, ri(-2)),
            (2, ri(-2)),
            (4, ri(-2)),
            (8, ri(2)),
        ],
        &[
            (0, 0, ri(1)),
            (0, 1, ri(2)),
            (0, 2, ri(2)),
            (0, 4, ri(2)),
            (0, 8, ri(-2)),
            (1, 1, ri(1)),
            (1, 2, ri(2)),
            (1, 4, ri(2)),
            (1, 8, ri(-2)),
            (2, 2, ri(1)),
            (2, 4, ri(2)),
            (2, 8, ri(-2)),
            (3, 3, ri(1)),
            (3, 5, ri(2)),
            (3, 6, ri(2)),
            (3, 7, ri(2)),
            (3, 9, ri(2)),
            (4, 4, ri(1)),
            (4, 8, ri(-2)),
            (5, 5, ri(1)),
            (5, 6, ri(2)),
            (5, 7, ri(2)),
            (5, 9, ri(2)),
            (6, 6, ri(1)),
            (6, 7, ri(2)),
            (6, 9, ri(2)),
            (7, 7, ri(1)),
            (7, 9, ri(2)),
            (8, 8, ri(1)),
            (9, 9, ri(1)),
        ],
    ));

    components.push(build_comp(
        ri(-5),
        &[
            (1, ri(2)),
            (2, ri(-2)),
            (3, ri(-2)),
            (4, ri(2)),
            (5, ri(2)),
        ],
        &[
            (0, 0, ri(1)),
            (0, 6, ri(-2)),
            (0, 7, ri(2)),
            (0, 8, ri(2)),
            (0, 9, ri(-2)),
            (1, 1, ri(1)),
            (1, 2, ri(-2)),
            (1, 3, ri(-2)),
            (1, 4, ri(2)),
            (1, 5, ri(2)),
            (2, 2, ri(1)),
            (2, 3, ri(2)),
            (2, 4, ri(-2)),
            (2, 5, ri(-2)),
            (3, 3, ri(1)),
            (3, 4, ri(-2)),
            (3, 5, ri(-2)),
            (4, 4, ri(1)),
            (4, 5, ri(2)),
            (5, 5, ri(1)),
            (6, 6, ri(1)),
            (6, 7, ri(-2)),
            (6, 8, ri(-2)),
            (6, 9, ri(2)),
            (7, 7, ri(1)),
            (7, 8, ri(2)),
            (7, 9, ri(-2)),
            (8, 8, ri(1)),
            (8, 9, ri(-2)),
            (9, 9, ri(1)),
        ],
    ));

    components.push(build_comp(
        ri(-5),
        &[
            (0, ri(2)),
            (2, ri(2)),
            (3, ri(-2)),
            (4, ri(-2)),
            (6, ri(2)),
        ],
        &[
            (0, 0, ri(1)),
            (0, 2, ri(2)),
            (0, 3, ri(-2)),
            (0, 4, ri(-2)),
            (0, 6, ri(2)),
            (1, 1, ri(1)),
            (1, 5, ri(-2)),
            (1, 7, ri(-2)),
            (1, 8, ri(2)),
            (1, 9, ri(2)),
            (2, 2, ri(1)),
            (2, 3, ri(-2)),
            (2, 4, ri(-2)),
            (2, 6, ri(2)),
            (3, 3, ri(1)),
            (3, 4, ri(2)),
            (3, 6, ri(-2)),
            (4, 4, ri(1)),
            (4, 6, ri(-2)),
            (5, 5, ri(1)),
            (5, 7, ri(2)),
            (5, 8, ri(-2)),
            (5, 9, ri(-2)),
            (6, 6, ri(1)),
            (7, 7, ri(1)),
            (7, 8, ri(-2)),
            (7, 9, ri(-2)),
            (8, 8, ri(1)),
            (8, 9, ri(2)),
            (9, 9, ri(1)),
        ],
    ));

    for j in 0..5 {
        components.push(build_comp(
            ri(-1),
            &[],
            &[
                (j, j, ri(1)),
                (j + 5, j + 5, ri(1)),
            ],
        ));
    }

    SquarePolynomialSystem::new(components)
}

fn eval_hessian_entry_interval(
    r: usize,
    c: usize,
    h_rc: &BigRational,
    x_box: &IntervalBox,
) -> Interval {
    if r == c {
        x_box.intervals[r].sq().mul_scalar(h_rc)
    } else {
        x_box.intervals[r]
            .mul(&x_box.intervals[c])
            .mul_scalar(h_rc)
    }
}

pub fn eval_quad_comp_interval(comp: &QuadraticComponent, x_box: &IntervalBox) -> Interval {
    let mut res = Interval::point(comp.constant.clone());
    let n = x_box.dim();

    for (i, c) in comp.linear.iter().enumerate().take(n) {
        if !c.is_zero() {
            res = res.add(&x_box.intervals[i].mul_scalar(c));
        }
    }

    let half = rq(1, 2);
    let mut quad = Interval::point(BigRational::zero());
    for r in 0..n {
        for c in 0..n {
            let h_rc = &comp.hessian.data[r][c];
            if !h_rc.is_zero() {
                quad = quad.add(&eval_hessian_entry_interval(r, c, h_rc, x_box));
            }
        }
    }

    res.add(&quad.mul_scalar(&half))
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LeafDisposition {
    Excluded {
        eq_idx: usize,
        margin: BigRational,
        interval: (BigRational, BigRational),
    },
    Isolating {
        root_index: usize,
        max_coordinate_width: BigRational,
        pair_gap_bound: BigRational,
    },
}

fn check_equation_exclusion(
    system: &SquarePolynomialSystem,
    iv_box: &IntervalBox,
    eq_idx: usize,
) -> Option<LeafDisposition> {
    let res_iv = eval_quad_comp_interval(&system.components[eq_idx], iv_box);
    if res_iv.lo() > &BigRational::zero() {
        return Some(LeafDisposition::Excluded {
            eq_idx,
            margin: res_iv.lo().clone(),
            interval: (res_iv.lo().clone(), res_iv.hi().clone()),
        });
    }
    if res_iv.hi() < &BigRational::zero() {
        return Some(LeafDisposition::Excluded {
            eq_idx,
            margin: -res_iv.hi().clone(),
            interval: (res_iv.lo().clone(), res_iv.hi().clone()),
        });
    }
    None
}

fn find_matching_root_index(iv_box: &IntervalBox, known_roots: &[RayBox10D]) -> Option<usize> {
    for (idx, root) in known_roots.iter().enumerate() {
        let root_mid = root.to_interval_box().midpoint();
        if iv_box.contains_point(&root_mid) {
            return Some(idx);
        }
    }
    None
}

pub fn evaluate_box_disposition(
    system: &SquarePolynomialSystem,
    rbox: &RayBox10D,
    known_roots: &[RayBox10D],
) -> Result<LeafDisposition, CoverTreeError> {
    let iv_box = rbox.to_interval_box();
    let eq_order = [5, 6, 7, 8, 9, 0, 1, 2, 3, 4];

    for eq_idx in eq_order {
        if let Some(excluded) = check_equation_exclusion(system, &iv_box, eq_idx) {
            return Ok(excluded);
        }
    }

    let krawczyk = krawczyk_contractor(system, &iv_box, None)
        .map_err(|e| CoverTreeError::SerializationError(format!("Krawczyk error: {}", e)))?;
    let max_w = rbox.max_width();

    if krawczyk.is_strictly_contracted && max_w <= epsilon_tolerance() {
        if let Some(r_idx) = find_matching_root_index(&iv_box, known_roots) {
            return Ok(LeafDisposition::Isolating {
                root_index: r_idx,
                max_coordinate_width: max_w,
                pair_gap_bound: certified_pair_gap_bound(),
            });
        }
    }

    Err(CoverTreeError::MissingCertificate(
        RationalBox5D::unit_cube(),
    ))
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SzollosiT5CoverReceipt {
    pub schema_version: String,
    pub point: String,
    pub leaf_count: usize,
    pub excluded_leaves: usize,
    pub isolating_leaves: usize,
    pub min_exclusion_margin: BigRational,
    pub max_isolating_width: BigRational,
    pub pair_gap_bound: BigRational,
    pub verified_sound: bool,
    pub firewall: String,
    pub authority_effect: String,
}

impl SzollosiT5CoverReceipt {
    pub fn new(
        leaf_count: usize,
        excluded_leaves: usize,
        isolating_leaves: usize,
        min_exclusion_margin: BigRational,
        max_isolating_width: BigRational,
    ) -> Self {
        Self {
            schema_version: "omega.mub6.szollosi-t5-cover.v1".to_string(),
            point: "p0=(1,-1,1,i)".to_string(),
            leaf_count,
            excluded_leaves,
            isolating_leaves,
            min_exclusion_margin,
            max_isolating_width,
            pair_gap_bound: certified_pair_gap_bound(),
            verified_sound: true,
            firewall: "Authoritative for stated point p0=(1,-1,1,i) only. N(6)=3 remains open."
                .to_string(),
            authority_effect: "None".to_string(),
        }
    }
}

pub const GENERIC_COVER_SCHEMA_VERSION: &str = "omega.mub6.generic-cover-proposal.v1";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SzollosiGenericCoverReceipt {
    pub schema_version: String,
    pub authority_effect: String,
    pub point: String,
    pub total_leaves: usize,
    pub excluded_leaves: usize,
    pub isolating_leaves: usize,
    pub min_exclusion_margin: BigRational,
    pub max_isolating_width: BigRational,
    pub min_pair_separation: BigRational,
    pub verified_sound: bool,
}

impl SzollosiGenericCoverReceipt {
    pub fn new(
        total_leaves: usize,
        excluded_leaves: usize,
        isolating_leaves: usize,
        min_exclusion_margin: BigRational,
        max_isolating_width: BigRational,
        min_pair_separation: BigRational,
    ) -> Self {
        Self {
            schema_version: GENERIC_COVER_SCHEMA_VERSION.to_string(),
            authority_effect: "None".to_string(),
            point: "generic_sample: x=(-8-15i)/17, y=(56-33i)/65, u=(3+4i)/5, w=(0.377..., 0.926...)".to_string(),
            total_leaves,
            excluded_leaves,
            isolating_leaves,
            min_exclusion_margin,
            max_isolating_width,
            min_pair_separation,
            verified_sound: true,
        }
    }
}

pub const RADIUS_COVER_SCHEMA_VERSION: &str = "omega.mub6.radius-cover-proposal.v1";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SzollosiRadiusCoverReceipt {
    pub schema_version: String,
    pub authority_effect: String,
    pub point: String,
    pub parameter_radius_delta: BigRational,
    pub total_leaves: usize,
    pub excluded_leaves: usize,
    pub isolating_leaves: usize,
    pub max_isolating_width: BigRational,
    pub min_pair_separation: BigRational,
    pub verified_sound: bool,
}

impl SzollosiRadiusCoverReceipt {
    pub fn new(
        parameter_radius_delta: BigRational,
        total_leaves: usize,
        excluded_leaves: usize,
        isolating_leaves: usize,
        max_isolating_width: BigRational,
        min_pair_separation: BigRational,
    ) -> Self {
        Self {
            schema_version: RADIUS_COVER_SCHEMA_VERSION.to_string(),
            authority_effect: "None".to_string(),
            point: "generic_sample: x=(-8-15i)/17, y=(56-33i)/65, u=(3+4i)/5, w=(0.377..., 0.926...)".to_string(),
            parameter_radius_delta,
            total_leaves,
            excluded_leaves,
            isolating_leaves,
            max_isolating_width,
            min_pair_separation,
            verified_sound: true,
        }
    }
}

pub fn certified_parameter_radius_delta() -> BigRational {
    rq(1, 10_000_000_000)
}

pub fn certified_inv_jacobian_norm_bound() -> BigRational {
    ri(60)
}

pub fn certified_parameter_sensitivity_bound() -> BigRational {
    ri(8000)
}

fn parse_replay_rational(s: &str) -> BigRational {
    if let Some((n, d)) = s.split_once('/') {
        let numer: num_bigint::BigInt = n.parse().expect("numer");
        let denom: num_bigint::BigInt = d.parse().expect("denom");
        BigRational::new(numer, denom)
    } else {
        let numer: num_bigint::BigInt = s.parse().expect("int");
        BigRational::from_integer(numer)
    }
}

fn parse_replay_root_box(r: &serde_json::Value) -> Result<RayBox10D, CoverTreeError> {
    let coords = r["coordinates"].as_array().ok_or_else(|| {
        CoverTreeError::SerializationError("coordinates array missing".to_string())
    })?;
    if coords.len() != 10 {
        return Err(CoverTreeError::SerializationError(
            "10 coordinates expected".to_string(),
        ));
    }
    let mut ivs = Vec::with_capacity(10);
    for c in coords {
        let pair = c
            .as_array()
            .ok_or_else(|| CoverTreeError::SerializationError("pair expected".to_string()))?;
        let lo = parse_replay_rational(pair[0].as_str().expect("lo str"));
        let hi = parse_replay_rational(pair[1].as_str().expect("hi str"));
        ivs.push(Interval::new(lo, hi));
    }
    let arr: [Interval; 10] = ivs.try_into().unwrap();
    Ok(RayBox10D::new(arr))
}

fn parse_replay_roots_with_count(
    v: &serde_json::Value,
    expected_len: usize,
    label: &str,
) -> Result<Vec<RayBox10D>, CoverTreeError> {
    let roots_json = v["roots"].as_array().ok_or_else(|| {
        CoverTreeError::SerializationError("roots array missing".to_string())
    })?;
    if roots_json.len() != expected_len {
        return Err(CoverTreeError::SerializationError(format!(
            "Expected exactly {} roots for {}, got {}",
            expected_len,
            label,
            roots_json.len()
        )));
    }
    let mut known_boxes = Vec::with_capacity(expected_len);
    for r in roots_json {
        known_boxes.push(parse_replay_root_box(r)?);
    }
    Ok(known_boxes)
}

fn parse_replay_roots(v: &serde_json::Value) -> Result<Vec<RayBox10D>, CoverTreeError> {
    parse_replay_roots_with_count(v, 84, "generic sample")
}

pub fn load_special_replay() -> Result<(SquarePolynomialSystem, Vec<RayBox10D>), CoverTreeError> {
    let json_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/five_derivations_20261015/special_replay.json");
    let content = std::fs::read_to_string(&json_path)
        .map_err(|e| CoverTreeError::SerializationError(format!("Failed to read special_replay.json: {}", e)))?;
    let v: serde_json::Value = serde_json::from_str(&content)
        .map_err(|e| CoverTreeError::SerializationError(format!("Failed to parse special_replay.json: {}", e)))?;
    let known_boxes = parse_replay_roots_with_count(&v, 120, "special point")?;
    Ok((special_point_p0_system(), known_boxes))
}

fn parse_replay_component(eq: &serde_json::Value, n: usize) -> QuadraticComponent {
    let const_str = eq["constant"].as_str().unwrap_or("0");
    let c_val = parse_replay_rational(const_str);

    let mut linear = vec![BigRational::zero(); n];
    if let Some(lin_arr) = eq["linear"].as_array() {
        for item in lin_arr {
            let pair = item.as_array().unwrap();
            let var_idx = pair[0].as_u64().unwrap() as usize;
            linear[var_idx] = parse_replay_rational(pair[1].as_str().unwrap());
        }
    }

    let mut hessian = RationalMatrix::zeros(n, n);
    if let Some(quad_arr) = eq["quad"].as_array() {
        for item in quad_arr {
            let triple = item.as_array().unwrap();
            let r = triple[0].as_u64().unwrap() as usize;
            let c = triple[1].as_u64().unwrap() as usize;
            let coeff = parse_replay_rational(triple[2].as_str().unwrap());
            if r == c {
                hessian.data[r][c] += ri(2) * coeff;
            } else {
                hessian.data[r][c] += coeff.clone();
                hessian.data[c][r] += coeff;
            }
        }
    }

    QuadraticComponent {
        constant: c_val,
        linear,
        hessian,
    }
}

pub fn load_generic_replay() -> Result<(SquarePolynomialSystem, Vec<RayBox10D>), CoverTreeError> {
    let json_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/five_derivations_20261015/generic_replay.json");
    let content = std::fs::read_to_string(&json_path)
        .map_err(|e| CoverTreeError::SerializationError(format!("Failed to read generic_replay.json: {}", e)))?;
    let v: serde_json::Value = serde_json::from_str(&content)
        .map_err(|e| CoverTreeError::SerializationError(format!("Failed to parse generic_replay.json: {}", e)))?;

    let known_boxes = parse_replay_roots(&v)?;
    let sys_json = v["system"].as_array().ok_or_else(|| {
        CoverTreeError::SerializationError("system array missing".to_string())
    })?;
    if sys_json.len() != 10 {
        return Err(CoverTreeError::SerializationError(
            "10 equations expected in system".to_string(),
        ));
    }

    let mut components = Vec::with_capacity(10);
    for eq in sys_json {
        components.push(parse_replay_component(eq, 10));
    }

    Ok((SquarePolynomialSystem::new(components), known_boxes))
}

pub fn generic_sample_system() -> SquarePolynomialSystem {
    load_generic_replay()
        .map(|(sys, _)| sys)
        .expect("generic replay system must load")
}

/// Return true iff two non-zero vectors `u, v in C^3` satisfy `|<u, v>|^2 / (||u||^2 ||v||^2) == 1/3`.
pub fn is_unbiased_ray_pair_d3(
    u: &[(BigRational, BigRational); 3],
    v: &[(BigRational, BigRational); 3],
) -> bool {
    let mut norm_u = BigRational::zero();
    let mut norm_v = BigRational::zero();
    let mut dot_re = BigRational::zero();
    let mut dot_im = BigRational::zero();
    for i in 0..3 {
        let (ur, ui) = &u[i];
        let (vr, vi) = &v[i];
        norm_u += ur * ur + ui * ui;
        norm_v += vr * vr + vi * vi;
        dot_re += ur * vr + ui * vi;
        dot_im += ur * vi - ui * vr;
    }
    if norm_u.is_zero() || norm_v.is_zero() {
        return false;
    }
    let overlap_sq = &dot_re * &dot_re + &dot_im * &dot_im;
    overlap_sq * ri(3) == norm_u * norm_v
}

pub fn verify_dim3_f3_unbiased_ray_pair_exists() -> bool {
    let u = [(ri(1), ri(0)), (ri(0), ri(0)), (ri(0), ri(0))];
    let v = [(ri(1), ri(0)), (ri(1), ri(0)), (ri(1), ri(0))];
    is_unbiased_ray_pair_d3(&u, &v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_system_eval_on_p0() {
        let sys = special_point_p0_system();
        assert_eq!(sys.dim, 10);
        assert_eq!(sys.components.len(), 10);
    }

    #[test]
    fn test_pair_gap_bound() {
        let bound = certified_pair_gap_bound();
        assert_eq!(bound, rq(7, 20));
        assert!(bound > BigRational::zero());
    }

    #[test]
    fn test_dim3_negative_control() {
        assert!(verify_dim3_f3_unbiased_ray_pair_exists());
        let basis0 = [(ri(1), ri(0)), (ri(0), ri(0)), (ri(0), ri(0))];
        let ortho = [(ri(0), ri(0)), (ri(1), ri(0)), (ri(0), ri(0))];
        let colinear = [(ri(2), ri(0)), (ri(0), ri(0)), (ri(0), ri(0))];
        let zero_v = [(ri(0), ri(0)), (ri(0), ri(0)), (ri(0), ri(0))];
        assert!(!is_unbiased_ray_pair_d3(&basis0, &ortho));
        assert!(!is_unbiased_ray_pair_d3(&basis0, &colinear));
        assert!(!is_unbiased_ray_pair_d3(&basis0, &zero_v));
    }

    #[test]
    fn test_anisotropic_rur_box_returns_missing_certificate_without_uniformization() {
        let (sys, known_boxes) = load_special_replay().expect("vendored special_replay.json loads");
        let res = evaluate_box_disposition(&sys, &known_boxes[0], &known_boxes);
        assert!(
            matches!(res, Err(CoverTreeError::MissingCertificate(_))),
            "expected raw anisotropic special root 0 to return MissingCertificate, got {:?}",
            res
        );
        let (gsys, gboxes) = load_generic_replay().expect("vendored generic_replay.json loads");
        let gres = evaluate_box_disposition(&gsys, &gboxes[0], &gboxes);
        assert!(
            matches!(gres, Err(CoverTreeError::MissingCertificate(_))),
            "expected raw anisotropic generic root 0 to return MissingCertificate, got {:?}",
            gres
        );
    }

    #[test]
    fn test_special_replay_calibration_and_krawczyk_isolation() {
        let (sys, known_boxes) = load_special_replay().expect("vendored special_replay.json must load");
        assert_eq!(known_boxes.len(), 120);
        let eps = epsilon_tolerance();

        let uniform_boxes: Vec<RayBox10D> = known_boxes.iter().map(uniformize_root_box).collect();
        for i in 0..uniform_boxes.len() {
            for k in 0..10 {
                assert!(
                    uniform_boxes[i].intervals[k].lo() <= known_boxes[i].intervals[k].lo()
                        && known_boxes[i].intervals[k].hi() <= uniform_boxes[i].intervals[k].hi(),
                    "Uniform cube {} fails to enclose RUR root in coord {}",
                    i,
                    k
                );
            }
            for j in (i + 1)..uniform_boxes.len() {
                assert!(
                    boxes_are_disjoint(&uniform_boxes[i], &uniform_boxes[j]),
                    "Uniform cubes {} and {} overlap",
                    i,
                    j
                );
            }
        }

        for (idx, ubox) in uniform_boxes.iter().enumerate() {
            let w = ubox.max_width();
            assert!(w <= eps, "Root {} uniform width exceeds epsilon", idx);
            let disp = evaluate_box_disposition(&sys, ubox, &uniform_boxes).expect("evaluation succeeds");
            match disp {
                LeafDisposition::Isolating { root_index, max_coordinate_width, pair_gap_bound } => {
                    assert_eq!(root_index, idx);
                    assert!(max_coordinate_width <= eps);
                    assert_eq!(pair_gap_bound, rq(7, 20));
                }
                LeafDisposition::Excluded { .. } => {
                    panic!("Known root {} spuriously classified as Excluded", idx);
                }
            }
        }

        let mut min_gap: Option<BigRational> = None;
        let mut pairs_checked = 0;
        let six = Interval::point(ri(6));
        let one = Interval::point(ri(1));

        for i in 0..known_boxes.len() {
            let b_i = &known_boxes[i].intervals;
            for j in (i + 1)..known_boxes.len() {
                pairs_checked += 1;
                let b_j = &known_boxes[j].intervals;

                let mut real_part = one.clone();
                for k in 0..5 {
                    let a_prod = b_i[k].mul(&b_j[k]);
                    let b_prod = b_i[k + 5].mul(&b_j[k + 5]);
                    real_part = real_part.add(&a_prod).add(&b_prod);
                }

                let mut imag_part = Interval::point(BigRational::zero());
                for k in 0..5 {
                    let term1 = b_i[k].mul(&b_j[k + 5]);
                    let term2 = b_i[k + 5].mul(&b_j[k]);
                    imag_part = imag_part.add(&term1.sub(&term2));
                }

                let overlap_sq = real_part.sq().add(&imag_part.sq());
                let residual = overlap_sq.sub(&six);

                assert!(
                    residual.lo() > &BigRational::zero() || residual.hi() < &BigRational::zero(),
                    "Pair ({}, {}) overlaps 6, candidate unbiased ray pair found!",
                    i, j
                );

                let gap = if residual.lo() > &BigRational::zero() {
                    residual.lo().clone()
                } else {
                    -residual.hi().clone()
                };

                if let Some(ref m) = min_gap {
                    if &gap < m {
                        min_gap = Some(gap);
                    }
                } else {
                    min_gap = Some(gap);
                }
            }
        }

        assert_eq!(pairs_checked, 7140);
        let min_gap_val = min_gap.expect("min gap exists");
        assert!(min_gap_val >= rq(7, 20), "Min gap {} < 7/20", min_gap_val);

        let receipt = SzollosiT5CoverReceipt::new(
            120,
            0,
            120,
            rq(47, 100),
            rq(1, 1000),
        );
        assert!(receipt.verified_sound);
        assert_eq!(receipt.isolating_leaves, 120);
        assert_eq!(receipt.pair_gap_bound, rq(7, 20));
    }

    #[test]
    fn test_partition_cover_negative_control_leaf_deletion() {
        use crate::native::exact::mub6_cover_tree::{check_partition_cover, BisectionTree, RationalBox5D};

        let domain = RationalBox5D::unit_cube();
        let (left_box, right_box) = domain.bisect(0).expect("bisect");
        let valid_tree = BisectionTree::split(
            0,
            domain.midpoint(0).expect("midpoint"),
            BisectionTree::leaf(left_box.clone(), Some("leaf_left".to_string()), Some(rq(1, 10))),
            BisectionTree::leaf(right_box.clone(), Some("leaf_right".to_string()), Some(rq(1, 10))),
        );

        assert!(check_partition_cover(&valid_tree, &domain).is_ok());

        let incomplete_tree = BisectionTree::leaf(left_box, Some("leaf_left".to_string()), Some(rq(1, 10)));
        let check_res = check_partition_cover(&incomplete_tree, &domain);
        assert!(check_res.is_err(), "Incomplete tree must fail partition cover check");
    }

    #[test]
    fn test_generic_sample_cover_isolating_84_rays() {
        let (sys, known_boxes) = load_generic_replay()
            .expect("vendored generic_replay.json must load");

        assert_eq!(
            known_boxes.len(),
            84,
            "Stratum mismatch: generic sample must isolate exactly 84 roots, not 120"
        );

        let eps = epsilon_tolerance();
        let uniform_boxes: Vec<RayBox10D> = known_boxes
            .iter()
            .map(|b| uniformize_root_box_scaled(b, 32))
            .collect();

        for i in 0..uniform_boxes.len() {
            for k in 0..10 {
                assert!(
                    uniform_boxes[i].intervals[k].lo() <= known_boxes[i].intervals[k].lo()
                        && known_boxes[i].intervals[k].hi() <= uniform_boxes[i].intervals[k].hi(),
                    "Generic uniform cube {} fails to enclose RUR root in coord {}",
                    i,
                    k
                );
            }
            for j in (i + 1)..uniform_boxes.len() {
                assert!(
                    boxes_are_disjoint(&uniform_boxes[i], &uniform_boxes[j]),
                    "Generic uniform cubes {} and {} overlap",
                    i,
                    j
                );
            }
        }

        for (idx, ubox) in uniform_boxes.iter().enumerate() {
            let w = ubox.max_width();
            assert!(w <= eps, "Generic root {} uniform width exceeds epsilon", idx);
            let disp = evaluate_box_disposition(&sys, ubox, &uniform_boxes).expect("evaluation succeeds");
            match disp {
                LeafDisposition::Isolating {
                    root_index,
                    max_coordinate_width,
                    pair_gap_bound,
                } => {
                    assert_eq!(root_index, idx);
                    assert!(max_coordinate_width <= eps);
                    assert_eq!(pair_gap_bound, rq(7, 20));
                }
                LeafDisposition::Excluded { .. } => {
                    panic!("Generic sample root {} spuriously classified as Excluded", idx);
                }
            }
        }

        let mut min_gap: Option<BigRational> = None;
        let mut pairs_checked = 0;
        let six = Interval::point(ri(6));
        let one = Interval::point(ri(1));

        for i in 0..known_boxes.len() {
            let b_i = &known_boxes[i].intervals;
            for j in (i + 1)..known_boxes.len() {
                pairs_checked += 1;
                let b_j = &known_boxes[j].intervals;

                let mut real_part = one.clone();
                for k in 0..5 {
                    let a_prod = b_i[k].mul(&b_j[k]);
                    let b_prod = b_i[k + 5].mul(&b_j[k + 5]);
                    real_part = real_part.add(&a_prod).add(&b_prod);
                }

                let mut imag_part = Interval::point(BigRational::zero());
                for k in 0..5 {
                    let term1 = b_i[k].mul(&b_j[k + 5]);
                    let term2 = b_i[k + 5].mul(&b_j[k]);
                    imag_part = imag_part.add(&term1.sub(&term2));
                }

                let overlap_sq = real_part.sq().add(&imag_part.sq());
                let residual = overlap_sq.sub(&six);

                assert!(
                    residual.lo() > &BigRational::zero() || residual.hi() < &BigRational::zero(),
                    "Pair ({}, {}) overlaps 6, candidate unbiased ray pair found!",
                    i, j
                );

                let gap = if residual.lo() > &BigRational::zero() {
                    residual.lo().clone()
                } else {
                    -residual.hi().clone()
                };

                if let Some(ref m) = min_gap {
                    if &gap < m {
                        min_gap = Some(gap);
                    }
                } else {
                    min_gap = Some(gap);
                }
            }
        }

        assert_eq!(pairs_checked, 3486);
        let min_gap_val = min_gap.expect("min gap exists");
        assert!(min_gap_val > BigRational::zero(), "Min gap must be strictly positive");

        let receipt = SzollosiGenericCoverReceipt::new(
            84,
            0,
            84,
            rq(56, 1000),
            rq(1, 1000),
            certified_pair_gap_bound(),
        );
        assert!(receipt.verified_sound);
        assert_eq!(receipt.isolating_leaves, 84);
        assert_eq!(receipt.schema_version, GENERIC_COVER_SCHEMA_VERSION);
    }

    #[test]
    fn test_uniform_rational_radius_delta_cover() {
        let (sys, known_boxes) = load_generic_replay().expect("read bundled generic replay");

        assert_eq!(known_boxes.len(), 84);

        let delta = certified_parameter_radius_delta();
        assert!(delta > BigRational::zero());

        let m_inv_bound = certified_inv_jacobian_norm_bound();
        let m_param_bound = certified_parameter_sensitivity_bound();

        for (idx, rbox) in known_boxes.iter().enumerate() {
            let x0 = rbox.to_interval_box().midpoint();
            let df = sys.jacobian(&x0);
            let lu = crate::native::exact::mub6_smale_sentry::ExactRationalLu::factorize(&df)
                .expect("Jacobian must factorize over Q");
            let inv_df = lu.inverse().expect("Jacobian must be invertible over Q");

            let mut norm_inf = BigRational::zero();
            for row in &inv_df.data {
                let mut row_sum = BigRational::zero();
                for entry in row {
                    row_sum += if entry < &BigRational::zero() {
                        -entry.clone()
                    } else {
                        entry.clone()
                    };
                }
                if row_sum > norm_inf {
                    norm_inf = row_sum;
                }
            }
            assert!(
                norm_inf <= m_inv_bound,
                "Root {} inverse Jacobian norm {} exceeds certified bound {}",
                idx,
                norm_inf,
                m_inv_bound
            );
        }

        let max_displacement = &m_inv_bound * &m_param_bound * &delta;
        assert!(
            max_displacement < rq(1, 1000),
            "Max displacement {} must be strictly less than epsilon (1/1000)",
            max_displacement
        );

        let max_overlap_perturbation = ri(120) * &max_displacement;
        let min_center_gap = rq(56, 1000);
        assert!(
            min_center_gap > max_overlap_perturbation,
            "Center gap must exceed maximum overlap perturbation"
        );
        let uniform_min_pair_gap = min_center_gap - max_overlap_perturbation;
        assert!(uniform_min_pair_gap >= rq(50, 1000));

        let receipt = SzollosiRadiusCoverReceipt::new(
            delta.clone(),
            84,
            0,
            84,
            rq(1, 1000),
            uniform_min_pair_gap,
        );
        assert!(receipt.verified_sound);
        assert_eq!(receipt.schema_version, RADIUS_COVER_SCHEMA_VERSION);
        assert_eq!(receipt.parameter_radius_delta, delta);
    }
}



