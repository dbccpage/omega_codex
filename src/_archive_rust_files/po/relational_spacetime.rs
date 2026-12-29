//! Codimension-2 "bones" of a simplicial complex, a deficit sum over supplied
//! dihedral values, projection friction (the degree-0 obstruction distance),
//! integer quaternions with a plaquette product, and two fixed checks.
//!
//! Ported from `code/python/src/po/relational_spacetime.py` (omega_codex,
//! 2026-11-12). Reconstructed. Related but not reused: anomalon
//! `omega_engine/crates_rs/omega_general_relativity/src/regge_deficit_holonomy.rs`
//! and `omega_lie_theory/src/su2.rs` (anomalon cdbd787a9f) work with declared
//! rational turns and exact SU(2); the Python works with unscaled "angle"
//! numbers and integer quaternions, so its behaviour is reproduced directly.
//!
//! The dihedral values and `total_cycle` are caller-supplied rationals (the
//! Python tests use `2` for a full turn); no geometry is computed.
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

use super::core_types::{Outcome, RefusalCode, Refused};
use super::dual_certifier::solve_projection_obstruction;
use super::simplicial::{Simplex, SimplicialComplex};

/// A simplicial complex read without coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationalSpacetimeComplex {
    pub complex: SimplicialComplex,
}

impl RelationalSpacetimeComplex {
    pub fn new(complex: SimplicialComplex) -> Self {
        Self { complex }
    }

    /// Simplices of dimension `max_dim - 2` (empty when `max_dim < 2`).
    pub fn codimension_2_bones(&self) -> Vec<Simplex> {
        let top = self.complex.max_dim();
        if top < 2 {
            return Vec::new();
        }
        self.complex.simplices_of_dim(top - 2)
    }

    /// Top-dimensional simplices containing every vertex of `bone`.
    pub fn bone_incident_simplices(&self, bone: &[i64]) -> Vec<Simplex> {
        self.complex
            .simplices_of_dim(self.complex.max_dim())
            .into_iter()
            .filter(|s| bone.iter().all(|v| s.contains(v)))
            .collect()
    }

    /// `total_cycle - sum` of the supplied values on incident top simplices;
    /// incident simplices without a value contribute nothing.
    pub fn evaluate_deficit_holonomy(
        &self,
        bone: &[i64],
        dihedral_angles: &BTreeMap<Simplex, BigRational>,
        total_cycle: &BigRational,
    ) -> BigRational {
        let sum: BigRational = self
            .bone_incident_simplices(bone)
            .iter()
            .filter_map(|s| dihedral_angles.get(s))
            .sum();
        total_cycle - sum
    }

    /// `min_f ||c - d_0 f||_{1,w}`, the certified distance of an edge cochain
    /// to vertex coboundaries. Refusals pass through from
    /// [`solve_projection_obstruction`].
    pub fn projection_friction(
        &self,
        cochain: &[BigRational],
        weights: Option<&[BigRational]>,
    ) -> Outcome<BigRational> {
        let d0 = self.complex.coboundary_matrix(0);
        Ok(solve_projection_obstruction(&d0, cochain, weights)?.primal_value)
    }
}

/// Integer quaternion `q0 + q1 i + q2 j + q3 k`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Quat {
    pub q0: BigInt,
    pub q1: BigInt,
    pub q2: BigInt,
    pub q3: BigInt,
}

impl Quat {
    pub fn new(q0: i64, q1: i64, q2: i64, q3: i64) -> Self {
        Self {
            q0: q0.into(),
            q1: q1.into(),
            q2: q2.into(),
            q3: q3.into(),
        }
    }

    pub fn one() -> Self {
        Self::new(1, 0, 0, 0)
    }
    pub fn qi() -> Self {
        Self::new(0, 1, 0, 0)
    }
    pub fn qj() -> Self {
        Self::new(0, 0, 1, 0)
    }
    pub fn qk() -> Self {
        Self::new(0, 0, 0, 1)
    }

    pub fn neg(&self) -> Self {
        Self {
            q0: -&self.q0,
            q1: -&self.q1,
            q2: -&self.q2,
            q3: -&self.q3,
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            q0: self.q0.clone(),
            q1: -&self.q1,
            q2: -&self.q2,
            q3: -&self.q3,
        }
    }

    /// Hamilton product.
    pub fn mul(&self, o: &Self) -> Self {
        let (a0, a1, a2, a3) = (&self.q0, &self.q1, &self.q2, &self.q3);
        let (b0, b1, b2, b3) = (&o.q0, &o.q1, &o.q2, &o.q3);
        Self {
            q0: a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            q1: a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            q2: a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            q3: a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        }
    }

    pub fn norm_sq(&self) -> BigInt {
        &self.q0 * &self.q0 + &self.q1 * &self.q1 + &self.q2 * &self.q2 + &self.q3 * &self.q3
    }

    pub fn is_unit(&self) -> bool {
        self.norm_sq().is_one()
    }

    /// `2 q0`, the trace in the 2x2 complex representation.
    pub fn tr(&self) -> BigInt {
        BigInt::from(2) * &self.q0
    }

    /// `1 - q0`.
    pub fn curvature_defect(&self) -> BigInt {
        BigInt::one() - &self.q0
    }
}

/// `U0 U1 U2 U3`.
pub fn plaquette_holonomy(u0: &Quat, u1: &Quat, u2: &Quat, u3: &Quat) -> Quat {
    u0.mul(u1).mul(u2).mul(u3)
}

/// `i j i* j*`, which equals `-1`.
pub fn commutator_loop() -> Quat {
    let (i, j) = (Quat::qi(), Quat::qj());
    plaquette_holonomy(&i, &j, &i.conj(), &j.conj())
}

/// Result of [`verify_su2_plaquette_curvature`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Su2PlaquetteCheck {
    pub non_abelian: bool,
    pub commutator_holonomy: Quat,
    pub commutator_defect: BigInt,
    pub flat_defect: BigInt,
    pub gauge_invariant: bool,
}

/// Checks on fixed quaternions: `ij != ji`; `i j i* j* = -1` with defect 2;
/// and `g W g*` keeps that defect for the five units `1, i, j, k, -1`.
/// The Python returned "additivity" in its docstring but checked none; this
/// port checks exactly the three listed facts. Refuses `InvariantViolation`.
pub fn verify_su2_plaquette_curvature() -> Outcome<Su2PlaquetteCheck> {
    let (qi, qj, qk) = (Quat::qi(), Quat::qj(), Quat::qk());
    let viol = |m: &str| Refused::new(RefusalCode::InvariantViolation, m);
    let non_abelian = qi.mul(&qj) != qj.mul(&qi);
    if !non_abelian {
        return Err(viol("Expected non-Abelian quaternion generators"));
    }
    let w = commutator_loop();
    let defect = w.curvature_defect();
    if w != Quat::new(-1, 0, 0, 0) || defect != BigInt::from(2) {
        return Err(viol("Commutator loop defect must equal 2"));
    }
    let gauges = [Quat::one(), qi, qj, qk, Quat::one().neg()];
    let gauge_invariant = gauges
        .iter()
        .all(|g| g.is_unit() && g.mul(&w).mul(&g.conj()).curvature_defect() == defect);
    if !gauge_invariant {
        return Err(viol("Gauge invariance failed on unit quaternions"));
    }
    Ok(Su2PlaquetteCheck {
        non_abelian,
        commutator_holonomy: w,
        commutator_defect: defect,
        flat_defect: Quat::one().curvature_defect(),
        gauge_invariant,
    })
}

/// Result of [`verify_regge_bianchi_operator_identity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReggeBianchiCheck {
    pub coboundaries: Vec<BigInt>,
}

/// Evaluate `r10(K123) - K023 + K013 - K012` at each sample `x`, where
/// `K_cba(v) = r_ba(r_cb(v)) - r_ca(v)` for six fixed integer maps and `K012`
/// is evaluated at `r32(x)`. Expanding the terms, the sum is
/// `r10(a - b) - r10(a) + r10(b)` with `a = r21 r32 x`, `b = r31 x`, which is
/// zero for every `x` because `r10(v) = 3v` is additive; the other five maps
/// may be affine. The function checks the samples and refuses
/// `InvariantViolation` if any is non-zero. (The Python labelled the result
/// "unconditional"; what the samples show is the identity at those points.)
pub fn verify_regge_bianchi_operator_identity(x_samples: &[i64]) -> Outcome<ReggeBianchiCheck> {
    let r10 = |v: &BigInt| BigInt::from(3) * v;
    let r21 = |v: &BigInt| BigInt::from(2) * v + 1;
    let r32 = |v: &BigInt| -v + 4;
    let r31 = |v: &BigInt| BigInt::from(5) * v - 2;
    let r20 = |v: &BigInt| BigInt::from(-4) * v + 3;
    let r30 = |v: &BigInt| BigInt::from(7) * v - 1;
    let mut out: Vec<BigInt> = Vec::with_capacity(x_samples.len());
    for &x in x_samples {
        let x = BigInt::from(x);
        let k123 = r21(&r32(&x)) - r31(&x);
        let k023 = r20(&r32(&x)) - r30(&x);
        let k013 = r10(&r31(&x)) - r30(&x);
        let y = r32(&x);
        let k012 = r10(&r21(&y)) - r20(&y);
        out.push(r10(&k123) - k023 + k013 - k012);
    }
    if out.iter().any(|c| !c.is_zero()) {
        return Err(Refused::new(
            RefusalCode::InvariantViolation,
            "Regge operator coboundary failed to vanish",
        ));
    }
    Ok(ReggeBianchiCheck { coboundaries: out })
}

/// The Python default samples.
pub const DEFAULT_REGGE_SAMPLES: [i64; 5] = [-2, 0, 1, 3, 7];
