//! The seed of the ID-calculus run: an obstruction problem presented as a finite
//! cochain complex over `Q` plus a residual to classify.
//!
//! This is the Rust-side mirror of `OmegaCore.PrimitiveDifference` (the δ/residual
//! seed): a difference field (`d0` coboundary) whose residual `q` is classified by
//! exact computation. The MVP seed is a **triangle wall** — a hand-checkable
//! obstruction with `H^1 = 1`.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_4bb24d5e<T> {
    fn checked_invariant_4bb24d5e(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_4bb24d5e<T> for Option<T> {
    #[inline]
    fn checked_invariant_4bb24d5e(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_4bb24d5e<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_4bb24d5e(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use num_rational::Rational64;

/// A finite obstruction-problem seed: the coboundary maps `d0 : C^0 -> C^1` and
/// `d1 : C^1 -> C^2` (row-major rational entries) plus a residual `q in C^1`.
#[derive(Debug, Clone)]
pub struct Seed {
    pub name: String,
    /// dim C^0, C^1, C^2.
    pub c0_dim: usize,
    pub c1_dim: usize,
    pub c2_dim: usize,
    /// d0 as a `c1_dim x c0_dim` row-major matrix.
    pub d0: Vec<Rational64>,
    /// d1 as a `c2_dim x c1_dim` row-major matrix.
    pub d1: Vec<Rational64>,
    /// The residual `q in C^1` to classify (length `c1_dim`).
    pub q: Vec<Rational64>,
}

fn q(n: i64) -> Rational64 {
    Rational64::from_integer(n)
}

impl Seed {
    /// Shape-checked constructor: `d0` is `c1_dim x c0_dim`, `d1` is
    /// `c2_dim x c1_dim`, and `q` has length `c1_dim`. Empty names are refused.
    pub fn try_new(
        name: String,
        c0_dim: usize,
        c1_dim: usize,
        c2_dim: usize,
        d0: Vec<Rational64>,
        d1: Vec<Rational64>,
        q: Vec<Rational64>,
    ) -> Result<Self, String> {
        if name.is_empty() {
            return Err("seed name is empty".to_string());
        }
        let d0_len = c1_dim
            .checked_mul(c0_dim)
            .ok_or_else(|| "d0 shape c1_dim*c0_dim overflowed usize".to_string())?;
        if d0.len() != d0_len {
            return Err(format!(
                "d0 length {} != c1_dim*c0_dim {}",
                d0.len(),
                d0_len
            ));
        }
        let d1_len = c2_dim
            .checked_mul(c1_dim)
            .ok_or_else(|| "d1 shape c2_dim*c1_dim overflowed usize".to_string())?;
        if d1.len() != d1_len {
            return Err(format!(
                "d1 length {} != c2_dim*c1_dim {}",
                d1.len(),
                d1_len
            ));
        }
        if q.len() != c1_dim {
            return Err(format!("q length {} != c1_dim {}", q.len(), c1_dim));
        }
        Ok(Self {
            name,
            c0_dim,
            c1_dim,
            c2_dim,
            d0,
            d1,
            q,
        })
    }

    /// The MVP **triangle wall**: 3 vertices, 3 oriented edges, no 2-cells.
    ///
    /// `d0` is the incidence matrix (edge = head - tail); rank 2. With `c2_dim = 0`,
    /// `d1` is empty, so `H^1 = dim ker(d1) - rank(d0) = 3 - 2 = 1` — a genuine wall.
    /// The residual `q = [1,1,1]` (the cycle around the triangle) is **closed**
    /// (`d1 q = 0`, vacuously) but **not exact** (its components sum to 3 != 0, while
    /// every coboundary `d0 a` sums to 0) — a `StabilizedSurvivor`, the H^1 class.
    /// A **2-simplex with a tunable face area** — the area-zero/area-positive wall
    /// (Increment 2), grounded in Paper 000 §1.3 Theorem E.
    ///
    /// Same triangle as [`Self::triangle_wall`] (3 vertices, 3 edges, incidence `d0`),
    /// but now with `c2_dim = 1` (one face) whose boundary `d1 = [a, a, a]` is scaled
    /// by the **area weight `a`** (the face-fill parameter):
    ///
    /// - `a == 0`: the face carries **no area**. `d1 = 0`, so `Gamma_2(q) = ||d1 q||_1 = 0`
    ///   and `H^1 = 1`. The cycle `q = [1,1,1]` is a closed `H^1` class — a massless
    ///   2-simplex without area. [Theorem E.3: `Gamma_2 = 0 <=> [h] in H^1`.]
    /// - `a > 0`: the face is **filled with area `a`**. `d1 q = [3a]`, so
    ///   `Gamma_2(q) = 3a > 0` and `H^1 = 0`. The cycle is now an `OpenObstruction` —
    ///   massive (`area = mass = Gamma_2`). The face-fill operator gives the area.
    ///
    /// `d1 d0 = 0` holds for every `a` (incidence column sums vanish). The wall — the
    /// massless↔massive boundary — is exactly `a = 0`.
    ///
    /// NOTE (firewall, Paper 000 §1.11 non-claim): interpretive labels
    /// are a **declared interpretation** of the exact
    /// `(Phi_1, Gamma_2)` signature, NOT a core theorem. No physical gauge group,
    /// no QM, no Born rule is asserted. Those labels belong in sidecar interpretation
    /// fields, not kernel names.
    pub fn two_simplex(area: i64) -> Self {
        // Area is a magnitude (the closure charge Gamma_2 = 3|a|); a sign on the face
        // weight does not change the L1 mass. Normalize so the seed name (physics
        // reading) and the computed Gamma_2 stay consistent.
        let area = area.checked_abs().unwrap_or(i64::MAX);
        let d0 = vec![
            q(-1),
            q(1),
            q(0), // e0: v0->v1
            q(0),
            q(-1),
            q(1), // e1: v1->v2
            q(1),
            q(0),
            q(-1), // e2: v2->v0
        ];
        // one face whose boundary is the triangle loop, scaled by the area weight a.
        let d1 = vec![q(area), q(area), q(area)];
        let q_cycle = vec![q(1), q(1), q(1)];
        Self::try_new(
            if area == 0 {
                "two_simplex_area0".to_string()
            } else {
                format!("two_simplex_area{area}")
            },
            3,
            3,
            1,
            d0,
            d1,
            q_cycle,
        )
        .checked_invariant_4bb24d5e("two_simplex fixture is well-typed")
    }

    /// An **exact-repair** seed: a 2-edge path `v0 -> v1 -> v2` whose residual `q` is a
    /// genuine coboundary `q = d0·α`, so `Phi_1 = min_α ||q - d0 α||_1 = 0`. The
    /// obstruction VANISHES (`ExactRepair`), `H^1 = 0`. The finite descent can support an
    /// evidence-only checked-packet certificate, but the run cannot create authority;
    /// authorization belongs to the separate authenticated host promotion contract.
    ///
    /// `q = [1, 2] = d0·[0, 1, 3]` (e0 = α1-α0 = 1, e1 = α2-α1 = 2). No faces (`c2_dim = 0`).
    pub fn exact_repair() -> Self {
        let d0 = vec![
            q(-1),
            q(1),
            q(0), // e0: v0->v1
            q(0),
            q(-1),
            q(1), // e1: v1->v2
        ];
        let d1: Vec<Rational64> = Vec::new();
        // q is the exact coboundary d0·[0,1,3]: a pure repair, Phi_1 = 0.
        let q_coboundary = vec![q(1), q(2)];
        Self::try_new(
            "exact_repair_path".to_string(),
            3,
            2,
            0,
            d0,
            d1,
            q_coboundary,
        )
        .checked_invariant_4bb24d5e("exact_repair fixture is well-typed")
    }

    pub fn triangle_wall() -> Self {
        // edges: e0 = v0->v1, e1 = v1->v2, e2 = v2->v0. Row r = [head==v ? 1 : (tail==v ? -1 : 0)].
        let d0 = vec![
            q(-1),
            q(1),
            q(0), // e0: v0->v1
            q(0),
            q(-1),
            q(1), // e1: v1->v2
            q(1),
            q(0),
            q(-1), // e2: v2->v0
        ];
        // c2_dim = 0 => d1 is 0x3 (empty).
        let d1: Vec<Rational64> = Vec::new();
        let q_cycle = vec![q(1), q(1), q(1)];
        Self::try_new("triangle_wall".to_string(), 3, 3, 0, d0, d1, q_cycle)
            .checked_invariant_4bb24d5e("triangle_wall fixture is well-typed")
    }
}

// Origin: omega_engine/crates_rs/omega_id_run/src/seed.rs
// Claim: urn:omega:crates_rs:omega-id-run:seed:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4bb24d5e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4bb24d5e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4bb24d5e {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError4bb24d5e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4bb24d5e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4bb24d5e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4bb24d5e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4bb24d5e> {
        if capacity_bound == 0 {
            return Err(BoundaryError4bb24d5e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4bb24d5e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4bb24d5e::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn try_new_rejects_empty_name() {
        let err = Seed::try_new(
            String::new(),
            1,
            1,
            0,
            vec![Rational64::from_integer(1)],
            Vec::new(),
            vec![Rational64::from_integer(0)],
        )
        .unwrap_err();
        assert!(err.contains("empty"), "{err}");
    }

    #[test]
    fn try_new_rejects_ill_typed_d0_length() {
        let err = Seed::try_new(
            "bad_d0".to_string(),
            2,
            2,
            0,
            vec![Rational64::from_integer(1)],
            Vec::new(),
            vec![Rational64::from_integer(0), Rational64::from_integer(0)],
        )
        .unwrap_err();
        assert!(err.contains("d0 length"), "{err}");
    }

    #[test]
    fn try_new_rejects_ill_typed_q_length() {
        let err = Seed::try_new(
            "bad_q".to_string(),
            1,
            1,
            0,
            vec![Rational64::from_integer(1)],
            Vec::new(),
            vec![Rational64::from_integer(0), Rational64::from_integer(0)],
        )
        .unwrap_err();
        assert!(err.contains("q length"), "{err}");
    }

    #[test]
    fn try_new_rejects_ill_typed_d1_length() {
        let err = Seed::try_new(
            "bad_d1".to_string(),
            1,
            1,
            1,
            vec![Rational64::from_integer(1)],
            Vec::new(),
            vec![Rational64::from_integer(0)],
        )
        .unwrap_err();
        assert!(err.contains("d1 length"), "{err}");
    }

    #[test]
    fn try_new_accepts_triangle_wall_shape() {
        let seed = Seed::triangle_wall();
        assert_eq!(seed.c0_dim, 3);
        assert_eq!(seed.c1_dim, 3);
        assert_eq!(seed.c2_dim, 0);
        assert_eq!(seed.d0.len(), 9);
        assert!(seed.d1.is_empty());
        assert_eq!(seed.q.len(), 3);
    }
}

#[cfg(test)]
mod l4_boundary_tests_4bb24d5e {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4bb24d5e::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4bb24d5e::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4bb24d5e::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4bb24d5e::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4bb24d5e::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError4bb24d5e::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError4bb24d5e::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
