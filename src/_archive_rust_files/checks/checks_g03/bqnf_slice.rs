//! Boundary-quotient slice (DER-10000..DER-10012): the executable side of
//! fm/lean/Math/SnfRetirement/BqnfSlice.lean and lean4/SnfRetirement/ExternalBqnf.lean.
//!
//! Integer cochains on oriented arrows of a finite vertex set: the coboundary
//! `d0`, the repair residual, the 3-cycle circulation, `d1` on a declared face
//! and on a filled triangle, grouped sums, the scalar-mean counterexample, the
//! (SUM, COUNT) report and the return routes. Every arithmetic step is checked;
//! overflow is a refusal (`BqnfError::Overflow`), never a wrapped value.

/// Refusal of a slice computation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BqnfError {
    /// An i64 operation overflowed.
    Overflow,
    /// A vertex index is outside the potential.
    VertexOutOfRange,
    /// The three arrows do not chain head to tail.
    NotADeclaredFace,
}

/// An oriented arrow between two vertex indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub src: usize,
    pub tgt: usize,
}

fn at(alpha: &[i64], v: usize) -> Result<i64, BqnfError> {
    alpha.get(v).copied().ok_or(BqnfError::VertexOutOfRange)
}

fn sub(x: i64, y: i64) -> Result<i64, BqnfError> {
    x.checked_sub(y).ok_or(BqnfError::Overflow)
}

fn add(x: i64, y: i64) -> Result<i64, BqnfError> {
    x.checked_add(y).ok_or(BqnfError::Overflow)
}

/// Coboundary of a potential on one arrow: alpha(tgt) - alpha(src).
pub fn d0(alpha: &[i64], a: Arrow) -> Result<i64, BqnfError> {
    sub(at(alpha, a.tgt)?, at(alpha, a.src)?)
}

/// Repair residual of the cochain value `omega_a` on `a` against `alpha`
/// (the source repair_op): omega_a - d0 alpha a.
pub fn residual(alpha: &[i64], omega_a: i64, a: Arrow) -> Result<i64, BqnfError> {
    sub(omega_a, d0(alpha, a)?)
}

/// The three arrows a->b, b->c, c->a of the oriented 3-cycle on vertices 0, 1, 2.
pub const CYCLE3: [Arrow; 3] = [
    Arrow { src: 0, tgt: 1 },
    Arrow { src: 1, tgt: 2 },
    Arrow { src: 2, tgt: 0 },
];

/// Circulation of a cochain on the 3-cycle: omega(a->b) + omega(b->c) + omega(c->a).
pub fn circulation3(omega: impl Fn(Arrow) -> i64) -> Result<i64, BqnfError> {
    add(add(omega(CYCLE3[0]), omega(CYCLE3[1]))?, omega(CYCLE3[2]))
}

/// Whether some potential on {0, 1, 2} with values in `-bound..=bound` makes the
/// residual zero on all three cycle arrows. Exhaustive search, used to cross-check
/// `nonzero_circulation_rules_out_potential` on small boxes.
pub fn potential_repairs_cycle(omega: [i64; 3], bound: i64) -> Result<bool, BqnfError> {
    for x in -bound..=bound {
        for y in -bound..=bound {
            for z in -bound..=bound {
                let alpha = [x, y, z];
                let mut all_zero = true;
                for (i, a) in CYCLE3.iter().enumerate() {
                    if residual(&alpha, omega[i], *a)? != 0 {
                        all_zero = false;
                        break;
                    }
                }
                if all_zero {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// A face declared by three arrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tri {
    pub a01: Arrow,
    pub a12: Arrow,
    pub a20: Arrow,
}

/// Whether the three arrows chain head to tail and close.
pub fn is_declared_face(t: &Tri) -> bool {
    t.a01.tgt == t.a12.src && t.a12.tgt == t.a20.src && t.a20.tgt == t.a01.src
}

/// d1 on a face: the sum of the cochain over its three arrows.
pub fn d1(omega: impl Fn(Arrow) -> i64, t: &Tri) -> Result<i64, BqnfError> {
    add(add(omega(t.a01), omega(t.a12))?, omega(t.a20))
}

/// d1 (d0 alpha) on a face, refused unless the face is declared (chained and closed).
pub fn d1_d0_on_declared_face(alpha: &[i64], t: &Tri) -> Result<i64, BqnfError> {
    if !is_declared_face(t) {
        return Err(BqnfError::NotADeclaredFace);
    }
    add(add(d0(alpha, t.a01)?, d0(alpha, t.a12)?)?, d0(alpha, t.a20)?)
}

/// Alternating d1 on a filled triangle (v0, v1, v2):
/// g(v1->v2) - g(v0->v2) + g(v0->v1).
pub fn d1_triangle(g: impl Fn(Arrow) -> i64, v0: usize, v1: usize, v2: usize) -> Result<i64, BqnfError> {
    add(
        sub(g(Arrow { src: v1, tgt: v2 }), g(Arrow { src: v0, tgt: v2 }))?,
        g(Arrow { src: v0, tgt: v1 }),
    )
}

/// Sum of the amounts of the rows labelled `region`.
pub fn group_sum(rows: &[(&str, i64)], region: &str) -> Result<i64, BqnfError> {
    rows.iter()
        .filter(|(g, _)| *g == region)
        .try_fold(0_i64, |acc, (_, x)| add(acc, *x))
}

/// A mean as an unreduced ratio num / den with den > 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeanRatio {
    pub num: i64,
    pub den: u64,
}

impl MeanRatio {
    /// Cross-multiplied equality of two ratios, in i128 so it cannot overflow.
    pub fn eqv(&self, other: &MeanRatio) -> bool {
        i128::from(self.num) * i128::from(other.den) == i128::from(other.num) * i128::from(self.den)
    }
}

/// The (SUM, COUNT) report of a history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SumCount {
    pub sum: i64,
    pub count: u64,
}

/// The (SUM, COUNT) report of a list of values.
pub fn report(xs: &[i64]) -> Result<SumCount, BqnfError> {
    let sum = xs.iter().try_fold(0_i64, |acc, x| add(acc, *x))?;
    Ok(SumCount { sum, count: xs.len() as u64 })
}

/// The scalar mean of a nonempty history as a ratio.
pub fn mean(xs: &[i64]) -> Result<Option<MeanRatio>, BqnfError> {
    let r = report(xs)?;
    Ok(if r.count == 0 { None } else { Some(MeanRatio { num: r.sum, den: r.count }) })
}

pub fn apply_insert(st: SumCount, v: i64) -> Result<SumCount, BqnfError> {
    Ok(SumCount { sum: add(st.sum, v)?, count: st.count.checked_add(1).ok_or(BqnfError::Overflow)? })
}

pub fn apply_update(st: SumCount, v_old: i64, v_new: i64) -> Result<SumCount, BqnfError> {
    Ok(SumCount { sum: add(st.sum, sub(v_new, v_old)?)?, count: st.count })
}

/// Deleting from an empty report is refused (`Ok(None)`).
pub fn apply_delete(st: SumCount, v: i64) -> Result<Option<SumCount>, BqnfError> {
    if st.count == 0 {
        return Ok(None);
    }
    Ok(Some(SumCount { sum: sub(st.sum, v)?, count: st.count - 1 }))
}

/// Return route of the BQNF decision procedure. `RepairExact` carries a
/// potential on the 3-cycle, as in the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReturnRoute {
    Preserve,
    RepairExact([i64; 3]),
    RetainRemainder(i64),
    ExtendedRegime,
    UnresolvedResidual,
}

/// The same branch order as `route_transition` in ExternalBqnf.lean.
pub fn route_transition(has_defect: bool, circ: i64, has_extension: bool) -> ReturnRoute {
    if !has_defect {
        ReturnRoute::Preserve
    } else if circ == 0 {
        ReturnRoute::UnresolvedResidual
    } else if has_extension {
        ReturnRoute::ExtendedRegime
    } else {
        ReturnRoute::RetainRemainder(circ)
    }
}

/// The balanced defect: 1 on 0->1, -1 on 1->2, 0 elsewhere.
pub fn balanced_defect(a: Arrow) -> i64 {
    match (a.src, a.tgt) {
        (0, 1) => 1,
        (1, 2) => -1,
        _ => 0,
    }
}

/// The potential 0, 1, 0 that repairs the balanced defect on the cycle arrows.
pub const BALANCED_POTENTIAL: [i64; 3] = [0, 1, 0];
