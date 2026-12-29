//! Affine Born readout, a 2-adic check on 2a^2 = b^2, the Pythagorean phase (3+4i)/5,
//! complex structures on Q^2, and L1 versus squared-L2 replica additivity.
//!
//! Port of `code/python/src/wdp/quantum_foundations.py` (reconstructed from the Python).
//! Every function evaluates its fixture or input exactly; none proves a general law.
//! AuthorityEffect: None.

use num_traits::{One, Signed, Zero};

use super::core_types::{invalid, rat, require_square, rint, GaussianRational, Matrix, Outcome, Rat};

/// p_lambda(rho, E) = lambda tr(rho E) + (1 - lambda) tr(E) / dim, for lambda in [0, 1].
pub fn born_affine_readout(rho: &[Vec<Rat>], effect_e: &[Vec<Rat>], lam: &Rat) -> Outcome<Rat> {
    if lam.is_negative() || lam > &Rat::one() {
        return Err(invalid(format!(
            "Deformation parameter lambda must lie in [0, 1]: {lam}"
        )));
    }
    let dim = require_square(rho, "rho")?;
    if require_square(effect_e, "effect_e")? != dim {
        return Err(invalid("rho and effect_e must have the same dimension"));
    }
    let mut tr_rho_e = Rat::zero();
    for i in 0..dim {
        for k in 0..dim {
            tr_rho_e += &rho[i][k] * &effect_e[k][i];
        }
    }
    let tr_e = (0..dim).fold(Rat::zero(), |acc, i| acc + &effect_e[i][i]);
    Ok(lam * tr_rho_e + (Rat::one() - lam) * (tr_e / rint(dim as i64)))
}

/// Result of [`verify_born_nonselection`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BornNonselection {
    pub p_standard_born: Rat,
    pub p_deformed_half: Rat,
    pub standard_repeatable: bool,
    pub deformed_nonselection: bool,
}

/// For rho = E = |0><0| on a qubit: lambda = 1 gives 1, lambda = 1/2 gives 3/4.
pub fn verify_born_nonselection() -> Outcome<BornNonselection> {
    let p0: Matrix = vec![vec![rint(1), rint(0)], vec![rint(0), rint(0)]];
    let p_std = born_affine_readout(&p0, &p0, &rint(1))?;
    let p_half = born_affine_readout(&p0, &p0, &rat(1, 2))?;
    Ok(BornNonselection {
        standard_repeatable: p_std == rint(1),
        deformed_nonselection: p_half != rint(1) && p_half == rat(3, 4),
        p_standard_born: p_std,
        p_deformed_half: p_half,
    })
}

/// For nonzero a, b: whether 2 a^2 != b^2. Returns false when a or b is zero.
pub fn verify_2adic_hadamard_obstruction(a: i64, b: i64) -> bool {
    if a == 0 || b == 0 {
        return false;
    }
    let (a, b) = (a as i128, b as i128);
    2 * a * a != b * b
}

/// The unit u = (3 + 4i)/5; refuses if its norm is not 1.
pub fn pythagorean_phase_unit() -> Outcome<GaussianRational> {
    let u = GaussianRational::new(rat(3, 5), rat(4, 5));
    if u.norm_sq() != Rat::one() {
        return Err(invalid("Pythagorean phase does not have unit norm"));
    }
    Ok(u)
}

/// (3 + 4i)^n reduced mod 5 in Z[i], by repeated multiplication; refuses n < 1.
pub fn pythagorean_power_mod5(n: i64) -> Outcome<(i64, i64)> {
    if n < 1 {
        return Err(invalid(format!("Exponent n must be >= 1: {n}")));
    }
    let (mut re, mut im) = (3i64, 4i64);
    for _ in 1..n {
        let next_re = (3 * re - 4 * im).rem_euclid(5);
        let next_im = (4 * re + 3 * im).rem_euclid(5);
        re = next_re;
        im = next_im;
    }
    Ok((re, im))
}

/// The two matrices J = [[0, -1], [1, 0]] and -J. Callers can check J^2 = -I and J^T J = I.
pub fn orthogonal_complex_structures_q2() -> (Matrix, Matrix) {
    let j_pos = vec![vec![rint(0), rint(-1)], vec![rint(1), rint(0)]];
    let j_neg = vec![vec![rint(0), rint(1)], vec![rint(-1), rint(0)]];
    (j_pos, j_neg)
}

/// Result of [`verify_replica_l1_vs_l2sq_additivity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplicaAdditivity {
    pub l1_disjoint_additive: bool,
    pub l2sq_disjoint_additive: bool,
    pub l1_degree_one_homogeneous: bool,
    pub l2sq_fails_degree_one: bool,
}

/// On x = (3, 4), y = (5, 12) and scale k = 2: L1 and squared L2 both add over the
/// disjoint union (x, y); L1 scales by k, squared L2 by k^2.
pub fn verify_replica_l1_vs_l2sq_additivity() -> ReplicaAdditivity {
    let x = [rint(3), rint(4)];
    let y = [rint(5), rint(12)];
    let joint: Vec<Rat> = x.iter().chain(y.iter()).cloned().collect();
    let l1 = |v: &[Rat]| v.iter().fold(Rat::zero(), |a, t| a + t.abs());
    let l2sq = |v: &[Rat]| v.iter().fold(Rat::zero(), |a, t| a + t * t);
    let k = rint(2);
    let scaled: Vec<Rat> = x.iter().map(|v| &k * v).collect();
    ReplicaAdditivity {
        l1_disjoint_additive: l1(&joint) == l1(&x) + l1(&y),
        l2sq_disjoint_additive: l2sq(&joint) == l2sq(&x) + l2sq(&y),
        l1_degree_one_homogeneous: l1(&scaled) == &k * l1(&x),
        l2sq_fails_degree_one: l2sq(&scaled) != &k * l2sq(&x)
            && l2sq(&scaled) == &k * &k * l2sq(&x),
    }
}
