//! Canonical finite exact MUB systems and Wootters–Fields linear inversion.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f0237f04;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f0237f04<T> = std::result::Result<T, BoundaryError_f0237f04>;
#[path = "mub/algebra.rs"]
pub mod algebra;
#[path = "mub/carrier.rs"]
pub mod carrier;
#[path = "mub/char_two.rs"]
pub mod char_two;
#[path = "mub/char_two_weyl_board.rs"]
pub mod char_two_weyl_board;
#[path = "mub/composite.rs"]
pub mod composite;
#[path = "mub/composite_completion_gate.rs"]
pub mod composite_completion_gate;
#[path = "mub/odd_prime.rs"]
pub mod odd_prime;
#[path = "mub/odd_prime_power_controls.rs"]
pub mod odd_prime_power_controls;
#[path = "mub/odd_prime_power_weyl.rs"]
pub mod odd_prime_power_weyl;
#[path = "mub/prime_controls.rs"]
pub mod prime_controls;
#[path = "mub/odd_prime_weyl.rs"]
pub mod odd_prime_weyl;
#[path = "mub/odd_prime_gauss_certificate_gate.rs"]
pub mod odd_prime_gauss_certificate_gate;
#[path = "mub/odd_prime_power_field_theorem_gate.rs"]
pub mod odd_prime_power_field_theorem_gate;
#[path = "mub/odd_prime_power_parametric_gate.rs"]
pub mod odd_prime_power_parametric_gate;
#[path = "mub/projector_algebra.rs"]
pub mod projector_algebra;
#[path = "mub/spectral_lift.rs"]
pub mod spectral_lift;
#[path = "mub/hilbert_transport.rs"]
pub mod hilbert_transport;
#[path = "mub/gtmur_projector_ledger.rs"]
pub mod gtmur_projector_ledger;
#[path = "mub/d10_controls.rs"]
pub mod d10_controls;
#[path = "mub/finite_projector_control.rs"]
pub mod finite_projector_control;
#[path = "mub/dimension_stratification.rs"]
pub mod dimension_stratification;
#[path = "mub/composite_controls.rs"]
pub mod composite_controls;
#[path = "mub/composite_tensor_family_gate.rs"]
pub mod composite_tensor_family_gate;
#[path = "mub/prime_power_gtmur_boundary.rs"]
pub mod prime_power_gtmur_boundary;
#[path = "mub/non_cyclic_falser.rs"]
pub mod non_cyclic_falser;
use algebra::{verify_mub_projector_algebra, ProjectorAlgebraReport, ProjectorAlgebraStatus};
use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::exact_field::{
    involution::{adjoint, Involution},
    matrix,
};
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::{rq, Rational};
use engine_number_theory::scalar::RationalEmbedding;
use serde::{Deserialize, Serialize};
/// Error returned when linear inversion state tomography cannot be performed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum MubTomographyError {
    /// Full state tomography requires a complete MUB system with d + 1 bases.
    IncompleteBasisSystem {
        dimension: usize,
        bases_count: usize,
        expected: usize,
    },
    /// The number of probability distributions does not match the number of bases.
    BasisCountMismatch {
        bases_count: usize,
        probs_count: usize,
    },
    /// Outcome count in a basis does not match state dimension d.
    OutcomeCountMismatch {
        basis_index: usize,
        dimension: usize,
        outcomes_count: usize,
    },
}

impl std::fmt::Display for MubTomographyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::IncompleteBasisSystem {
                dimension,
                bases_count,
                expected,
            } => {
                write!(
                    f,
                    "Incomplete basis system: full-state tomography in d={} requires {} bases, got {}",
                    dimension, expected, bases_count
                )
            }
            Self::BasisCountMismatch {
                bases_count,
                probs_count,
            } => {
                write!(
                    f,
                    "Basis count mismatch: MUB system has {} bases, but received {} probability vectors",
                    bases_count, probs_count
                )
            }
            Self::OutcomeCountMismatch {
                basis_index,
                dimension,
                outcomes_count,
            } => {
                write!(
                    f,
                    "Outcome count mismatch: basis {} has {} outcomes, expected dimension {}",
                    basis_index, outcomes_count, dimension
                )
            }
        }
    }
}

impl std::error::Error for MubTomographyError {}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MubSystem<C: RationalEmbedding + Involution> {
    pub dimension: usize,
    pub bases: Vec<Vec<BasicMatrix<C>>>,
}
impl<C: RationalEmbedding + Involution> MubSystem<C> {
    /// A declaration; it carries no certificate until its laws are checked.
    pub fn new(dimension: usize, bases: Vec<Vec<BasicMatrix<C>>>) -> Self {
        Self { dimension, bases }
    }
    pub fn try_new(dimension: usize, bases: Vec<Vec<BasicMatrix<C>>>) -> Result<Self, String> {
        let s = Self::new(dimension, bases);
        let r = s.verify_projector_algebra();
        if r.status != ProjectorAlgebraStatus::AlgebraVerified {
            return Err(r
                .error
                .unwrap_or_else(|| "invalid projector algebra".into()));
        }
        Ok(s)
    }
    fn shape_is_valid(&self) -> bool {
        self.dimension > 0
            && self.dimension <= 64
            && !self.bases.is_empty()
            && self.bases.len() <= self.dimension + 1
            && self.bases.iter().all(|b| {
                b.len() == self.dimension
                    && b.iter()
                        .all(|p| p.shape() == (self.dimension, self.dimension))
            })
    }
    pub fn is_complete(&self) -> bool {
        self.shape_is_valid() && self.bases.len() == self.dimension + 1
    }
    pub fn basis_count(&self) -> usize {
        self.bases.len()
    }
    pub fn try_projector(&self, b: usize, k: usize) -> Result<&BasicMatrix<C>, String> {
        if !self.shape_is_valid() {
            return Err("malformed projector carrier".into());
        }
        self.bases
            .get(b)
            .and_then(|row| row.get(k))
            .ok_or_else(|| "projector index outside the carrier".into())
    }
    pub fn verify_projector_algebra(&self) -> ProjectorAlgebraReport {
        verify_mub_projector_algebra(&self.bases, self.dimension)
    }
    pub fn verify_idempotence(&self) -> bool {
        self.shape_is_valid()
            && self
                .bases
                .iter()
                .flatten()
                .all(|p| matrix::multiply(p, p).is_ok_and(|m| m == *p))
    }
    pub fn verify_hermiticity(&self) -> bool {
        self.shape_is_valid()
            && self
                .bases
                .iter()
                .flatten()
                .all(|p| adjoint(p).is_ok_and(|m| m == *p))
    }
    pub fn verify_rank_one_trace(&self) -> bool {
        self.shape_is_valid()
            && self.bases.iter().flatten().all(|p| {
                matrix::trace(p) == Ok(C::one())
                    && linear_algebra::exact_field::elimination::rank(p) == Ok(1)
            })
    }
    pub fn verify_same_basis_orthogonality(&self) -> bool {
        self.shape_is_valid()
            && self.bases.iter().all(|b| {
                (0..self.dimension).all(|j| {
                    (0..self.dimension).all(|k| {
                        j == k
                            || matrix::multiply(&b[j], &b[k])
                                .is_ok_and(|m| matrix::is_zero_matrix(&m))
                    })
                })
            })
    }
    pub fn verify_resolution_of_identity(&self) -> bool {
        if !self.shape_is_valid() {
            return false;
        }
        self.bases.iter().all(|b| {
            let Ok(mut sum) = matrix::zeros(self.dimension, self.dimension) else {
                return false;
            };
            for p in b {
                let Ok(next) = matrix::add(&sum, p) else {
                    return false;
                };
                sum = next;
            }
            matrix::is_identity_matrix(&sum) == Ok(true)
        })
    }
    pub fn verify_cross_basis_unbiasedness(&self) -> bool {
        if !self.shape_is_valid() {
            return false;
        }
        let overlap = C::from_rational(&rq(1, self.dimension as i64));
        (0..self.bases.len()).all(|b| {
            (b + 1..self.bases.len()).all(|c| {
                self.bases[b].iter().all(|p| {
                    self.bases[c].iter().all(|q| {
                        matrix::multiply(p, q).and_then(|m| matrix::trace(&m))
                            == Ok(overlap.clone())
                    })
                })
            })
        })
    }
    /// Measurements of an operator. State admission is a separate positivity check.
    pub fn try_measure_state(&self, rho: &BasicMatrix<C>) -> Result<Vec<Vec<C>>, String> {
        if !self.shape_is_valid() || rho.shape() != (self.dimension, self.dimension) {
            return Err("operator or projector carrier has the wrong shape".into());
        }
        self.bases
            .iter()
            .map(|b| {
                b.iter()
                    .map(|p| {
                        matrix::multiply(rho, p)
                            .and_then(|m| matrix::trace(&m))
                            .map_err(|e| e.to_string())
                    })
                    .collect()
            })
            .collect()
    }
    pub fn try_reconstruct_state(
        &self,
        probabilities: &[Vec<C>],
    ) -> Result<BasicMatrix<C>, String> {
        self.validate_reconstruction_inputs(probabilities)?;
        let mut sum = matrix::zeros(self.dimension, self.dimension).map_err(|e| e.to_string())?;
        for (b, ps) in self.bases.iter().zip(probabilities) {
            for (p, w) in b.iter().zip(ps) {
                let term = matrix::scale(p, w).map_err(|e| e.to_string())?;
                sum = matrix::add(&sum, &term).map_err(|e| e.to_string())?;
            }
        }
        matrix::sub(
            &sum,
            &matrix::identity(self.dimension).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())
    }

    fn validate_reconstruction_inputs(&self, probabilities: &[Vec<C>]) -> Result<(), String> {
        if !self.shape_is_valid() {
            return Err("malformed projector carrier".into());
        }
        if !self.is_complete() {
            return Err("full linear inversion requires an admitted complete MUB carrier".into());
        }
        if self.verify_projector_algebra().status != ProjectorAlgebraStatus::AlgebraVerified {
            return Err("invalid projector algebra".into());
        }
        if probabilities.len() != self.bases.len()
            || probabilities.iter().any(|p| p.len() != self.dimension)
        {
            return Err("probability shape does not match the complete MUB carrier".into());
        }
        Ok(())
    }

    pub fn verify_exact_reconstruction(&self, rho: &BasicMatrix<C>) -> bool {
        self.try_measure_state(rho)
            .and_then(|p| self.try_reconstruct_state(&p))
            .is_ok_and(|m| m == *rho)
    }
    pub fn verify_two_design_with_budget(&self, entry_budget: usize) -> Result<bool, String> {
        if !self.is_complete()
            || self.verify_projector_algebra().status != ProjectorAlgebraStatus::AlgebraVerified
        {
            return Err("a complete admitted MUB carrier is required".into());
        }
        let d = self.dimension;
        let count = d
            .checked_pow(4)
            .and_then(|n| n.checked_mul(d * (d + 1)))
            .ok_or("two-design budget overflow")?;
        if count > entry_budget {
            return Err("two-design replay exceeds the declared entry budget".into());
        }
        let mut sum = matrix::zeros(d * d, d * d).map_err(|e| e.to_string())?;
        for p in self.bases.iter().flatten() {
            let kron = matrix::kronecker(p, p).map_err(|e| e.to_string())?;
            sum = matrix::add(&sum, &kron).map_err(|e| e.to_string())?;
        }
        let expected = self.build_two_design_expected()?;
        Ok(sum == expected)
    }

    fn build_two_design_expected(&self) -> Result<BasicMatrix<C>, String> {
        let d = self.dimension;
        let mut expected = matrix::identity::<C>(d * d).map_err(|e| e.to_string())?;
        for i in 0..d {
            for j in 0..d {
                let old = expected
                    .get(i * d + j, j * d + i)
                    .map_err(|e| e.to_string())?;
                expected
                    .set(i * d + j, j * d + i, old.add(&C::one()))
                    .map_err(|e| e.to_string())?;
            }
        }
        Ok(expected)
    }
    pub fn verify_two_design(&self) -> bool {
        self.verify_two_design_with_budget(100_000_000) == Ok(true)
    }
    pub fn purity_from_probabilities(&self, ps: &[Vec<C>]) -> Result<C, String> {
        let rho = self.try_reconstruct_state(ps)?;
        let one = C::one();
        if adjoint(&rho).map_err(|e| e.to_string())? != rho
            || matrix::trace(&rho).map_err(|e| e.to_string())? != one
            || ps
                .iter()
                .any(|row| row.iter().fold(C::zero(), |s, p| s.add(p)) != one)
        {
            return Err("a trace-one Hermitian inversion with normalized rows is required".into());
        }
        let purity = ps
            .iter()
            .flatten()
            .fold(C::zero(), |s, p| s.add(&p.mul(p)))
            .sub(&one);
        if matrix::trace(&matrix::multiply(&rho, &rho).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?
            != purity
        {
            return Err("purity identity failed".into());
        }
        Ok(purity)
    }
    pub fn deterministic_valuation_purity(&self, outcomes: &[usize]) -> Result<C, String> {
        if !self.is_complete()
            || outcomes.len() != self.bases.len()
            || outcomes.iter().any(|&k| k >= self.dimension)
        {
            return Err("deterministic outcomes do not match the complete carrier".into());
        }
        let mut ps = vec![vec![C::zero(); self.dimension]; self.bases.len()];
        for (i, &k) in outcomes.iter().enumerate() {
            ps[i][k] = C::one();
        }
        self.purity_from_probabilities(&ps)
    }
}
impl MubSystem<Cyc24> {
    pub fn for_dimension(d: usize) -> Option<Self> {
        match d {
            2 => Some(Self::mub_d2()),
            3 => Some(Self::mub_d3()),
            4 => Some(Self::mub_d4()),
            6 => Some(Self::mub_d6()),
            _ => None,
        }
    }
    pub fn mub_d2() -> Self {
        Self::new(2, char_two::build_char_two_mub_d2())
    }
    pub fn mub_d3() -> Self {
        Self::new(3, odd_prime::build_odd_prime_mub_d3())
    }
    pub fn mub_d4() -> Self {
        Self::new(4, char_two::build_char_two_mub_d4())
    }
    pub fn mub_d6() -> Self {
        Self::new(6, composite::build_composite_mub_d6())
    }
    pub fn try_measure_state_rational(
        &self,
        rho: &BasicMatrix<Cyc24>,
    ) -> Result<Vec<Vec<Rational>>, String> {
        self.try_measure_state(rho)?
            .iter()
            .map(|b| {
                b.iter()
                    .map(|p| {
                        p.as_rational().ok_or_else(|| {
                            "the exact Born trace is nonrational; use field-valued measurements"
                                .into()
                        })
                    })
                    .collect()
            })
            .collect()
    }
    pub fn try_reconstruct_state_rational(
        &self,
        ps: &[Vec<Rational>],
    ) -> Result<BasicMatrix<Cyc24>, String> {
        let ps = ps
            .iter()
            .map(|row| row.iter().cloned().map(Cyc24::rat).collect())
            .collect::<Vec<_>>();
        self.try_reconstruct_state(&ps)
    }
    pub fn verify_clifton_kent_purity_obstruction(&self) -> bool {
        self.dimension > 1
            && self.deterministic_valuation_purity(&vec![0; self.bases.len()])
                == Ok(Cyc24::rat(rq(self.dimension as i64, 1)))
    }
}
// Origin: code/rust/src/engine/engine_quantum_physics/src/mub.rs
// Claim: urn:omega:crates_rs:omega-quantum-physics:mub:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mub_system_d2_verification() {
        let sys = MubSystem::mub_d2();
        let report = sys.verify_projector_algebra();
        assert_eq!(report.status, ProjectorAlgebraStatus::AlgebraVerified);
        assert_eq!(report.basis_count, 3);
        assert_eq!(report.dimension, 2);
    }

    #[test]
    fn test_mub_system_d3_verification() {
        let sys = MubSystem::mub_d3();
        let report = sys.verify_projector_algebra();
        assert_eq!(report.status, ProjectorAlgebraStatus::AlgebraVerified);
        assert_eq!(report.basis_count, 4);
        assert_eq!(report.dimension, 3);
    }

    #[test]
    fn test_mub_system_d4_verification() {
        let sys = MubSystem::mub_d4();
        let report = sys.verify_projector_algebra();
        assert_eq!(report.status, ProjectorAlgebraStatus::AlgebraVerified);
        assert_eq!(report.basis_count, 5);
        assert_eq!(report.dimension, 4);
    }

    #[test]
    fn test_mub_system_d6_composite_verification() {
        let sys = MubSystem::mub_d6();
        let report = sys.verify_projector_algebra();
        assert_eq!(report.status, ProjectorAlgebraStatus::AlgebraVerified);
        assert_eq!(report.basis_count, 3);
        assert_eq!(report.dimension, 6);
    }

    #[test]
    fn test_mub_d3_all_projector_laws() {
        let mub = MubSystem::mub_d3();
        assert!(mub.verify_hermiticity());
        assert!(mub.verify_idempotence());
        assert!(mub.verify_rank_one_trace());
        assert!(mub.verify_same_basis_orthogonality());
        assert!(mub.verify_resolution_of_identity());
        assert!(mub.verify_cross_basis_unbiasedness());
    }

    #[test]
    fn test_mub_d4_all_projector_laws() {
        let mub4 = MubSystem::mub_d4();
        assert!(mub4.verify_hermiticity());
        assert!(mub4.verify_idempotence());
        assert!(mub4.verify_rank_one_trace());
        assert!(mub4.verify_same_basis_orthogonality());
        assert!(mub4.verify_resolution_of_identity());
        assert!(mub4.verify_cross_basis_unbiasedness());
        assert!(mub4.verify_clifton_kent_purity_obstruction());
    }

    #[test]
    fn test_mub_d6_completeness_and_reconstruction_rejection() {
        let sys = MubSystem::mub_d6();
        assert_eq!(sys.dimension, 6);
        assert_eq!(sys.bases.len(), 3);
        assert!(!sys.is_complete());

        let rho_mixed = matrix::scale(
            &matrix::identity::<Cyc24>(6).unwrap(),
            &Cyc24::rat(rq(1, 6)),
        )
        .unwrap();
        assert!(!sys.verify_exact_reconstruction(&rho_mixed));

        let probs = sys.try_measure_state_rational(&rho_mixed).unwrap();
        assert!(sys.try_reconstruct_state_rational(&probs).is_err());

        let probs_c = sys.try_measure_state(&rho_mixed).unwrap();
        assert!(sys.try_reconstruct_state(&probs_c).is_err());
    }

    #[test]
    fn test_mub_d6_reconstruction_refuses_incomplete_system() {
        let sys = MubSystem::mub_d6();
        let rho_mixed = matrix::scale(
            &matrix::identity::<Cyc24>(6).unwrap(),
            &Cyc24::rat(rq(1, 6)),
        )
        .unwrap();
        let probs = sys.try_measure_state(&rho_mixed).unwrap();
        assert!(sys.try_reconstruct_state(&probs).is_err());
    }

    #[test]
    fn test_mub_d6_rational_reconstruction_refuses_incomplete_system() {
        let sys = MubSystem::mub_d6();
        let rho_mixed = matrix::scale(
            &matrix::identity::<Cyc24>(6).unwrap(),
            &Cyc24::rat(rq(1, 6)),
        )
        .unwrap();
        let probs = sys.try_measure_state_rational(&rho_mixed).unwrap();
        assert!(sys.try_reconstruct_state_rational(&probs).is_err());
    }
}

#[cfg(test)]
mod representations_cross_verify {
    use super::*;
    use crate::composition_tensor_mub::{compose_density, product_statistic};
    use crate::tomography::{
        reconstruct_admitted_state, state_bell_d4, state_ground_d2, state_mixed_d4,
        state_mixed_rational_d3, state_superposition_d2, ExactStateTomographerSystem,
    };
    use engine_combinatorics::mub_configurations::{MubConfigError, MubOperatorConfiguration};
    use engine_number_theory::cyclotomic::Cyc5;
    use engine_number_theory::cyclotomic120::Cyc120;
    use engine_number_theory::cyclotomic_field::{Cyclotomic, CyclotomicNumber};
    use engine_number_theory::rational::ri;
    use linear_algebra::exact_field::involution::conjugate_entries;

    fn outer_product_projector<C: RationalEmbedding + Involution>(
        vec: &[C],
    ) -> BasicMatrix<C> {
        let d = vec.len();
        let mut mat = matrix::zeros::<C>(d, d).expect("square projector matrix");
        for r in 0..d {
            for c in 0..d {
                let entry = vec[r].mul(&vec[c].conjugate());
                mat.set(r, c, entry).expect("in-bounds projector entry");
            }
        }
        mat
    }

    fn basis_set_to_projectors<C: RationalEmbedding + Involution>(
        bases: &[Vec<Vec<C>>],
    ) -> Vec<Vec<BasicMatrix<C>>> {
        bases
            .iter()
            .map(|basis| basis.iter().map(|v| outer_product_projector(v)).collect())
            .collect()
    }

    fn embed_cyc3_to_cyc24(z: &Cyclotomic<3>) -> Cyc24 {
        let mut acc = Cyc24::zero();
        for (k, coeff) in z.coefficients().iter().enumerate() {
            acc = acc.add(&Cyc24::zeta3_pow(k as i32).mul(&Cyc24::rat(coeff.clone())));
        }
        acc
    }

    fn embed_cyc5_to_fixed_cyc5(z: &Cyclotomic<5>) -> Cyc5 {
        let mut acc = Cyc5::zero();
        for (k, coeff) in z.coefficients().iter().enumerate() {
            acc = acc.add(&Cyc5::zeta5(k as i32).mul(&Cyc5::rat(coeff.clone())));
        }
        acc
    }

    fn cyc24_to_ordered(mat: &BasicMatrix<Cyc24>) -> BasicMatrix<Cyclotomic<24>> {
        let entries = mat
            .as_slice()
            .iter()
            .map(|x| {
                Cyclotomic::<24>::try_from(
                    CyclotomicNumber::from_coefficients(24, x.a.to_vec())
                        .expect("valid Cyc24 coefficients"),
                )
                .expect("Cyc24 embeds into Cyclotomic<24>")
            })
            .collect::<Vec<_>>();
        BasicMatrix::from_row_major(mat.rows(), mat.cols(), entries)
            .expect("valid ordered Cyc24 matrix")
    }

    #[test]
    fn char_two_general_builder_cross_verifies_d2_d4_d8_and_refuses_bad_budgets() {
        // d = 2 (degree 1): exact parity with build_char_two_mub_d2 and prime_controls
        let gen_d2 = char_two::build_char_two_mub(1, 10_000).expect("d=2 char_two builder");
        let fixed_d2 = char_two::build_char_two_mub_d2();
        let ctrl_d2 = basis_set_to_projectors(&prime_controls::build_d2_complete_mub());
        assert_eq!(gen_d2, fixed_d2);
        assert_eq!(gen_d2, ctrl_d2);

        let sys2 = MubSystem::try_new(2, gen_d2).expect("d=2 MubSystem");
        assert!(sys2.is_complete());
        assert!(sys2.verify_two_design());
        let tomo2 = ExactStateTomographerSystem::new(sys2);
        assert!(tomo2.verify_exact_reconstruction(&state_ground_d2()));
        assert!(tomo2.verify_exact_reconstruction(&state_superposition_d2()));

        // d = 4 (degree 2): complete 5-MUB family, two-design, Clifton-Kent obstruction, tomography
        let gen_d4 = char_two::build_char_two_mub(2, 50_000).expect("d=4 char_two builder");
        let fixed_d4 = char_two::build_char_two_mub_d4();
        let ctrl_d4 = prime_controls::build_d4_complete_mub();
        assert_eq!(gen_d4.len(), 5);
        assert_eq!(fixed_d4.len(), 5);
        assert_eq!(ctrl_d4.len(), 5);
        assert_eq!(gen_d4.iter().map(Vec::len).sum::<usize>(), 20);

        let sys4 = MubSystem::try_new(4, gen_d4).expect("d=4 MubSystem");
        assert!(sys4.is_complete());
        assert!(sys4.verify_two_design());
        assert!(sys4.verify_clifton_kent_purity_obstruction());
        let tomo4 = ExactStateTomographerSystem::new(sys4);
        assert!(tomo4.verify_exact_reconstruction(&state_bell_d4()));
        assert!(tomo4.verify_exact_reconstruction(&state_mixed_d4()));

        // d = 8 (degree 3): complete 9-MUB family (72 8x8 projectors) matching finite_projector_control
        let gen_d8 = char_two::build_char_two_mub(3, 50_000).expect("d=8 char_two builder");
        let sys8 = MubSystem::try_new(8, gen_d8).expect("d=8 MubSystem");
        assert!(sys8.is_complete());
        assert_eq!(sys8.basis_count(), 9);
        assert!(sys8.verify_hermiticity());
        assert!(sys8.verify_idempotence());
        assert!(sys8.verify_rank_one_trace());
        assert!(sys8.verify_same_basis_orthogonality());
        assert!(sys8.verify_resolution_of_identity());
        assert!(sys8.verify_cross_basis_unbiasedness());

        let fpc = finite_projector_control::verify_current_finite_projector_controls();
        let d8_ctrl = fpc
            .iter()
            .find(|r| r.dimension == 8)
            .expect("d=8 finite projector control report");
        assert_eq!(
            d8_ctrl.status,
            finite_projector_control::FiniteProjectorControlStatus::CompleteProjectorMubVerified
        );
        assert_eq!(d8_ctrl.basis_count, sys8.basis_count());
        assert_eq!(d8_ctrl.projector_count, 72);

        // Negative controls: degree 0 and exact q^3 * (q + 1) - 1 = 4607 budget boundary
        assert!(char_two::build_char_two_mub(0, 10_000).is_err());
        assert!(char_two::build_char_two_mub(3, 4_607).is_err());
        assert!(char_two::build_char_two_mub(3, 4_608).is_ok());
    }

    #[test]
    fn odd_prime_power_general_builder_cross_verifies_d3_d5_d7_d9_and_refuses_bad_inputs() {
        // d = 3: exact entry-for-entry parity between build_odd_prime_power_mub::<3>(1) and build_odd_prime_mub_d3
        let gen_d3 =
            odd_prime::build_odd_prime_power_mub::<3>(1, 10_000).expect("d=3 odd prime builder");
        let fixed_d3 = odd_prime::build_odd_prime_mub_d3();
        assert_eq!(gen_d3.len(), 4);
        assert_eq!(fixed_d3.len(), 4);
        for b in 0..4 {
            for k in 0..3 {
                for r in 0..3 {
                    for c in 0..3 {
                        let lhs = embed_cyc3_to_cyc24(gen_d3[b][k].get_ref(r, c).unwrap());
                        let rhs = fixed_d3[b][k].get_ref(r, c).unwrap();
                        assert_eq!(&lhs, rhs, "d=3 mismatch at b={b}, k={k}, ({r},{c})");
                    }
                }
            }
        }
        let sys3 = MubSystem::try_new(3, gen_d3).expect("d=3 MubSystem");
        assert!(sys3.is_complete());
        assert!(sys3.verify_two_design());

        // d = 5: exact entry-for-entry parity between build_odd_prime_power_mub::<5>(1) and build_odd_prime_mub_d5
        let gen_d5 =
            odd_prime::build_odd_prime_power_mub::<5>(1, 50_000).expect("d=5 odd prime builder");
        let fixed_d5 = odd_prime::build_odd_prime_mub_d5();
        assert_eq!(gen_d5.len(), 6);
        assert_eq!(fixed_d5.len(), 6);
        for b in 0..6 {
            for k in 0..5 {
                for r in 0..5 {
                    for c in 0..5 {
                        let lhs = embed_cyc5_to_fixed_cyc5(gen_d5[b][k].get_ref(r, c).unwrap());
                        let rhs = fixed_d5[b][k].get_ref(r, c).unwrap();
                        assert_eq!(&lhs, rhs, "d=5 mismatch at b={b}, k={k}, ({r},{c})");
                    }
                }
            }
        }
        let sys5 = MubSystem::try_new(5, gen_d5).expect("d=5 MubSystem");
        assert!(sys5.is_complete());

        // d = 7: complete 8-MUB family matching prime_controls::verify_d7_control & gauss gate
        let gen_d7 =
            odd_prime::build_odd_prime_power_mub::<7>(1, 50_000).expect("d=7 odd prime builder");
        let sys7 = MubSystem::try_new(7, gen_d7).expect("d=7 MubSystem");
        assert!(sys7.is_complete());
        assert_eq!(sys7.basis_count(), 8);
        assert_eq!(sys7.bases.iter().map(Vec::len).sum::<usize>(), 56);
        let d7_ctrl = prime_controls::verify_d7_control();
        assert_eq!(d7_ctrl.status, prime_controls::BenchmarkStatus::ExactCompleteSet);
        assert_eq!(d7_ctrl.basis_count, sys7.basis_count());
        let gauss_gate =
            odd_prime_gauss_certificate_gate::verify_current_odd_prime_gauss_certificate_gate();
        assert_eq!(
            gauss_gate.status,
            odd_prime_gauss_certificate_gate::OddPrimeGaussCertificateStatus::FiniteCertificatesVerified
        );
        assert!(gauss_gate.certified_dimensions.contains(&7));

        // d = 9 (GF(3^2)): complete 10-MUB family (90 9x9 projectors) matching odd_prime_power_controls
        let gen_d9 =
            odd_prime::build_odd_prime_power_mub::<3>(2, 100_000).expect("d=9 odd prime builder");
        let sys9 = MubSystem::try_new(9, gen_d9).expect("d=9 MubSystem");
        assert!(sys9.is_complete());
        assert_eq!(sys9.basis_count(), 10);
        assert_eq!(sys9.bases.iter().map(Vec::len).sum::<usize>(), 90);
        assert!(sys9.verify_hermiticity());
        assert!(sys9.verify_idempotence());
        assert!(sys9.verify_rank_one_trace());
        assert!(sys9.verify_same_basis_orthogonality());
        assert!(sys9.verify_resolution_of_identity());
        assert!(sys9.verify_cross_basis_unbiasedness());
        let d9_ctrl = odd_prime_power_controls::verify_d9_complete_control();
        assert_eq!(
            d9_ctrl.status,
            odd_prime_power_controls::OddPrimePowerControlStatus::ExactCompleteSet
        );
        assert_eq!(d9_ctrl.dimension, 9);
        assert_eq!(d9_ctrl.basis_count, sys9.basis_count());

        // Negative controls: even prime 2, composite 4, degree 0, and exact 9^3 * 10 - 1 = 7289 boundary
        assert!(odd_prime::build_odd_prime_power_mub::<2>(1, 10_000).is_err());
        assert!(odd_prime::build_odd_prime_power_mub::<4>(1, 10_000).is_err());
        assert!(odd_prime::build_odd_prime_power_mub::<3>(0, 10_000).is_err());
        assert!(odd_prime::build_odd_prime_power_mub::<3>(2, 7_289).is_err());
    }

    #[test]
    fn combinatorics_weyl_operator_bundles_match_prime_mub_representations() {
        let prime_ctrl_reports = prime_controls::verify_prime_controls();
        let d5_ctrl = d10_controls::verify_d5_complete_control();
        assert_eq!(d5_ctrl.status, d10_controls::Cyclotomic120Status::ExactCompleteSet);

        for p in [2usize, 3, 5, 7, 11, 13] {
            let cfg = MubOperatorConfiguration::canonical_prime(p)
                .unwrap_or_else(|e| panic!("canonical_prime({p}) failed: {e}"));
            assert_eq!(cfg.dim(), p);
            assert_eq!(cfg.num_bases(), p + 1);
            assert!(cfg.is_complete());
            let total_ops: usize = cfg.bundles().iter().map(Vec::len).sum();
            assert_eq!(total_ops, p * p - 1);

            if p >= 3 {
                let weyl = odd_prime_weyl::verify_odd_prime_weyl_schema(p);
                assert_eq!(weyl.status, odd_prime_weyl::OddPrimeWeylStatus::ProofSchemaVerified);
                assert_eq!(weyl.basis_count, cfg.num_bases());
            }
            if p == 5 {
                assert_eq!(d5_ctrl.basis_count, cfg.num_bases());
            } else {
                let ctrl = prime_ctrl_reports
                    .iter()
                    .find(|r| r.dimension == p)
                    .expect("prime control present");
                assert_eq!(ctrl.status, prime_controls::BenchmarkStatus::ExactCompleteSet);
                assert_eq!(ctrl.basis_count, cfg.num_bases());
            }

            let strat = dimension_stratification::stratify_dimension(p);
            assert_eq!(
                strat.status,
                dimension_stratification::DimensionAuthorityStatus::ExactCompleteControl
            );
            assert_eq!(strat.complete_basis_count, Some(cfg.num_bases()));
        }

        // Negative control: cyclic Z_d^2 isotropic ray partition fails for composite dimensions
        for d in [4usize, 6, 9, 10] {
            assert_eq!(
                MubOperatorConfiguration::canonical_prime(d),
                Err(MubConfigError::InvalidDimension)
            );
        }
    }

    #[test]
    fn composite_d6_and_d10_projectors_cross_verify_controls_and_tensor_composition() {
        // d = 6: convert composite_controls vector triple to projectors and cross-check composite::build_composite_mub_d6
        let ctrl_d6_projs = basis_set_to_projectors(&composite_controls::build_d6_product_three_mubs());
        let sys_ctrl_d6 = MubSystem::try_new(6, ctrl_d6_projs.clone()).expect("d=6 control MubSystem");
        assert_eq!(sys_ctrl_d6.basis_count(), 3);
        assert!(!sys_ctrl_d6.is_complete());
        let rho_mixed_d6 =
            matrix::scale(&matrix::identity::<Cyc24>(6).unwrap(), &Cyc24::rat(rq(1, 6))).unwrap();
        let probs_d6 = sys_ctrl_d6.try_measure_state(&rho_mixed_d6).unwrap();
        assert!(sys_ctrl_d6.try_reconstruct_state(&probs_d6).is_err());

        let comp_d6 = composite::build_composite_mub_d6();
        assert_eq!(comp_d6[0], ctrl_d6_projs[0]);
        assert_eq!(comp_d6[1], ctrl_d6_projs[1]);
        for qb in 0..2 {
            for qt in 0..3 {
                let src_idx = 3 * qb + qt;
                let dst_idx = 3 * (1 - qb) + ((3 - qt) % 3);
                let conj_proj = conjugate_entries(&ctrl_d6_projs[2][src_idx]).unwrap();
                assert_eq!(
                    conj_proj, comp_d6[2][dst_idx],
                    "d=6 Basis 2 conjugation pairing mismatch at qb={qb}, qt={qt}"
                );
            }
        }

        // Explicit tensor re-indexing d3[0], d3[1], d3[3] matches composite_controls across all 18 projectors
        let d2 = char_two::build_char_two_mub_d2();
        let d3 = odd_prime::build_odd_prime_mub_d3();
        let aligned_d6 = composite::build_composite_tensor_mub(
            &d2,
            2,
            &[d3[0].clone(), d3[1].clone(), d3[3].clone()],
            3,
        )
        .expect("aligned d=6 tensor MUB");
        assert_eq!(aligned_d6, ctrl_d6_projs);

        // d = 10: lift d10_controls vector triple to exact 10x10 Cyc120 projectors
        let ctrl_d10_projs =
            basis_set_to_projectors::<Cyc120>(&d10_controls::build_d10_product_three_mubs());
        let sys_d10 = MubSystem::<Cyc120>::try_new(10, ctrl_d10_projs).expect("d=10 MubSystem");
        let rep_d10 = sys_d10.verify_projector_algebra();
        assert_eq!(rep_d10.status, ProjectorAlgebraStatus::AlgebraVerified);
        assert_eq!(rep_d10.basis_count, 3);
        assert_eq!(rep_d10.projector_count, 30);
        assert!(!sys_d10.is_complete());
        let rho_mixed_d10 = matrix::scale(
            &matrix::identity::<Cyc120>(10).unwrap(),
            &Cyc120::rat(rq(1, 10)),
        )
        .unwrap();
        let probs_d10 = sys_d10.try_measure_state(&rho_mixed_d10).unwrap();
        assert!(sys_d10.try_reconstruct_state(&probs_d10).is_err());

        // Cross-verify composition_tensor_mub::{compose_density, product_statistic} on d = 2 x 3 = 6
        let rho_a = cyc24_to_ordered(&state_superposition_d2());
        let rho_b = cyc24_to_ordered(&state_mixed_rational_d3());
        let cert = compose_density(&rho_a, &rho_b).expect("2x3 tensor density certificate");
        assert_eq!(cert.joint.shape(), (6, 6));
        assert_eq!(cert.first_marginal, rho_a);
        assert_eq!(cert.second_marginal, rho_b);

        let mub2 = MubSystem::mub_d2();
        let mub3 = MubSystem::mub_d3();
        for b in 0..3 {
            let eff_a = cyc24_to_ordered(mub2.try_projector(b, 0).unwrap());
            let eff_b = cyc24_to_ordered(mub3.try_projector(b, 1).unwrap());
            let joint_stat =
                product_statistic(&rho_a, &rho_b, &eff_a, &eff_b).expect("product statistic");
            let pa = matrix::trace(&matrix::multiply(&rho_a, &eff_a).unwrap()).unwrap();
            let pb = matrix::trace(&matrix::multiply(&rho_b, &eff_b).unwrap()).unwrap();
            assert_eq!(joint_stat, pa.mul(&pb));
        }
    }

    #[test]
    fn projector_algebra_verifier_rejects_every_law_violation_fail_closed() {
        let valid_d2 = char_two::build_char_two_mub_d2();

        // 1. EmptyBases (d = 0 and empty bases list)
        assert_eq!(
            verify_mub_projector_algebra::<Cyc24>(&[], 2).status,
            ProjectorAlgebraStatus::EmptyBases
        );
        assert_eq!(
            verify_mub_projector_algebra(&valid_d2, 0).status,
            ProjectorAlgebraStatus::EmptyBases
        );

        // 2. InvalidCarrier (wrong basis length, wrong matrix shape, oversized dimension 65)
        let bad_len = vec![vec![valid_d2[0][0].clone()]];
        assert_eq!(
            verify_mub_projector_algebra(&bad_len, 2).status,
            ProjectorAlgebraStatus::InvalidCarrier
        );
        assert_eq!(
            verify_mub_projector_algebra(&valid_d2, 65).status,
            ProjectorAlgebraStatus::InvalidCarrier
        );

        // 3. InvalidIdempotence (scaled projector 2 * Pi)
        let mut non_idem = valid_d2.clone();
        non_idem[0][0] = matrix::scale(&non_idem[0][0], &Cyc24::rat(rq(2, 1))).unwrap();
        assert_eq!(
            verify_mub_projector_algebra(&non_idem, 2).status,
            ProjectorAlgebraStatus::InvalidIdempotence
        );

        // 4. InvalidHermiticity (idempotent [[1, 1], [0, 0]] with Pi^2 = Pi but Pi* != Pi)
        let mut non_herm = valid_d2.clone();
        let mut skew_idem = matrix::zeros::<Cyc24>(2, 2).unwrap();
        skew_idem.set(0, 0, Cyc24::one()).unwrap();
        skew_idem.set(0, 1, Cyc24::one()).unwrap();
        non_herm[0][0] = skew_idem;
        assert_eq!(
            verify_mub_projector_algebra(&non_herm, 2).status,
            ProjectorAlgebraStatus::InvalidHermiticity
        );

        // 5. InvalidRankOneTrace (I_2 is Hermitian & idempotent but has Tr = 2 != 1)
        let mut bad_trace = valid_d2.clone();
        bad_trace[0][0] = matrix::identity::<Cyc24>(2).unwrap();
        assert_eq!(
            verify_mub_projector_algebra(&bad_trace, 2).status,
            ProjectorAlgebraStatus::InvalidRankOneTrace
        );

        // 6. InvalidSameBasisOrthogonality (duplicate projector Pi_0 twice in Basis 0)
        let mut dup_in_basis = valid_d2.clone();
        dup_in_basis[0][1] = dup_in_basis[0][0].clone();
        assert_eq!(
            verify_mub_projector_algebra(&dup_in_basis, 2).status,
            ProjectorAlgebraStatus::InvalidSameBasisOrthogonality
        );

        // Note: in finite dimension d over char 0, any d pairwise-orthogonal rank-1 Hermitian
        // idempotents automatically sum to I_d, so InvalidResolutionOfIdentity is algebraically
        // unreachable after checks 1..6 succeed.

        // 7. InvalidCrossBasisUnbiasedness (repeat Basis 0 as Basis 1 -> overlap 1 != 1/2)
        let mut dup_basis = valid_d2;
        dup_basis[1] = dup_basis[0].clone();
        assert_eq!(
            verify_mub_projector_algebra(&dup_basis, 2).status,
            ProjectorAlgebraStatus::InvalidCrossBasisUnbiasedness
        );
    }

    #[test]
    fn tomography_rejects_nonpositive_inverse_and_incomplete_d6() {
        // Genuine d = 2, d = 3, d = 4 states pass exact PSD reconstruction
        let mub2 = MubSystem::mub_d2();
        let rho2 = state_ground_d2();
        let probs2 = mub2.try_measure_state_rational(&rho2).unwrap();
        assert_eq!(reconstruct_admitted_state(&mub2, &probs2).unwrap(), rho2);

        let mub3 = MubSystem::mub_d3();
        let rho3 = state_mixed_rational_d3();
        let probs3 = mub3.try_measure_state_rational(&rho3).unwrap();
        assert_eq!(reconstruct_admitted_state(&mub3, &probs3).unwrap(), rho3);

        let mub4 = MubSystem::mub_d4();
        let rho4 = state_bell_d4();
        let probs4 = mub4.try_measure_state_rational(&rho4).unwrap();
        assert_eq!(reconstruct_admitted_state(&mub4, &probs4).unwrap(), rho4);

        // Negative control 1: Clifton-Kent deterministic valuation in d = 4 has purity 4 > 1 (non-PSD)
        let ck_d4 = vec![vec![ri(1), ri(0), ri(0), ri(0)]; 5];
        let ck_err = reconstruct_admitted_state(&mub4, &ck_d4)
            .expect_err("Clifton-Kent d=4 valuation must be refused as non-PSD");
        assert!(ck_err.contains("nonpositive"));

        // Negative control 2: incomplete d = 6 system refuses full-state tomography
        let mub6 = MubSystem::mub_d6();
        let rho6 =
            matrix::scale(&matrix::identity::<Cyc24>(6).unwrap(), &Cyc24::rat(rq(1, 6))).unwrap();
        let probs6 = mub6.try_measure_state_rational(&rho6).unwrap();
        assert!(reconstruct_admitted_state(&mub6, &probs6).is_err());
    }
}

