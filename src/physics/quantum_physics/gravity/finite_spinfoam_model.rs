//! TFQM public entry point for the shared finite spin-foam model.
pub use engine_quantum_physics::finite_spinfoam::{
    adjoint_bulk, admissible, census, quantum_integer, real_value, simplex4, sphere_euler,
    sphere_partition, tetrahedron, transition, transition_matrix, BoundaryState, ModelVersion,
    PachnerState, SpinFoamCensus, SpinFoamModelError, ADMISSIBLE_BASIS,
};

#[cfg(test)]
mod tests {
    use super::*;
    use engine_number_theory::cyclotomic_integer::CyclotomicInteger as C;
    use engine_number_theory::quadratic::Quadratic;
    use engine_number_theory::rational::ri;
    #[test]
    fn finite_lean_models() {
        let r = census(2).unwrap();
        assert!(r.checks_hold());
        assert_eq!(r.admissible_tetrahedra, 8);
        assert_eq!(r.admissible_simplices, 64);
        assert!(census(0).is_err());
    }
    #[test]
    fn nonclaims_have_counterexamples() {
        let off_diagonal = |version| transition(version, &[0; 4], &[1, 1, 0, 0], &[0; 10]);
        assert_eq!(
            off_diagonal(ModelVersion::Published),
            C::scalar(12, 1).expect("fixed valid conductor")
        );
        assert_eq!(
            off_diagonal(ModelVersion::Corrected),
            C::scalar(12, 0).expect("fixed valid conductor")
        );
        let s = PachnerState {
            external: [0; 6],
            internal: vec![0],
            amplitude: C::zeta(12).unwrap().pow(3),
        };
        assert_eq!(
            s.partition(ModelVersion::Published).unwrap(),
            C::scalar(12, -1).expect("fixed valid conductor")
        );
        assert_eq!(
            s.partition(ModelVersion::Corrected).unwrap(),
            C::scalar(12, 1).expect("fixed valid conductor")
        );
    }
    #[test]
    fn real_values_of_q_zeta_12_are_read_exactly() {
        let z = C::zeta(12).unwrap();
        let one_plus = C::scalar(12, 1)
            .expect("fixed valid conductor")
            .add(&z)
            .unwrap();
        let norm = one_plus.conj().mul(&one_plus).unwrap();
        assert_eq!(
            real_value(&norm).unwrap(),
            Some(Quadratic::<3>::new(ri(2), ri(1)))
        );
        assert_eq!(real_value(&z).unwrap(), None);
        assert!(Quadratic::<3>::new(ri(2), ri(-1)).is_nonnegative());
        assert!(!Quadratic::<3>::new(ri(1), ri(-1)).is_nonnegative());
        assert!(Quadratic::<3>::new(ri(-1), ri(1)).is_nonnegative());
        assert!(!Quadratic::<3>::new(ri(-2), ri(1)).is_nonnegative());
        assert_eq!(
            real_value(&C::scalar(8, 1).expect("fixed valid conductor")),
            Err("CONDUCTOR_12_REQUIRED".into())
        );
    }
}
