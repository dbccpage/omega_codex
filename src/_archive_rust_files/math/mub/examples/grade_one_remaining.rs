//! Replay the fixed Grade 1 examples through their original production APIs.
use engine_category_theory::adjunction::galois_connection::FiniteGalois;
use engine_homotopy_type_theory::pi_type::{PiCardinalityWitness, PiType};
use engine_number_theory::{
    cyclotomic::Cyc24,
    rational::{ri, rq},
};
use engine_quantum_physics::regge_gravity_ghz_chern_finite_maps::build_page_wootters_audit;
use omega_mub::native::exact::{
    d6_exact_curvature_cochain::{canonical_triple_exact, ExactVec},
    d6_exact_tangent_obstruction::{
        curvature_jacobian, mat_vec, phase_gauge_direction, tangent_obstruction,
    },
};
use engine_wdp::{
    coda::q::finite_shadow_exact::FinDistribution,
    observation_cost::{self, Instrument, ObservationInstance},
};

fn curvature() {
    let columns = canonical_triple_exact();
    let s = Cyc24::zeta24(3)
        .add(&Cyc24::zeta24(-3))
        .mul(&Cyc24::rat(rq(1, 2)));
    let mut generic: ExactVec = std::array::from_fn(|_| Cyc24::zero());
    generic[0] = s.clone();
    generic[1] = Cyc24::zeta24(6).mul(&s);
    let mut e0: ExactVec = std::array::from_fn(|_| Cyc24::zero());
    e0[0] = Cyc24::rat(ri(1));
    for v in [e0, generic] {
        let j = curvature_jacobian(&columns, &v);
        assert_eq!(j.len(), 18);
        assert!(j.iter().all(|r| r.len() == 12));
        let phase = phase_gauge_direction(&v);
        assert!(phase.iter().any(|z| !z.is_zero()));
        assert!(mat_vec(&j, &phase).unwrap().iter().all(Cyc24::is_zero));
        let obstruction = tangent_obstruction(&columns, &v).unwrap();
        assert!(obstruction.jacobian_rank <= 11 && obstruction.obstruction_dim >= 7);
        assert_eq!(obstruction.jacobian_rank + obstruction.obstruction_dim, 18);
        println!(
            "Tangent rank {}, cokernel {}",
            obstruction.jacobian_rank, obstruction.obstruction_dim
        );
    }
}

fn prices() {
    let labels = vec!["a".to_string(), "b".to_string(), "c".to_string()];
    let instruments = (0..3)
        .map(|i| Instrument {
            name: format!("singleton_{i}"),
            cost: ri(1),
            outcomes: (0..3).map(|j| (i == j).to_string()).collect(),
        })
        .collect();
    let instance =
        ObservationInstance::new(labels.clone(), vec!["same".into(); 3], labels, instruments)
            .unwrap();
    let half = [rq(1, 2), rq(1, 2), rq(1, 2)];
    assert_eq!(
        observation_cost::verify_lp_pair(&instance, &half, &half).unwrap(),
        rq(3, 2)
    );
    assert_eq!(observation_cost::solve(&instance).fixed_value, Some(ri(2)));
}

fn main() {
    curvature();
    prices();
    assert!(build_page_wootters_audit().passed());
    let j = FinDistribution::bit(2, 3)
        .product(&FinDistribution::bit(1, 0))
        .unwrap();
    assert_eq!(j.marginal_b(2).unwrap().masses(), &[5, 0]);
    for mass in 1..=4 {
        for site in 0..4 {
            let mut a = vec![0; 4];
            a[site] = mass;
            assert_ne!(
                FinDistribution::new(4, a)
                    .unwrap()
                    .marginal_a(2)
                    .unwrap()
                    .masses(),
                &[1, 1]
            );
        }
    }
    let pi = PiType {
        base_type_ref: "X".into(),
        family_ref: "F".into(),
    };
    for n in 0..=4 {
        for mut number in 0..4_u64.pow(n) {
            let fibers: Vec<_> = (0..n)
                .map(|_| {
                    let d = number % 4;
                    number /= 4;
                    d
                })
                .collect();
            assert_eq!(
                PiCardinalityWitness::try_from_fibers(&pi, &fibers)
                    .unwrap()
                    .cardinality(),
                fibers.iter().product::<u64>()
            );
        }
    }
    for n in 1..=8 {
        let id: Vec<_> = (0..n).collect();
        assert!(FiniteGalois::certify(n, &id, &id).is_ok());
        if n > 1 {
            assert!(FiniteGalois::certify(n, &id, &vec![0; n]).is_err());
        }
    }
}
