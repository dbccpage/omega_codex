use engine_number_theory::cyclotomic::Cyc24;
use num_rational::BigRational as Rat;
use num_traits::Signed;
use omega_mub::native::exact::mub6_deltoid_cusp::mub6_deltoid_cusp_asymptotics::evaluate_taylor_lagrange_enclosure;
use omega_mub::native::exact::mub6_hyper_gramian::{
    canonical_5mub_gramian, canonical_6mub_gramian, dual_certificate_matrix_5,
    dual_certificate_matrix_6, dual_witness_vector_5, dual_witness_vector_6, trace_inner_product,
    verify_hyper_gramian_structure,
};
use omega_mub::native::exact::mub6_quad_sdp::exact_rational;

fn q(n: i64, d: i64) -> Rat {
    Rat::new(n.into(), d.into())
}

pub(super) fn taylor_remainders_use_the_two_frequency_derivative_bounds() {
    for delta in [q(0, 1), q(1, 2), q(1, 1)] {
        let result = evaluate_taylor_lagrange_enclosure(&delta).unwrap();
        assert_eq!(
            result.lagrange_rem_re_bound,
            (q(2 + 2i64.pow(6), 720) * delta.pow(6)).to_string()
        );
        assert_eq!(
            result.lagrange_rem_im_bound,
            (q(2 + 2i64.pow(7), 5040) * delta.pow(7)).to_string()
        );
    }
    assert!(evaluate_taylor_lagrange_enclosure(&q(101, 100)).is_err());
    assert!(evaluate_taylor_lagrange_enclosure(&q(-1, 100)).is_err());
}

pub(super) fn synthetic_hyper_gramians_replay_the_psd_witness_against_the_input() {
    for (g, v, rank_one, strict) in [
        (
            canonical_5mub_gramian(),
            dual_witness_vector_5(),
            dual_certificate_matrix_5(false),
            dual_certificate_matrix_5(true),
        ),
        (
            canonical_6mub_gramian(),
            dual_witness_vector_6(),
            dual_certificate_matrix_6(false),
            dual_certificate_matrix_6(true),
        ),
    ] {
        let n = g.len();
        assert!(matches!(n, 30 | 36));
        assert!(verify_hyper_gramian_structure(&g, n / 6).verified_sound);
        let eps = Cyc24::rat(q(1, n as i64));
        let mut direct = Cyc24::zero();
        for i in 0..n {
            for j in 0..n {
                let entry = v[i].mul(&v[j].conj());
                assert_eq!(rank_one[i][j], entry);
                assert_eq!(strict[i][j], if i == j { entry.add(&eps) } else { entry });
                direct = direct.add(&v[i].conj().mul(&g[i][j]).mul(&v[j]));
            }
        }
        let value = exact_rational(&direct).expect("rational quadratic form");
        assert!(value.is_negative());
        assert_eq!(trace_inner_product(&rank_one, &g), direct);
        let strict_value = exact_rational(&trace_inner_product(&strict, &g)).unwrap();
        assert_eq!(strict_value, value + q(1, 1));
        assert!(strict_value.is_negative());
    }
}
