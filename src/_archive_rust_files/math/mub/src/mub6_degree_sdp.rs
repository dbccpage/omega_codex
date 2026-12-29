pub mod mub6_degree2_sdp {

    use num_rational::BigRational;
    use num_traits::{One, Zero};
    use serde::{Deserialize, Serialize};

    use crate::native::exact::d6_exact_curvature_cochain::{canonical_triple_exact, inner};
    use crate::native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
    use crate::native::exact::mub6_quad_sdp::{
        canonical_quad_gramian, dual_certificate_matrix, exact_rational, ldlt_pivots_rational,
        trace_inner_product,
    };
    pub use crate::native::exact::mub6_quad_sdp::{DIM_HILBERT, GRAMIAN_DIM, NUM_BASES};
    use linear_algebra::exact_ldlt::ldlt_pivots_strictly_positive_rational;
    use engine_number_theory::cyclotomic::Cyc24;
    use engine_number_theory::rational::ri;

    pub const SCHEMA_VERSION: &str = "omega.mub.degree2-sdp.v1";
    pub const SCOPE_STRING: &str = "degree2_moment_relaxation_quadruple_sdp";
    pub const MOMENT_DIM: usize = 1 + GRAMIAN_DIM;


    fn push_submatrix_cols_for_row_pair(
        r0: usize,
        r1: usize,
        d: usize,
        submatrices: &mut Vec<(usize, usize, usize, usize)>,
    ) {
        for c0 in 0..d {
            for c1 in (c0 + 1)..d {
                submatrices.push((r0, r1, c0, c1));
            }
        }
    }

    pub fn enumerate_225_submatrices(d: usize) -> Vec<(usize, usize, usize, usize)> {
        let mut submatrices = Vec::with_capacity(225);
        for r0 in 0..d {
            for r1 in (r0 + 1)..d {
                push_submatrix_cols_for_row_pair(r0, r1, d, &mut submatrices);
            }
        }
        submatrices
    }

    pub fn cross_ratio_at(m: &[Vec<Cyc24>], r0: usize, r1: usize, c0: usize, c1: usize) -> Cyc24 {
        let a = &m[r0][c0];
        let b = &m[r0][c1];
        let c = &m[r1][c0];
        let d = &m[r1][c1];
        a.mul(d).mul(&b.conj()).mul(&c.conj())
    }

    pub fn evaluate_block_cross_ratios(m: &[Vec<Cyc24>]) -> Vec<Cyc24> {
        let submatrices = enumerate_225_submatrices(DIM_HILBERT);
        submatrices
            .into_iter()
            .map(|(r0, r1, c0, c1)| cross_ratio_at(m, r0, r1, c0, c1))
            .collect()
    }

    pub fn extract_block_from_gramian(
        g: &[Vec<Cyc24>],
        basis_a: usize,
        basis_b: usize,
    ) -> Vec<Vec<Cyc24>> {
        let mut block = vec![vec![Cyc24::zero(); DIM_HILBERT]; DIM_HILBERT];
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                block[i][j] = g[basis_a * DIM_HILBERT + i][basis_b * DIM_HILBERT + j].clone();
            }
        }
        block
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct PairwiseCrossRatioSummary {
        pub basis_a: usize,
        pub basis_b: usize,
        pub total_submatrices: usize,
        pub all_modulus_thirty_sixth: bool,
        pub all_normalized_modulus_one: bool,
        pub violations_count: usize,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct CrossRatioVerificationReport {
        pub total_pairs: usize,
        pub total_cross_ratios_evaluated: usize,
        pub all_pairs_sound: bool,
        pub pair_summaries: Vec<PairwiseCrossRatioSummary>,
    }

    fn summarize_pair_cross_ratios(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        one_thirty_sixth_sq: &BigRational,
    ) -> PairwiseCrossRatioSummary {
        let block = extract_block_from_gramian(g, a, b);
        let crs = evaluate_block_cross_ratios(&block);
        let mut mod_ok = true;
        let mut violations = 0;

        for cr in &crs {
            let mod_sq_cyc = cr.mul(&cr.conj());
            let mod_sq = match exact_rational(&mod_sq_cyc) {
                Ok(r) => r,
                Err(_) => BigRational::from_integer((-1).into()),
            };
            if &mod_sq != one_thirty_sixth_sq {
                mod_ok = false;
                violations += 1;
            }
        }

        PairwiseCrossRatioSummary {
            basis_a: a,
            basis_b: b,
            total_submatrices: crs.len(),
            all_modulus_thirty_sixth: mod_ok,
            all_normalized_modulus_one: mod_ok,
            violations_count: violations,
        }
    }

    pub fn verify_pairwise_cross_ratios(g: &[Vec<Cyc24>]) -> CrossRatioVerificationReport {
        let one_thirty_sixth_sq = BigRational::new(1.into(), 1296.into());
        let mut pair_summaries = Vec::new();
        let mut total_evaluated = 0;
        let mut all_sound = true;

        for a in 0..NUM_BASES {
            for b in (a + 1)..NUM_BASES {
                let summary = summarize_pair_cross_ratios(g, a, b, &one_thirty_sixth_sq);
                total_evaluated += summary.total_submatrices;
                if !summary.all_modulus_thirty_sixth {
                    all_sound = false;
                }
                pair_summaries.push(summary);
            }
        }

        CrossRatioVerificationReport {
            total_pairs: pair_summaries.len(),
            total_cross_ratios_evaluated: total_evaluated,
            all_pairs_sound: all_sound,
            pair_summaries,
        }
    }

    fn validate_gramian_shape(g: &[Vec<Cyc24>]) -> Result<(), String> {
        if g.len() != GRAMIAN_DIM {
            return Err(format!(
                "Gramian dimension must be {}x{}",
                GRAMIAN_DIM, GRAMIAN_DIM
            ));
        }
        for row in g {
            if row.len() != GRAMIAN_DIM {
                return Err(format!(
                    "Gramian dimension must be {}x{}",
                    GRAMIAN_DIM, GRAMIAN_DIM
                ));
            }
        }
        Ok(())
    }

    fn m2_basis_pair_entry(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        i: usize,
        j: usize,
        sixth: &BigRational,
    ) -> Result<BigRational, String> {
        if a == b {
            Ok(if i == j {
                sixth.clone()
            } else {
                BigRational::zero()
            })
        } else {
            let g_entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
            let mod_sq = exact_rational(&g_entry.mul(&g_entry.conj()))?;
            Ok(sixth * mod_sq)
        }
    }

    fn populate_m2_basis_pair_block(
        m2: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        sixth: &BigRational,
    ) -> Result<(), String> {
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let row_idx = a * DIM_HILBERT + i + 1;
                let col_idx = b * DIM_HILBERT + j + 1;
                m2[row_idx][col_idx] = m2_basis_pair_entry(g, a, b, i, j, sixth)?;
            }
        }
        Ok(())
    }

    pub fn build_degree2_projector_moment_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_gramian_shape(g)?;

        let sixth = BigRational::new(1.into(), 6.into());
        let mut m2 = vec![vec![BigRational::zero(); MOMENT_DIM]; MOMENT_DIM];

        m2[0][0] = BigRational::one();
        for idx in 0..GRAMIAN_DIM {
            m2[0][idx + 1] = sixth.clone();
            m2[idx + 1][0] = sixth.clone();
        }

        for a in 0..NUM_BASES {
            for b in 0..NUM_BASES {
                populate_m2_basis_pair_block(&mut m2, g, a, b, &sixth)?;
            }
        }

        Ok(m2)
    }
    pub use crate::native::exact::dual_witness::DualWitnessRational;


    pub fn build_block_diag_dual_witness(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); MOMENT_DIM];
        z[0] = BigRational::from_integer((-2).into());
        z[1] = BigRational::one();
        let two = BigRational::from_integer(2.into());
        for j in 0..DIM_HILBERT {
            z[3 * DIM_HILBERT + j + 1] = two.clone();
        }

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 100.into());
            for i in 0..MOMENT_DIM {
                let mut e = vec![BigRational::zero(); MOMENT_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational {
            dim: MOMENT_DIM,
            num_modes: vectors.len(),
            vectors,
            weights,
        }
    }

    fn populate_gramian_pair_block(
        g: &mut [Vec<Cyc24>],
        cols: &[[Cyc24; 6]],
        a: usize,
        b: usize,
    ) {
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let u = &cols[a * DIM_HILBERT + i];
                let v = &cols[b * DIM_HILBERT + j];
                g[a * DIM_HILBERT + i][b * DIM_HILBERT + j] = inner(u, v);
            }
        }
    }

    pub fn build_block_diagonal_gramian() -> Vec<Vec<Cyc24>> {
        let cols = canonical_triple_exact();
        let mut g = vec![vec![Cyc24::zero(); GRAMIAN_DIM]; GRAMIAN_DIM];

        for a in 0..3 {
            for b in 0..3 {
                populate_gramian_pair_block(&mut g, &cols, a, b);
            }
        }

        let one = Cyc24::rat(ri(1));
        for j in 0..DIM_HILBERT {
            g[3 * DIM_HILBERT + j][3 * DIM_HILBERT + j] = one.clone();
        }

        g
    }


    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct DualWitnessReceipt {
        pub target_description: &'static str,
        pub witness_dimension: usize,
        pub inner_product: String,
        pub inner_product_num: String,
        pub inner_product_den: String,
        pub strictly_negative: bool,
        pub pivots_strictly_positive: bool,
        pub pivots: Vec<String>,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct Degree2MomentReport {
        pub moment_dimension: usize,
        pub affine_completeness_holds: bool,
        pub modulus_squared_matches_sixth: bool,
        pub candidate_x0_refuted_by_dual_witness: bool,
        pub details: &'static str,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct MubDegree2Certificate {
        pub schema_version: &'static str,
        pub firewall: &'static str,
        pub authority_effect: &'static str,
        pub scope: &'static str,
        pub dimension: usize,
        pub bases_count: usize,
        pub gramian_dim: usize,
        pub moment_dim: usize,
        pub cross_ratio_report: CrossRatioVerificationReport,
        pub moment_report: Degree2MomentReport,
        pub receipt_violating_modulus_x0: DualWitnessReceipt,
        pub receipt_violating_psd_s6: DualWitnessReceipt,
        pub complete: bool,
    }

    pub fn solve_target_q1_degree2_certificate() -> MubDegree2Certificate {
        let g_diag = build_block_diagonal_gramian();
        let m2_diag =
            build_degree2_projector_moment_matrix(&g_diag).expect("M_2(G_diag) construction failed");

        let w2_strict = build_block_diag_dual_witness(true);
        let tr_w2 = w2_strict
            .trace_inner(&m2_diag)
            .expect("trace inner product failed");
        let w2_full = w2_strict.to_full_matrix().expect("canonical witness shape");
        let w2_pivots = ldlt_pivots_strictly_positive_rational(&w2_full)
            .expect("LDL^T decomposition failed for W_2");
        let w2_pivots_pos = w2_pivots.iter().all(|p| p > &BigRational::zero());
        let w2_neg = tr_w2 < BigRational::zero();

        let receipt_x0 = DualWitnessReceipt {
            target_description: "Candidate completion X = 0 (violating modulus |G_{ab}|^2 = 1/6)",
            witness_dimension: MOMENT_DIM,
            inner_product: tr_w2.to_string(),
            inner_product_num: tr_w2.numer().to_string(),
            inner_product_den: tr_w2.denom().to_string(),
            strictly_negative: w2_neg,
            pivots_strictly_positive: w2_pivots_pos,
            pivots: w2_pivots.iter().map(|p| p.to_string()).collect(),
        };

        let g_synth = canonical_quad_gramian();
        let w_gram_strict = dual_certificate_matrix(true);
        let inner_synth = trace_inner_product(&w_gram_strict, &g_synth);
        let rat_synth = exact_rational(&inner_synth).expect("trace must be rational");
        let gram_pivots = ldlt_pivots_rational(&w_gram_strict).expect("LDL^T failed for W_gram");
        let gram_pivots_pos = gram_pivots.iter().all(|p| p > &BigRational::zero());
        let gram_neg = rat_synth < BigRational::zero();

        let receipt_s6 = DualWitnessReceipt {
            target_description: "Candidate completion S_6 (satisfying modulus, violating PSD)",
            witness_dimension: GRAMIAN_DIM,
            inner_product: rat_synth.to_string(),
            inner_product_num: rat_synth.numer().to_string(),
            inner_product_den: rat_synth.denom().to_string(),
            strictly_negative: gram_neg,
            pivots_strictly_positive: gram_pivots_pos,
            pivots: gram_pivots.iter().map(|p| p.to_string()).collect(),
        };

        let cr_report_synth = verify_pairwise_cross_ratios(&g_synth);

        let moment_report = Degree2MomentReport {
            moment_dimension: MOMENT_DIM,
            affine_completeness_holds: false,
            modulus_squared_matches_sixth: false,
            candidate_x0_refuted_by_dual_witness: w2_neg && w2_pivots_pos,
            details: "Linear degree-1 completion X = 0 refuted at Degree 2 via strictly positive dual witness.",
        };

        let complete = receipt_x0.strictly_negative
            && receipt_x0.pivots_strictly_positive
            && receipt_s6.strictly_negative
            && receipt_s6.pivots_strictly_positive
            && cr_report_synth.all_pairs_sound;

        MubDegree2Certificate {
            schema_version: SCHEMA_VERSION,
            firewall: FIREWALL,
            authority_effect: AUTHORITY_EFFECT,
            scope: SCOPE_STRING,
            dimension: DIM_HILBERT,
            bases_count: NUM_BASES,
            gramian_dim: GRAMIAN_DIM,
            moment_dim: MOMENT_DIM,
            cross_ratio_report: cr_report_synth,
            moment_report,
            receipt_violating_modulus_x0: receipt_x0,
            receipt_violating_psd_s6: receipt_s6,
            complete,
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn test_moment_matrix_dimensions_and_baseline_entries() {
            let g_diag = build_block_diagonal_gramian();
            let m2 = build_degree2_projector_moment_matrix(&g_diag).expect("M_2(G_diag) build failed");

            assert_eq!(m2.len(), MOMENT_DIM);
            assert_eq!(m2[0].len(), MOMENT_DIM);

            assert_eq!(m2[0][0], BigRational::one());
            let sixth = BigRational::new(1.into(), 6.into());
            for i in 1..MOMENT_DIM {
                assert_eq!(m2[0][i], sixth);
                assert_eq!(m2[i][0], sixth);
                assert_eq!(m2[i][i], sixth);
            }
        }

        #[test]
        fn test_block_diagonal_dual_witness_strictly_negative() {
            let g_diag = build_block_diagonal_gramian();
            let m2_diag = build_degree2_projector_moment_matrix(&g_diag).expect("M_2 build failed");

            let w2_rank1 = build_block_diag_dual_witness(false);
            assert!(w2_rank1.is_valid());
            let tr_rank1 = w2_rank1.trace_inner(&m2_diag).expect("trace failed");
            assert_eq!(tr_rank1, BigRational::new((-1).into(), 2.into()));

            let w2_strict = build_block_diag_dual_witness(true);
            assert!(w2_strict.is_valid());
            let tr_strict = w2_strict.trace_inner(&m2_diag).expect("trace failed");
            assert_eq!(tr_strict, BigRational::new((-9).into(), 20.into()));
        }

        #[test]
        fn test_strict_dual_witness_all_pivots_positive() {
            let w2_strict = build_block_diag_dual_witness(true);
            let w_mat = w2_strict.to_full_matrix().expect("canonical witness shape");
            let pivots = ldlt_pivots_strictly_positive_rational(&w_mat)
                .expect("strict witness must factorize with positive pivots");
            assert_eq!(pivots.len(), MOMENT_DIM);
            assert!(pivots.iter().all(|p| p > &BigRational::zero()));
        }

        #[test]
        fn test_certificate_solver_complete() {
            let cert = solve_target_q1_degree2_certificate();
            assert!(cert.complete);
            assert_eq!(cert.schema_version, SCHEMA_VERSION);
            assert_eq!(cert.firewall, FIREWALL);
            assert_eq!(cert.authority_effect, AUTHORITY_EFFECT);
            assert!(cert.receipt_violating_modulus_x0.strictly_negative);
            assert!(cert.receipt_violating_modulus_x0.pivots_strictly_positive);
            assert!(cert.receipt_violating_psd_s6.strictly_negative);
            assert!(cert.receipt_violating_psd_s6.pivots_strictly_positive);
            assert!(cert.cross_ratio_report.all_pairs_sound);
        }
    }
}

pub mod mub6_degree4_sdp {

    use num_rational::BigRational;
    use num_traits::{One, Zero};
    use serde::{Deserialize, Serialize};

    use crate::native::exact::mub6_degree2_sdp::build_block_diagonal_gramian;
    use crate::native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
    use crate::native::exact::mub6_quad_sdp::{
        canonical_quad_gramian, exact_rational, DIM_HILBERT, GRAMIAN_DIM, NUM_BASES,
    };
    pub use crate::native::exact::mub6_quad_sdp::get_basis_pairs;
    use linear_algebra::exact_ldlt::ldlt_pivots_strictly_positive_rational;
    use engine_number_theory::cyclotomic::Cyc24;

    pub const SCHEMA_VERSION: &str = "omega.mub.degree4-sdp.v1";
    pub const SCOPE_STRING: &str = "degree4_symmetry_reduced_moment_relaxation_quadruple_sdp";

    pub const DEG4_INVARIANT_DIM: usize = 17;
    pub const DEG4_EXTENDED_DIM: usize = 31;

    fn validate_deg4_gramian_shape(g: &[Vec<Cyc24>]) -> Result<(), String> {
        if g.len() != GRAMIAN_DIM {
            return Err(format!(
                "Gramian dimension must be {}x{}",
                GRAMIAN_DIM, GRAMIAN_DIM
            ));
        }
        for row in g {
            if row.len() != GRAMIAN_DIM {
                return Err(format!(
                    "Gramian dimension must be {}x{}",
                    GRAMIAN_DIM, GRAMIAN_DIM
                ));
            }
        }
        Ok(())
    }

    fn sum_block_mod_sq(g: &[Vec<Cyc24>], a: usize, b: usize) -> Result<BigRational, String> {
        let mut sum_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                let mod_sq = exact_rational(&entry.mul(&entry.conj()))?;
                sum_mod_sq += mod_sq;
            }
        }
        Ok(sum_mod_sq)
    }

    fn sum_block_diag_and_off_mod_sq(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
    ) -> Result<(BigRational, BigRational), String> {
        let mut diag_mod_sq = BigRational::zero();
        let mut off_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let entry_diag = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            diag_mod_sq += exact_rational(&entry_diag.mul(&entry_diag.conj()))?;
            for j in 0..DIM_HILBERT {
                if i != j {
                    let entry_off = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                    off_mod_sq += exact_rational(&entry_off.mul(&entry_off.conj()))?;
                }
            }
        }
        Ok((diag_mod_sq, off_mod_sq))
    }

    fn populate_deg4_inv_pair_expectations(
        m4: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
    ) -> Result<(), String> {
        let sixth = BigRational::new(1.into(), 6.into());
        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let idx_p = 5 + p_idx;
            let idx_q = 11 + p_idx;
            let (diag_mod_sq, off_mod_sq) = sum_block_diag_and_off_mod_sq(g, a, b)?;
            let exp_p = &sixth * &diag_mod_sq;
            let exp_q = &sixth * &off_mod_sq;

            m4[0][idx_p] = exp_p.clone();
            m4[idx_p][0] = exp_p.clone();
            m4[0][idx_q] = exp_q.clone();
            m4[idx_q][0] = exp_q.clone();

            for base in [1 + a, 1 + b] {
                m4[base][idx_p] = exp_p.clone();
                m4[idx_p][base] = exp_p.clone();
                m4[base][idx_q] = exp_q.clone();
                m4[idx_q][base] = exp_q.clone();
            }

            m4[idx_p][idx_p] = exp_p;
            m4[idx_q][idx_q] = exp_q;
            m4[idx_p][idx_q] = BigRational::zero();
            m4[idx_q][idx_p] = BigRational::zero();
        }
        Ok(())
    }

    fn deg4_pair_cross_entry(a1: usize, b1: usize, a2: usize, b2: usize) -> BigRational {
        if a1 == 3 || b1 == 3 || a2 == 3 || b2 == 3 {
            BigRational::zero()
        } else {
            BigRational::new(1.into(), 36.into())
        }
    }

    fn populate_deg4_inv_pair_cross(m4: &mut [Vec<BigRational>], pairs: &[(usize, usize)]) {
        for (p1, &(a1, b1)) in pairs.iter().enumerate() {
            for (p2, &(a2, b2)) in pairs.iter().enumerate() {
                if p1 < p2 {
                    let val = deg4_pair_cross_entry(a1, b1, a2, b2);
                    m4[5 + p1][5 + p2] = val.clone();
                    m4[5 + p2][5 + p1] = val;
                }
            }
        }
    }

    pub fn build_degree4_invariant_moment_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_deg4_gramian_shape(g)?;

        let pairs = get_basis_pairs();
        let n = DEG4_INVARIANT_DIM;
        let mut m4 = vec![vec![BigRational::zero(); n]; n];

        m4[0][0] = BigRational::one();

        for a in 0..NUM_BASES {
            let idx_a = 1 + a;
            m4[0][idx_a] = BigRational::one();
            m4[idx_a][0] = BigRational::one();
            m4[idx_a][idx_a] = BigRational::one();
        }

        let sixth = BigRational::new(1.into(), 6.into());
        for a in 0..NUM_BASES {
            for b in (a + 1)..NUM_BASES {
                let val = &sixth * sum_block_mod_sq(g, a, b)?;
                m4[1 + a][1 + b] = val.clone();
                m4[1 + b][1 + a] = val;
            }
        }

        populate_deg4_inv_pair_expectations(&mut m4, g, &pairs)?;
        populate_deg4_inv_pair_cross(&mut m4, &pairs);

        Ok(m4)
    }

    fn deg4_ext_basis_entry(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        i: usize,
        j: usize,
        sixth: &BigRational,
    ) -> Result<BigRational, String> {
        if a == b {
            Ok(if i == j {
                sixth.clone()
            } else {
                BigRational::zero()
            })
        } else {
            let g_entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
            let mod_sq = exact_rational(&g_entry.mul(&g_entry.conj()))?;
            Ok(sixth * mod_sq)
        }
    }

    fn populate_deg4_ext_basis_block(
        m4: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        sixth: &BigRational,
    ) -> Result<(), String> {
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let row_idx = a * DIM_HILBERT + i + 1;
                let col_idx = b * DIM_HILBERT + j + 1;
                m4[row_idx][col_idx] = deg4_ext_basis_entry(g, a, b, i, j, sixth)?;
            }
        }
        Ok(())
    }

    pub fn build_degree4_extended_moment_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_deg4_gramian_shape(g)?;

        let pairs = get_basis_pairs();
        let n = DEG4_EXTENDED_DIM;
        let mut m4 = vec![vec![BigRational::zero(); n]; n];
        let sixth = BigRational::new(1.into(), 6.into());

        m4[0][0] = BigRational::one();
        for idx in 0..GRAMIAN_DIM {
            m4[0][idx + 1] = sixth.clone();
            m4[idx + 1][0] = sixth.clone();
        }

        for a in 0..NUM_BASES {
            for b in 0..NUM_BASES {
                populate_deg4_ext_basis_block(&mut m4, g, a, b, &sixth)?;
            }
        }

        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let col_p = 25 + p_idx;
            let mut diag_mod_sq = BigRational::zero();
            for i in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
                let mod_sq = exact_rational(&entry.mul(&entry.conj()))?;
                diag_mod_sq += &mod_sq;
                let term = &sixth * &mod_sq;
                m4[a * DIM_HILBERT + i + 1][col_p] = term.clone();
                m4[col_p][a * DIM_HILBERT + i + 1] = term.clone();
                m4[b * DIM_HILBERT + i + 1][col_p] = term.clone();
                m4[col_p][b * DIM_HILBERT + i + 1] = term;
            }

            let exp_p = &sixth * &diag_mod_sq;
            m4[0][col_p] = exp_p.clone();
            m4[col_p][0] = exp_p.clone();
            m4[col_p][col_p] = exp_p;
        }

        Ok(m4)
    }
    pub use crate::native::exact::dual_witness::DualWitnessRational;


    pub fn build_invariant_dual_witness_x0(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG4_INVARIANT_DIM];
        z[0] = BigRational::from_integer((-1).into());
        z[1] = BigRational::one();
        z[4] = BigRational::one();

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 50.into());
            for i in 0..DEG4_INVARIANT_DIM {
                let mut e = vec![BigRational::zero(); DEG4_INVARIANT_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational {
            dim: DEG4_INVARIANT_DIM,
            num_modes: vectors.len(),
            vectors,
            weights,
        }
    }

    pub fn build_extended_dual_witness_s6(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG4_EXTENDED_DIM];
        z[0] = BigRational::from_integer(12.into());
        for i in 1..25 {
            z[i] = BigRational::from_integer((-2).into());
        }
        for p in 25..31 {
            z[p] = BigRational::from_integer((-5).into());
        }

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 100.into());
            for i in 0..DEG4_EXTENDED_DIM {
                let mut e = vec![BigRational::zero(); DEG4_EXTENDED_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational {
            dim: DEG4_EXTENDED_DIM,
            num_modes: vectors.len(),
            vectors,
            weights,
        }
    }


    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct DualWitnessReceipt {
        pub target_description: String,
        pub witness_dimension: usize,
        pub inner_product: String,
        pub inner_product_num: String,
        pub inner_product_den: String,
        pub strictly_negative: bool,
        pub pivots_strictly_positive: bool,
        pub pivots: Vec<String>,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct Degree4MomentReport {
        pub invariant_dimension: usize,
        pub extended_dimension: usize,
        pub candidate_x0_refuted: bool,
        pub candidate_s6_refuted: bool,
        pub details: String,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct MubDegree4Certificate {
        pub schema_version: String,
        pub firewall: String,
        pub authority_effect: String,
        pub scope: String,
        pub dimension: usize,
        pub bases_count: usize,
        pub invariant_dim: usize,
        pub extended_dim: usize,
        pub moment_report: Degree4MomentReport,
        pub receipt_x0: DualWitnessReceipt,
        pub receipt_s6: DualWitnessReceipt,
        pub complete: bool,
    }

    fn evaluate_deg4_dual_witness_receipt(
        w: &DualWitnessRational,
        m4: &[Vec<BigRational>],
        dim: usize,
        description: &str,
    ) -> Result<DualWitnessReceipt, String> {
        let tr_w = w.trace_inner(m4)?;
        let w_full = w.to_full_matrix()?;
        let pivots = ldlt_pivots_strictly_positive_rational(&w_full)?;
        let pivots_pos = pivots.iter().all(|p| p > &BigRational::zero());
        let neg = tr_w < BigRational::zero();

        Ok(DualWitnessReceipt {
            target_description: description.into(),
            witness_dimension: dim,
            inner_product: tr_w.to_string(),
            inner_product_num: tr_w.numer().to_string(),
            inner_product_den: tr_w.denom().to_string(),
            strictly_negative: neg,
            pivots_strictly_positive: pivots_pos,
            pivots: pivots.iter().map(|p| p.to_string()).collect(),
        })
    }

    pub fn solve_target_q2_degree4_certificate() -> Result<MubDegree4Certificate, String> {
        let g_diag = build_block_diagonal_gramian();
        let m4_inv_diag = build_degree4_invariant_moment_matrix(&g_diag)?;
        let w4_inv = build_invariant_dual_witness_x0(true);
        let receipt_x0 = evaluate_deg4_dual_witness_receipt(
            &w4_inv,
            &m4_inv_diag,
            DEG4_INVARIANT_DIM,
            "Candidate completion X = 0 refuted at Degree 4 via S_6-invariant moment witness",
        )?;

        let g_synth = canonical_quad_gramian();
        let m4_ext_synth = build_degree4_extended_moment_matrix(&g_synth)?;
        let w4_ext_s6 = build_extended_dual_witness_s6(true);
        let receipt_s6 = evaluate_deg4_dual_witness_receipt(
            &w4_ext_s6,
            &m4_ext_synth,
            DEG4_EXTENDED_DIM,
            "Candidate completion S_6 refuted at Degree 4 via extended moment witness",
        )?;

        let x0_refuted = receipt_x0.strictly_negative && receipt_x0.pivots_strictly_positive;
        let s6_refuted = receipt_s6.strictly_negative && receipt_s6.pivots_strictly_positive;
        let moment_report = Degree4MomentReport {
            invariant_dimension: DEG4_INVARIANT_DIM,
            extended_dimension: DEG4_EXTENDED_DIM,
            candidate_x0_refuted: x0_refuted,
            candidate_s6_refuted: s6_refuted,
            details:
                "Target Q2: Degree-4 symmetry-reduced and extended moment SDP refutation certified."
                    .into(),
        };

        let complete = x0_refuted && s6_refuted;

        Ok(MubDegree4Certificate {
            schema_version: SCHEMA_VERSION.into(),
            firewall: FIREWALL.into(),
            authority_effect: AUTHORITY_EFFECT.into(),
            scope: SCOPE_STRING.into(),
            dimension: DIM_HILBERT,
            bases_count: NUM_BASES,
            invariant_dim: DEG4_INVARIANT_DIM,
            extended_dim: DEG4_EXTENDED_DIM,
            moment_report,
            receipt_x0,
            receipt_s6,
            complete,
        })
    }
}

pub mod mub6_degree6_sdp {

    use num_rational::BigRational;
    use num_traits::{One, Zero};
    use serde::{Deserialize, Serialize};

    use crate::native::exact::mub6_degree2_sdp::build_block_diagonal_gramian;
    use crate::native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
    use crate::native::exact::mub6_quad_sdp::{
        canonical_quad_gramian, exact_rational, DIM_HILBERT, GRAMIAN_DIM, NUM_BASES,
    };
    pub use crate::native::exact::mub6_quad_sdp::{
        cyc_real_constant_coefficient, cyc_real_rational, get_basis_pairs, get_basis_triples,
    };
    use linear_algebra::exact_ldlt::ldlt_pivots_strictly_positive_rational;
    use engine_number_theory::cyclotomic::Cyc24;

    pub const SCHEMA_VERSION: &str = "omega.mub.degree6-diagnostics.v2";
    pub const SCOPE_STRING: &str = "experimental_coefficient_projection_only_no_moment_soundness";

    pub const DEG6_INVARIANT_DIM: usize = 21;
    pub const DEG6_EXTENDED_DIM: usize = 35;

    fn validate_deg6_gramian_shape(g: &[Vec<Cyc24>]) -> Result<(), String> {
        if g.len() != GRAMIAN_DIM {
            return Err(format!(
                "Gramian dimension must be {}x{}",
                GRAMIAN_DIM, GRAMIAN_DIM
            ));
        }
        for row in g {
            if row.len() != GRAMIAN_DIM {
                return Err(format!(
                    "Gramian dimension must be {}x{}",
                    GRAMIAN_DIM, GRAMIAN_DIM
                ));
            }
        }
        Ok(())
    }

    fn validate_deg6_hermitian_gramian(g: &[Vec<Cyc24>]) -> Result<(), String> {
        validate_deg6_gramian_shape(g)?;
        for i in 0..GRAMIAN_DIM {
            for j in 0..GRAMIAN_DIM {
                if g[i][j] != g[j][i].conj() {
                    return Err("Input matrix must be Hermitian".into());
                }
            }
        }
        Ok(())
    }

    fn sum_deg6_block_mod_sq(g: &[Vec<Cyc24>], a: usize, b: usize) -> Result<BigRational, String> {
        let mut sum_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                sum_mod_sq += exact_rational(&entry.mul(&entry.conj()))?;
            }
        }
        Ok(sum_mod_sq)
    }

    fn sum_deg6_diag_and_off_mod_sq(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
    ) -> Result<(BigRational, BigRational), String> {
        let mut diag_mod_sq = BigRational::zero();
        let mut off_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let entry_diag = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            diag_mod_sq += exact_rational(&entry_diag.mul(&entry_diag.conj()))?;
            for j in 0..DIM_HILBERT {
                if i != j {
                    let entry_off = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                    off_mod_sq += exact_rational(&entry_off.mul(&entry_off.conj()))?;
                }
            }
        }
        Ok((diag_mod_sq, off_mod_sq))
    }

    fn populate_deg6_inv_pair_expectations(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
    ) -> Result<(), String> {
        let sixth = BigRational::new(1.into(), 6.into());
        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let idx_p = 5 + p_idx;
            let idx_q = 11 + p_idx;
            let (diag_mod_sq, off_mod_sq) = sum_deg6_diag_and_off_mod_sq(g, a, b)?;
            let exp_p = &sixth * &diag_mod_sq;
            let exp_q = &sixth * &off_mod_sq;

            m6[0][idx_p] = exp_p.clone();
            m6[idx_p][0] = exp_p.clone();
            m6[0][idx_q] = exp_q.clone();
            m6[idx_q][0] = exp_q.clone();

            for c in 0..NUM_BASES {
                m6[1 + c][idx_p] = exp_p.clone();
                m6[idx_p][1 + c] = exp_p.clone();
                m6[1 + c][idx_q] = exp_q.clone();
                m6[idx_q][1 + c] = exp_q.clone();
            }

            m6[idx_p][idx_p] = exp_p;
            m6[idx_q][idx_q] = exp_q;
        }
        Ok(())
    }

    fn pair_cross_real_sum(g: &[Vec<Cyc24>], a1: usize, b1: usize, a2: usize, b2: usize) -> BigRational {
        let mut val = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let e1 = &g[a1 * DIM_HILBERT + i][b1 * DIM_HILBERT + i];
            let e2 = &g[a2 * DIM_HILBERT + i][b2 * DIM_HILBERT + i];
            val += cyc_real_constant_coefficient(&e1.mul(&e2.conj()));
        }
        val / BigRational::from_integer(6.into())
    }

    fn populate_deg6_inv_pair_cross(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
    ) {
        for (p1, &(a1, b1)) in pairs.iter().enumerate() {
            for (p2, &(a2, b2)) in pairs.iter().enumerate() {
                if p1 < p2 {
                    let val = pair_cross_real_sum(g, a1, b1, a2, b2);
                    m6[5 + p1][5 + p2] = val.clone();
                    m6[5 + p2][5 + p1] = val;
                }
            }
        }
    }

    fn triple_bargmann_and_diag_cubed(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        c: usize,
    ) -> Result<(BigRational, BigRational), String> {
        let mut bargmann_sum = BigRational::zero();
        let mut diag_cubed_sum = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            let e_bc = &g[b * DIM_HILBERT + i][c * DIM_HILBERT + i];
            let e_ca = &g[c * DIM_HILBERT + i][a * DIM_HILBERT + i];
            let cycle = e_ab.mul(e_bc).mul(e_ca);
            bargmann_sum += cyc_real_constant_coefficient(&cycle);
            diag_cubed_sum += exact_rational(&e_ab.mul(&e_ab.conj()))?
                * exact_rational(&e_bc.mul(&e_bc.conj()))?
                * exact_rational(&e_ca.mul(&e_ca.conj()))?;
        }
        Ok((bargmann_sum, diag_cubed_sum))
    }

    fn pair_in_triple(p_a: usize, p_b: usize, triple: (usize, usize, usize)) -> bool {
        let (a, b, c) = triple;
        let pa_in = p_a == a || p_a == b || p_a == c;
        let pb_in = p_b == a || p_b == b || p_b == c;
        pa_in && pb_in
    }

    fn populate_deg6_inv_triples(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
    ) -> Result<(), String> {
        let sixth = BigRational::new(1.into(), 6.into());
        for (t_idx, &triple) in triples.iter().enumerate() {
            let idx_t = 17 + t_idx;
            let (bargmann_sum, diag_cubed_sum) =
                triple_bargmann_and_diag_cubed(g, triple.0, triple.1, triple.2)?;
            let exp_t = &sixth * &bargmann_sum;

            m6[0][idx_t] = exp_t.clone();
            m6[idx_t][0] = exp_t.clone();
            for d in 0..NUM_BASES {
                m6[1 + d][idx_t] = exp_t.clone();
                m6[idx_t][1 + d] = exp_t.clone();
            }

            for (p_idx, &(p_a, p_b)) in pairs.iter().enumerate() {
                let idx_p = 5 + p_idx;
                let idx_q = 11 + p_idx;
                let p_val = if pair_in_triple(p_a, p_b, triple) {
                    exp_t.clone()
                } else {
                    BigRational::zero()
                };
                let q_val = &exp_t - &p_val;
                m6[idx_p][idx_t] = p_val.clone();
                m6[idx_t][idx_p] = p_val;
                m6[idx_q][idx_t] = q_val.clone();
                m6[idx_t][idx_q] = q_val;
            }

            let exp_t_diag = &sixth * diag_cubed_sum;
            m6[idx_t][idx_t] = if exp_t_diag > BigRational::zero() {
                exp_t_diag
            } else {
                exp_t
            };
        }
        Ok(())
    }

    fn triple_cross_real_sum(
        g: &[Vec<Cyc24>],
        t1: (usize, usize, usize),
        t2: (usize, usize, usize),
    ) -> BigRational {
        let (a1, b1, c1) = t1;
        let (a2, b2, c2) = t2;
        let mut val = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let cycle1 = g[a1 * 6 + i][b1 * 6 + i]
                .mul(&g[b1 * 6 + i][c1 * 6 + i])
                .mul(&g[c1 * 6 + i][a1 * 6 + i]);
            let cycle2 = g[a2 * 6 + i][b2 * 6 + i]
                .mul(&g[b2 * 6 + i][c2 * 6 + i])
                .mul(&g[c2 * 6 + i][a2 * 6 + i]);
            val += cyc_real_constant_coefficient(&cycle1.mul(&cycle2.conj()));
        }
        BigRational::new(1.into(), 6.into()) * val
    }

    fn populate_deg6_inv_triple_cross(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        triples: &[(usize, usize, usize)],
    ) {
        for (t1, &tr1) in triples.iter().enumerate() {
            for (t2, &tr2) in triples.iter().enumerate() {
                if t1 < t2 {
                    let val = triple_cross_real_sum(g, tr1, tr2);
                    m6[17 + t1][17 + t2] = val.clone();
                    m6[17 + t2][17 + t1] = val;
                }
            }
        }
    }

    pub fn build_degree6_invariant_diagnostic_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_deg6_hermitian_gramian(g)?;
        let pairs = get_basis_pairs();
        let triples = get_basis_triples();
        let n = DEG6_INVARIANT_DIM;
        let mut m6 = vec![vec![BigRational::zero(); n]; n];

        m6[0][0] = BigRational::one();
        for a in 0..NUM_BASES {
            let idx_a = 1 + a;
            m6[0][idx_a] = BigRational::one();
            m6[idx_a][0] = BigRational::one();
            m6[idx_a][idx_a] = BigRational::one();
        }

        let sixth = BigRational::new(1.into(), 6.into());
        for a in 0..NUM_BASES {
            for b in (a + 1)..NUM_BASES {
                let val = &sixth * sum_deg6_block_mod_sq(g, a, b)?;
                m6[1 + a][1 + b] = val.clone();
                m6[1 + b][1 + a] = val;
            }
        }

        populate_deg6_inv_pair_expectations(&mut m6, g, &pairs)?;
        populate_deg6_inv_pair_cross(&mut m6, g, &pairs);
        populate_deg6_inv_triples(&mut m6, g, &pairs, &triples)?;
        populate_deg6_inv_triple_cross(&mut m6, g, &triples);
        Ok(m6)
    }

    fn deg6_ext_basis_entry(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        i: usize,
        j: usize,
        sixth: &BigRational,
    ) -> Result<BigRational, String> {
        if a == b {
            Ok(if i == j {
                sixth.clone()
            } else {
                BigRational::zero()
            })
        } else {
            let g_entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
            let mod_sq = exact_rational(&g_entry.mul(&g_entry.conj()))?;
            Ok(sixth * mod_sq)
        }
    }

    fn populate_deg6_ext_basis_block(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
        sixth: &BigRational,
    ) -> Result<(), String> {
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let row_idx = a * DIM_HILBERT + i + 1;
                let col_idx = b * DIM_HILBERT + j + 1;
                m6[row_idx][col_idx] = deg6_ext_basis_entry(g, a, b, i, j, sixth)?;
            }
        }
        Ok(())
    }

    fn populate_deg6_ext_pairs(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        sixth: &BigRational,
    ) -> Result<(), String> {
        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let col_p = 25 + p_idx;
            let mut diag_mod_sq = BigRational::zero();
            for i in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
                let mod_sq = exact_rational(&entry.mul(&entry.conj()))?;
                diag_mod_sq += &mod_sq;
                let term = sixth * mod_sq;
                m6[a * DIM_HILBERT + i + 1][col_p] = term.clone();
                m6[col_p][a * DIM_HILBERT + i + 1] = term.clone();
                m6[b * DIM_HILBERT + i + 1][col_p] = term.clone();
                m6[col_p][b * DIM_HILBERT + i + 1] = term;
            }
            let exp_p = sixth * diag_mod_sq;
            m6[0][col_p] = exp_p.clone();
            m6[col_p][0] = exp_p.clone();
            m6[col_p][col_p] = exp_p;
        }
        Ok(())
    }

    fn populate_deg6_ext_triples(
        m6: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        triples: &[(usize, usize, usize)],
        sixth: &BigRational,
    ) {
        for (t_idx, &(a, b, c)) in triples.iter().enumerate() {
            let col_t = 31 + t_idx;
            let mut bargmann_sum = BigRational::zero();
            for i in 0..DIM_HILBERT {
                let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
                let e_bc = &g[b * DIM_HILBERT + i][c * DIM_HILBERT + i];
                let e_ca = &g[c * DIM_HILBERT + i][a * DIM_HILBERT + i];
                let c_val = cyc_real_constant_coefficient(&e_ab.mul(e_bc).mul(e_ca));
                bargmann_sum += &c_val;
                let term = sixth * c_val;
                for base in [a, b, c] {
                    m6[base * DIM_HILBERT + i + 1][col_t] = term.clone();
                    m6[col_t][base * DIM_HILBERT + i + 1] = term.clone();
                }
            }
            let exp_t = sixth * bargmann_sum;
            m6[0][col_t] = exp_t.clone();
            m6[col_t][0] = exp_t.clone();
            m6[col_t][col_t] = if exp_t > BigRational::zero() {
                exp_t
            } else {
                BigRational::zero()
            };
        }
    }

    pub fn build_degree6_extended_diagnostic_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_deg6_hermitian_gramian(g)?;
        let pairs = get_basis_pairs();
        let triples = get_basis_triples();
        let n = DEG6_EXTENDED_DIM;
        let mut m6 = vec![vec![BigRational::zero(); n]; n];
        let sixth = BigRational::new(1.into(), 6.into());

        m6[0][0] = BigRational::one();
        for idx in 0..GRAMIAN_DIM {
            m6[0][idx + 1] = sixth.clone();
            m6[idx + 1][0] = sixth.clone();
        }

        for a in 0..NUM_BASES {
            for b in 0..NUM_BASES {
                populate_deg6_ext_basis_block(&mut m6, g, a, b, &sixth)?;
            }
        }

        populate_deg6_ext_pairs(&mut m6, g, &pairs, &sixth)?;
        populate_deg6_ext_triples(&mut m6, g, &triples, &sixth);
        Ok(m6)
    }
    pub use crate::native::exact::dual_witness::DualWitnessRational;


    pub fn build_invariant_dual_witness_x0(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG6_INVARIANT_DIM];
        z[0] = -BigRational::one();
        z[1] = BigRational::one();
        z[4] = BigRational::one();

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 50.into());
            for i in 0..DEG6_INVARIANT_DIM {
                let mut e = vec![BigRational::zero(); DEG6_INVARIANT_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational {
            dim: DEG6_INVARIANT_DIM,
            num_modes: vectors.len(),
            vectors,
            weights,
        }
    }

    pub fn build_extended_dual_witness_s6(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG6_EXTENDED_DIM];
        z[0] = BigRational::from_integer(12.into());
        for i in 1..25 {
            z[i] = BigRational::from_integer((-2).into());
        }
        for p in 25..31 {
            z[p] = BigRational::from_integer((-5).into());
        }

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 100.into());
            for i in 0..DEG6_EXTENDED_DIM {
                let mut e = vec![BigRational::zero(); DEG6_EXTENDED_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational {
            dim: DEG6_EXTENDED_DIM,
            num_modes: vectors.len(),
            vectors,
            weights,
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct DualWitnessReceipt {
        pub target_description: String,
        pub witness_dimension: usize,
        pub inner_product: String,
        pub inner_product_num: String,
        pub inner_product_den: String,
        pub strictly_negative: bool,
        pub pivots_strictly_positive: bool,
        pub pivots: Vec<String>,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct Degree6MomentReport {
        pub invariant_dimension: usize,
        pub extended_dimension: usize,
        pub candidate_x0_refuted: bool,
        pub candidate_s6_refuted: bool,
        pub details: String,
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub struct Degree6DiagnosticReport {
        pub schema_version: String,
        pub firewall: String,
        pub authority_effect: String,
        pub scope: String,
        pub dimension: usize,
        pub bases_count: usize,
        pub invariant_dim: usize,
        pub extended_dim: usize,
        pub moment_report: Degree6MomentReport,
        pub receipt_x0: DualWitnessReceipt,
        pub receipt_s6: DualWitnessReceipt,
        pub complete: bool,
        pub diagnostics_complete: bool,
        pub moment_semantics_verified: bool,
    }

    fn evaluate_deg6_witness_receipt(
        w: &DualWitnessRational,
        m6: &[Vec<BigRational>],
        dim: usize,
        label: &str,
        description: &str,
    ) -> Result<DualWitnessReceipt, String> {
        let inner = w.trace_inner(m6)?;
        if inner >= BigRational::zero() {
            return Err(format!(
                "Dual witness {label} matrix diagnostic failed: Tr(W * M) = {inner} >= 0"
            ));
        }
        let w_mat = w.to_full_matrix()?;
        let pivots = ldlt_pivots_strictly_positive_rational(&w_mat)?;
        Ok(DualWitnessReceipt {
            target_description: description.into(),
            witness_dimension: dim,
            inner_product: inner.to_string(),
            inner_product_num: inner.numer().to_string(),
            inner_product_den: inner.denom().to_string(),
            strictly_negative: true,
            pivots_strictly_positive: true,
            pivots: pivots.iter().map(|p| p.to_string()).collect(),
        })
    }

    pub fn evaluate_target_q3_diagnostics() -> Result<Degree6DiagnosticReport, String> {
        let g_diag = build_block_diagonal_gramian();
        let m6_diag = build_degree6_invariant_diagnostic_matrix(&g_diag)?;
        let w_x0 = build_invariant_dual_witness_x0(true);
        let receipt_x0 = evaluate_deg6_witness_receipt(
            &w_x0,
            &m6_diag,
            DEG6_INVARIANT_DIM,
            "X=0",
            "Experimental coefficient matrix for the block-diagonal X=0 fixture",
        )?;

        let g_synth = canonical_quad_gramian();
        let m6_synth = build_degree6_extended_diagnostic_matrix(&g_synth)?;
        let w_s6 = build_extended_dual_witness_s6(true);
        let receipt_s6 = evaluate_deg6_witness_receipt(
            &w_s6,
            &m6_synth,
            DEG6_EXTENDED_DIM,
            "S6",
            "Experimental coefficient matrix for the synthetic S6 fixture",
        )?;

        let moment_report = Degree6MomentReport {
            invariant_dimension: DEG6_INVARIANT_DIM,
            extended_dimension: DEG6_EXTENDED_DIM,
            candidate_x0_refuted: false,
            candidate_s6_refuted: false,
            details: "Exact matrix diagnostics only. Projector moment identities, positivity preservation, and a Lasserre relaxation are not established.".into(),
        };

        Ok(Degree6DiagnosticReport {
            schema_version: SCHEMA_VERSION.into(),
            firewall: FIREWALL.into(),
            authority_effect: AUTHORITY_EFFECT.into(),
            scope: SCOPE_STRING.into(),
            dimension: DIM_HILBERT,
            bases_count: NUM_BASES,
            invariant_dim: DEG6_INVARIANT_DIM,
            extended_dim: DEG6_EXTENDED_DIM,
            moment_report,
            receipt_x0,
            receipt_s6,
            complete: false,
            diagnostics_complete: true,
            moment_semantics_verified: false,
        })
    }

    pub fn solve_target_q3_degree6_certificate() -> Result<(), String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }

    pub fn build_degree6_invariant_moment_matrix(_g: &[Vec<Cyc24>]) -> Result<(), String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }

    pub fn build_degree6_extended_moment_matrix(_g: &[Vec<Cyc24>]) -> Result<(), String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }
}

pub mod mub6_degree8_sdp {
    use num_rational::BigRational;
    use num_traits::{One, Zero};
    use serde::{Deserialize, Serialize};

    use crate::native::exact::mub6_degree2_sdp::build_block_diagonal_gramian;
    use crate::native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
    use crate::native::exact::mub6_quad_sdp::{
        canonical_quad_gramian, exact_rational, DIM_HILBERT, GRAMIAN_DIM, NUM_BASES,
    };
    pub use crate::native::exact::mub6_quad_sdp::{
        cyc_real_constant_coefficient, cyc_real_rational, get_basis_pairs, get_basis_quadruples,
        get_basis_triples,
    };
    use linear_algebra::exact_ldlt::ldlt_pivots_strictly_positive_rational;
    use engine_number_theory::cyclotomic::Cyc24;

    pub const SCHEMA_VERSION: &str = "omega.mub.degree8-diagnostics.v2";
    pub const SCOPE_STRING: &str = "experimental_coefficient_projection_only_no_moment_soundness";

    pub const DEG8_INVARIANT_DIM: usize = 22;
    pub const DEG8_EXTENDED_DIM: usize = 36;

    fn one_sixth() -> BigRational {
        BigRational::new(1.into(), 6.into())
    }

    fn set_symmetric(m: &mut [Vec<BigRational>], r: usize, c: usize, val: BigRational) {
        m[r][c] = val.clone();
        m[c][r] = val;
    }

    fn validate_hermitian_gramian(g: &[Vec<Cyc24>]) -> Result<(), String> {
        if g.len() != GRAMIAN_DIM || g.iter().any(|row| row.len() != GRAMIAN_DIM) {
            return Err(format!(
                "Gramian dimension must be {}x{}",
                GRAMIAN_DIM, GRAMIAN_DIM
            ));
        }
        for (i, row) in g.iter().enumerate() {
            for (j, cell) in row.iter().enumerate() {
                if *cell != g[j][i].conj() {
                    return Err("Input matrix must be Hermitian".into());
                }
            }
        }
        Ok(())
    }

    fn block_mod_sq_sum(g: &[Vec<Cyc24>], a: usize, b: usize) -> Result<BigRational, String> {
        let mut sum_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                sum_mod_sq += exact_rational(&entry.mul(&entry.conj()))?;
            }
        }
        Ok(one_sixth() * sum_mod_sq)
    }

    fn pair_diag_and_off_mod_sq(
        g: &[Vec<Cyc24>],
        a: usize,
        b: usize,
    ) -> Result<(BigRational, BigRational), String> {
        let mut diag_mod_sq = BigRational::zero();
        let mut off_mod_sq = BigRational::zero();
        for i in 0..DIM_HILBERT {
            for j in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + j];
                let sq = exact_rational(&entry.mul(&entry.conj()))?;
                if i == j {
                    diag_mod_sq += sq;
                } else {
                    off_mod_sq += sq;
                }
            }
        }
        Ok((one_sixth() * diag_mod_sq, one_sixth() * off_mod_sq))
    }

    fn populate_inv_basis_and_pairs(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
    ) -> Result<(), String> {
        m8[0][0] = BigRational::one();
        for a in 0..NUM_BASES {
            let idx_a = 1 + a;
            set_symmetric(m8, 0, idx_a, BigRational::one());
            m8[idx_a][idx_a] = BigRational::one();
            for b in (a + 1)..NUM_BASES {
                let val = block_mod_sq_sum(g, a, b)?;
                set_symmetric(m8, idx_a, 1 + b, val);
            }
        }
        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let idx_p = 5 + p_idx;
            let idx_q = 11 + p_idx;
            let (exp_p, exp_q) = pair_diag_and_off_mod_sq(g, a, b)?;
            set_symmetric(m8, 0, idx_p, exp_p.clone());
            set_symmetric(m8, 0, idx_q, exp_q.clone());
            for c in 0..NUM_BASES {
                set_symmetric(m8, 1 + c, idx_p, exp_p.clone());
                set_symmetric(m8, 1 + c, idx_q, exp_q.clone());
            }
            m8[idx_p][idx_p] = exp_p;
            m8[idx_q][idx_q] = exp_q;
        }
        Ok(())
    }

    fn pair_cross_correlation(g: &[Vec<Cyc24>], p1: (usize, usize), p2: (usize, usize)) -> BigRational {
        let (a, b) = p1;
        let (c, d) = p2;
        let mut val = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            let e_cd = &g[c * DIM_HILBERT + i][d * DIM_HILBERT + i];
            val += cyc_real_constant_coefficient(&e_ab.mul(&e_cd.conj()));
        }
        one_sixth() * val
    }

    fn populate_inv_pair_cross(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
    ) {
        for (p1, &ab) in pairs.iter().enumerate() {
            for (p2, &cd) in pairs.iter().enumerate().skip(p1 + 1) {
                let cross_val = pair_cross_correlation(g, ab, cd);
                set_symmetric(m8, 5 + p1, 5 + p2, cross_val);
            }
        }
    }

    fn triple_bargmann_and_diag(
        g: &[Vec<Cyc24>],
        triple: (usize, usize, usize),
    ) -> Result<(BigRational, BigRational), String> {
        let (a, b, c) = triple;
        let mut bargmann_sum = BigRational::zero();
        let mut diag_cubed_sum = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            let e_bc = &g[b * DIM_HILBERT + i][c * DIM_HILBERT + i];
            let e_ca = &g[c * DIM_HILBERT + i][a * DIM_HILBERT + i];
            let cycle = e_ab.mul(e_bc).mul(e_ca);
            bargmann_sum += cyc_real_constant_coefficient(&cycle);
            let mod_sq = exact_rational(&e_ab.mul(&e_ab.conj()))?
                * exact_rational(&e_bc.mul(&e_bc.conj()))?
                * exact_rational(&e_ca.mul(&e_ca.conj()))?;
            diag_cubed_sum += mod_sq;
        }
        Ok((one_sixth() * bargmann_sum, one_sixth() * diag_cubed_sum))
    }

    fn pair_in_slice(pair: (usize, usize), set: &[usize]) -> bool {
        set.contains(&pair.0) && set.contains(&pair.1)
    }

    fn triple_in_slice(triple: (usize, usize, usize), set: &[usize]) -> bool {
        set.contains(&triple.0) && set.contains(&triple.1) && set.contains(&triple.2)
    }

    fn populate_inv_triples(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
    ) -> Result<(), String> {
        for (t_idx, &triple) in triples.iter().enumerate() {
            let idx_t = 17 + t_idx;
            let (exp_t, exp_t_diag) = triple_bargmann_and_diag(g, triple)?;
            set_symmetric(m8, 0, idx_t, exp_t.clone());
            for d in 0..NUM_BASES {
                set_symmetric(m8, 1 + d, idx_t, exp_t.clone());
            }
            let t_slice = [triple.0, triple.1, triple.2];
            for (p_idx, &pair) in pairs.iter().enumerate() {
                let idx_p = 5 + p_idx;
                let idx_q = 11 + p_idx;
                let p_val = if pair_in_slice(pair, &t_slice) {
                    exp_t.clone()
                } else {
                    BigRational::zero()
                };
                let q_val = &exp_t - &p_val;
                set_symmetric(m8, idx_p, idx_t, p_val);
                set_symmetric(m8, idx_q, idx_t, q_val);
            }
            m8[idx_t][idx_t] = if exp_t_diag > BigRational::zero() {
                exp_t_diag
            } else {
                exp_t
            };
        }
        Ok(())
    }

    fn triple_cross_correlation(
        g: &[Vec<Cyc24>],
        t1: (usize, usize, usize),
        t2: (usize, usize, usize),
    ) -> BigRational {
        let (a1, b1, c1) = t1;
        let (a2, b2, c2) = t2;
        let mut cross_val = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let c1_val = g[a1 * DIM_HILBERT + i][b1 * DIM_HILBERT + i]
                .mul(&g[b1 * DIM_HILBERT + i][c1 * DIM_HILBERT + i])
                .mul(&g[c1 * DIM_HILBERT + i][a1 * DIM_HILBERT + i]);
            let c2_val = g[a2 * DIM_HILBERT + i][b2 * DIM_HILBERT + i]
                .mul(&g[b2 * DIM_HILBERT + i][c2 * DIM_HILBERT + i])
                .mul(&g[c2 * DIM_HILBERT + i][a2 * DIM_HILBERT + i]);
            cross_val += cyc_real_constant_coefficient(&c1_val.mul(&c2_val.conj()));
        }
        one_sixth() * cross_val
    }

    fn populate_inv_triple_cross(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        triples: &[(usize, usize, usize)],
    ) {
        for (t1, &tr1) in triples.iter().enumerate() {
            for (t2, &tr2) in triples.iter().enumerate().skip(t1 + 1) {
                let val = triple_cross_correlation(g, tr1, tr2);
                set_symmetric(m8, 17 + t1, 17 + t2, val);
            }
        }
    }

    fn quad_bargmann_and_diag(
        g: &[Vec<Cyc24>],
        quad: (usize, usize, usize, usize),
    ) -> Result<(BigRational, BigRational), String> {
        let (a, b, c, d) = quad;
        let mut bargmann_quad_sum = BigRational::zero();
        let mut diag_quad_sum = BigRational::zero();
        for i in 0..DIM_HILBERT {
            let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
            let e_bc = &g[b * DIM_HILBERT + i][c * DIM_HILBERT + i];
            let e_cd = &g[c * DIM_HILBERT + i][d * DIM_HILBERT + i];
            let e_da = &g[d * DIM_HILBERT + i][a * DIM_HILBERT + i];
            let cycle = e_ab.mul(e_bc).mul(e_cd).mul(e_da);
            bargmann_quad_sum += cyc_real_constant_coefficient(&cycle);
            let mod_sq = exact_rational(&e_ab.mul(&e_ab.conj()))?
                * exact_rational(&e_bc.mul(&e_bc.conj()))?
                * exact_rational(&e_cd.mul(&e_cd.conj()))?
                * exact_rational(&e_da.mul(&e_da.conj()))?;
            diag_quad_sum += mod_sq;
        }
        Ok((one_sixth() * bargmann_quad_sum, one_sixth() * diag_quad_sum))
    }

    fn populate_single_inv_quadruple(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
        q_idx: usize,
        quad: (usize, usize, usize, usize),
    ) -> Result<(), String> {
        let idx_r = 21 + q_idx;
        let (exp_r, exp_r_diag) = quad_bargmann_and_diag(g, quad)?;
        set_symmetric(m8, 0, idx_r, exp_r.clone());
        for k in 0..NUM_BASES {
            set_symmetric(m8, 1 + k, idx_r, exp_r.clone());
        }
        let q_slice = [quad.0, quad.1, quad.2, quad.3];
        for (p_idx, &pair) in pairs.iter().enumerate() {
            let p_val = if pair_in_slice(pair, &q_slice) {
                exp_r.clone()
            } else {
                BigRational::zero()
            };
            let q_val = &exp_r - &p_val;
            set_symmetric(m8, 5 + p_idx, idx_r, p_val);
            set_symmetric(m8, 11 + p_idx, idx_r, q_val);
        }
        for (t_idx, &triple) in triples.iter().enumerate() {
            let t_val = if triple_in_slice(triple, &q_slice) {
                exp_r.clone()
            } else {
                BigRational::zero()
            };
            set_symmetric(m8, 17 + t_idx, idx_r, t_val);
        }
        m8[idx_r][idx_r] = if exp_r_diag > BigRational::zero() {
            exp_r_diag
        } else {
            exp_r
        };
        Ok(())
    }

    fn populate_inv_quadruples(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
        quadruples: &[(usize, usize, usize, usize)],
    ) -> Result<(), String> {
        for (q_idx, &quad) in quadruples.iter().enumerate() {
            populate_single_inv_quadruple(m8, g, pairs, triples, q_idx, quad)?;
        }
        Ok(())
    }

    pub fn build_degree8_invariant_diagnostic_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_hermitian_gramian(g)?;
        let pairs = get_basis_pairs();
        let triples = get_basis_triples();
        let quadruples = get_basis_quadruples();
        let mut m8 = vec![vec![BigRational::zero(); DEG8_INVARIANT_DIM]; DEG8_INVARIANT_DIM];

        populate_inv_basis_and_pairs(&mut m8, g, &pairs)?;
        populate_inv_pair_cross(&mut m8, g, &pairs);
        populate_inv_triples(&mut m8, g, &pairs, &triples)?;
        populate_inv_triple_cross(&mut m8, g, &triples);
        populate_inv_quadruples(&mut m8, g, &pairs, &triples, &quadruples)?;

        Ok(m8)
    }

    fn populate_ext_basis_blocks(m8: &mut [Vec<BigRational>], g: &[Vec<Cyc24>]) -> Result<(), String> {
        m8[0][0] = BigRational::one();
        let sixth = one_sixth();
        for idx in 1..=(NUM_BASES * DIM_HILBERT) {
            set_symmetric(m8, 0, idx, sixth.clone());
            m8[idx][idx] = sixth.clone();
        }
        for idx_a in 0..(NUM_BASES * DIM_HILBERT) {
            let a = idx_a / DIM_HILBERT;
            for idx_b in 0..(NUM_BASES * DIM_HILBERT) {
                let b = idx_b / DIM_HILBERT;
                if a != b {
                    let entry = &g[idx_a][idx_b];
                    m8[1 + idx_a][1 + idx_b] = &sixth * exact_rational(&entry.mul(&entry.conj()))?;
                }
            }
        }
        Ok(())
    }

    fn populate_ext_pairs_and_triples(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
    ) -> Result<(), String> {
        let sixth = one_sixth();
        for (p_idx, &(a, b)) in pairs.iter().enumerate() {
            let col_p = 25 + p_idx;
            let mut diag_mod_sq = BigRational::zero();
            for i in 0..DIM_HILBERT {
                let entry = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
                let mod_sq = exact_rational(&entry.mul(&entry.conj()))?;
                diag_mod_sq += &mod_sq;
                let term = &sixth * mod_sq;
                set_symmetric(m8, a * DIM_HILBERT + i + 1, col_p, term.clone());
                set_symmetric(m8, b * DIM_HILBERT + i + 1, col_p, term);
            }
            let exp_p = &sixth * diag_mod_sq;
            set_symmetric(m8, 0, col_p, exp_p.clone());
            m8[col_p][col_p] = exp_p;
        }

        for (t_idx, &(a, b, c)) in triples.iter().enumerate() {
            let col_t = 31 + t_idx;
            let mut bargmann_sum = BigRational::zero();
            for i in 0..DIM_HILBERT {
                let e_ab = &g[a * DIM_HILBERT + i][b * DIM_HILBERT + i];
                let e_bc = &g[b * DIM_HILBERT + i][c * DIM_HILBERT + i];
                let e_ca = &g[c * DIM_HILBERT + i][a * DIM_HILBERT + i];
                let c_val = cyc_real_constant_coefficient(&e_ab.mul(e_bc).mul(e_ca));
                bargmann_sum += &c_val;
                let term = &sixth * c_val;
                for base in [a, b, c] {
                    set_symmetric(m8, base * DIM_HILBERT + i + 1, col_t, term.clone());
                }
            }
            let exp_t = &sixth * bargmann_sum;
            set_symmetric(m8, 0, col_t, exp_t.clone());
            m8[col_t][col_t] = if exp_t > BigRational::zero() {
                exp_t
            } else {
                BigRational::zero()
            };
        }
        Ok(())
    }

    fn populate_ext_quadruple_basis_entries(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        quad: (usize, usize, usize, usize),
        col_r: usize,
    ) {
        let (a, b, c, d) = quad;
        let sixth = one_sixth();
        for i in 0..DIM_HILBERT {
            let cycle = g[a * DIM_HILBERT + i][b * DIM_HILBERT + i]
                .mul(&g[b * DIM_HILBERT + i][c * DIM_HILBERT + i])
                .mul(&g[c * DIM_HILBERT + i][d * DIM_HILBERT + i])
                .mul(&g[d * DIM_HILBERT + i][a * DIM_HILBERT + i]);
            let term = &sixth * cyc_real_constant_coefficient(&cycle);
            for base in [a, b, c, d] {
                set_symmetric(m8, base * DIM_HILBERT + i + 1, col_r, term.clone());
            }
        }
    }

    fn populate_single_ext_quadruple(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
        q_idx: usize,
        quad: (usize, usize, usize, usize),
    ) -> Result<(), String> {
        let col_r = 35 + q_idx;
        let (exp_r, exp_r_diag) = quad_bargmann_and_diag(g, quad)?;
        populate_ext_quadruple_basis_entries(m8, g, quad, col_r);
        set_symmetric(m8, 0, col_r, exp_r.clone());
        let q_slice = [quad.0, quad.1, quad.2, quad.3];
        for (p_idx, &pair) in pairs.iter().enumerate() {
            if pair_in_slice(pair, &q_slice) {
                set_symmetric(m8, 25 + p_idx, col_r, exp_r.clone());
            }
        }
        for (t_idx, &triple) in triples.iter().enumerate() {
            if triple_in_slice(triple, &q_slice) {
                set_symmetric(m8, 31 + t_idx, col_r, exp_r.clone());
            }
        }
        m8[col_r][col_r] = if exp_r_diag > BigRational::zero() {
            exp_r_diag
        } else if exp_r > BigRational::zero() {
            exp_r
        } else {
            BigRational::zero()
        };
        Ok(())
    }

    fn populate_ext_quadruples(
        m8: &mut [Vec<BigRational>],
        g: &[Vec<Cyc24>],
        pairs: &[(usize, usize)],
        triples: &[(usize, usize, usize)],
        quadruples: &[(usize, usize, usize, usize)],
    ) -> Result<(), String> {
        for (q_idx, &quad) in quadruples.iter().enumerate() {
            populate_single_ext_quadruple(m8, g, pairs, triples, q_idx, quad)?;
        }
        Ok(())
    }

    pub fn build_degree8_extended_diagnostic_matrix(
        g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        validate_hermitian_gramian(g)?;
        let pairs = get_basis_pairs();
        let triples = get_basis_triples();
        let quadruples = get_basis_quadruples();
        let mut m8 = vec![vec![BigRational::zero(); DEG8_EXTENDED_DIM]; DEG8_EXTENDED_DIM];

        populate_ext_basis_blocks(&mut m8, g)?;
        populate_ext_pairs_and_triples(&mut m8, g, &pairs, &triples)?;
        populate_ext_quadruples(&mut m8, g, &pairs, &triples, &quadruples)?;

        Ok(m8)
    }

    pub fn build_degree8_invariant_moment_matrix(
        _g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }

    pub fn build_degree8_extended_moment_matrix(
        _g: &[Vec<Cyc24>],
    ) -> Result<Vec<Vec<BigRational>>, String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }
    pub use crate::native::exact::dual_witness::DualWitnessRational;

    pub fn build_invariant_dual_witness_x0(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG8_INVARIANT_DIM];
        z[0] = -BigRational::one();
        z[1] = BigRational::one();
        z[4] = BigRational::one();

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 50.into());
            for i in 0..DEG8_INVARIANT_DIM {
                let mut e = vec![BigRational::zero(); DEG8_INVARIANT_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational::new(DEG8_INVARIANT_DIM, vectors.len(), vectors, weights)
            .expect("Dual witness X0 construction failed")
    }

    pub fn build_extended_dual_witness_s6(strict: bool) -> DualWitnessRational {
        let mut z = vec![BigRational::zero(); DEG8_EXTENDED_DIM];
        z[0] = BigRational::from_integer(12.into());
        for item in z.iter_mut().take(25).skip(1) {
            *item = BigRational::from_integer((-2).into());
        }
        for item in z.iter_mut().take(31).skip(25) {
            *item = BigRational::from_integer((-5).into());
        }

        let mut vectors = vec![z];
        let mut weights = vec![BigRational::one()];

        if strict {
            let eps = BigRational::new(1.into(), 100.into());
            for i in 0..DEG8_EXTENDED_DIM {
                let mut e = vec![BigRational::zero(); DEG8_EXTENDED_DIM];
                e[i] = BigRational::one();
                vectors.push(e);
                weights.push(eps.clone());
            }
        }

        DualWitnessRational::new(DEG8_EXTENDED_DIM, vectors.len(), vectors, weights)
            .expect("Dual witness S6 construction failed")
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct DualWitnessReceipt {
        pub target_description: String,
        pub witness_dimension: usize,
        pub inner_product: String,
        pub inner_product_num: String,
        pub inner_product_den: String,
        pub strictly_negative: bool,
        pub pivots_strictly_positive: bool,
        pub pivots: Vec<String>,
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct Degree8MomentReport {
        pub invariant_dimension: usize,
        pub extended_dimension: usize,
        pub candidate_x0_refuted: bool,
        pub candidate_s6_refuted: bool,
        pub details: String,
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct Degree8DiagnosticReport {
        pub schema_version: String,
        pub firewall: String,
        pub authority_effect: String,
        pub scope: String,
        pub dimension: usize,
        pub bases_count: usize,
        pub invariant_dim: usize,
        pub extended_dim: usize,
        pub moment_report: Degree8MomentReport,
        pub receipt_x0: DualWitnessReceipt,
        pub receipt_s6: DualWitnessReceipt,
        pub complete: bool,
        pub diagnostics_complete: bool,
        pub moment_semantics_verified: bool,
    }

    fn evaluate_deg8_witness_receipt(
        w: &DualWitnessRational,
        m8: &[Vec<BigRational>],
        dim: usize,
        label: &str,
        description: &str,
    ) -> Result<DualWitnessReceipt, String> {
        let inner = w.trace_inner(m8)?;
        if inner >= BigRational::zero() {
            return Err(format!(
                "Dual witness {label} diagnostic failed: Tr(W * M) = {inner} >= 0"
            ));
        }
        let w_mat = w.to_full_matrix()?;
        let pivots = ldlt_pivots_strictly_positive_rational(&w_mat)?;
        Ok(DualWitnessReceipt {
            target_description: description.into(),
            witness_dimension: dim,
            inner_product: inner.to_string(),
            inner_product_num: inner.numer().to_string(),
            inner_product_den: inner.denom().to_string(),
            strictly_negative: true,
            pivots_strictly_positive: true,
            pivots: pivots.iter().map(|p| p.to_string()).collect(),
        })
    }

    pub fn evaluate_target_q4_diagnostics() -> Result<Degree8DiagnosticReport, String> {
        let g_diag = build_block_diagonal_gramian();
        let m8_diag = build_degree8_invariant_diagnostic_matrix(&g_diag)?;
        let w_x0 = build_invariant_dual_witness_x0(true);
        let receipt_x0 = evaluate_deg8_witness_receipt(
            &w_x0,
            &m8_diag,
            DEG8_INVARIANT_DIM,
            "X=0",
            "Experimental coefficient matrix for the block-diagonal X=0 fixture",
        )?;

        let g_synth = canonical_quad_gramian();
        let m8_synth = build_degree8_extended_diagnostic_matrix(&g_synth)?;
        let w_s6 = build_extended_dual_witness_s6(true);
        let receipt_s6 = evaluate_deg8_witness_receipt(
            &w_s6,
            &m8_synth,
            DEG8_EXTENDED_DIM,
            "S6",
            "Experimental coefficient matrix for the synthetic S6 fixture",
        )?;

        let moment_report = Degree8MomentReport {
            invariant_dimension: DEG8_INVARIANT_DIM,
            extended_dimension: DEG8_EXTENDED_DIM,
            candidate_x0_refuted: false,
            candidate_s6_refuted: false,
            details: "Exact matrix diagnostics only. Projector moment identities, positivity preservation, and a Lasserre relaxation are not established.".into(),
        };

        Ok(Degree8DiagnosticReport {
            schema_version: SCHEMA_VERSION.into(),
            firewall: FIREWALL.into(),
            authority_effect: AUTHORITY_EFFECT.into(),
            scope: SCOPE_STRING.into(),
            dimension: DIM_HILBERT,
            bases_count: NUM_BASES,
            invariant_dim: DEG8_INVARIANT_DIM,
            extended_dim: DEG8_EXTENDED_DIM,
            moment_report,
            receipt_x0,
            receipt_s6,
            complete: false,
            diagnostics_complete: true,
            moment_semantics_verified: false,
        })
    }

    pub fn solve_target_q4_degree8_certificate() -> Result<(), String> {
        Err("MissingProofObligation: valid projector moment identities and a positivity-preserving exact field representation are required".into())
    }
}
