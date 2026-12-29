//! Tao `S_6` seed-triple cover module with fail-closed pairwise-MU prechecks.
//!
//! AuthorityEffect: None.
//! Verifies on terms of exact `Q(zeta_24)` inner products whether a 3-basis candidate
//! triple is pairwise mutually unbiased before running any 5-torus interval cover.
//! Because `F_6(0,0)` and `S_6` share column `0` (`|(F_6* S_6)_{0,0}|^2 = 36 != 6`),
//! `{I_6, F_6(0,0), S_6 / sqrt(6)}` fails the pairwise-MU precheck and all Tao seed
//! cover/reflection entrypoints fail closed (`complete = false`, `mub_nonexistence_established = false`).

use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

use crate::native::exact::d6_exact_curvature_cochain::{ExactVec, D};
use crate::native::exact::mub6_basis_cover::{
    certify_basis_box_excludes_fourth_for_triple, BasisBox,
};
use crate::native::exact::mub6_cover::{cover_region, EnclosedTriple};
use crate::native::exact::mub6_cover_run::{
    cover_region_prefiltered, gauge_fixed_torus_region, presplit_region, run_cover_parallel_with,
    CoverCertificate, EnclosedTripleF64,
};
use crate::native::exact::mub6_f6_chart::f6_family_columns;
use crate::native::exact::mub6_interval_cover::VectorBox;
use crate::native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6;
use crate::native::exact::szollosi_triad_solver::tao_s6_matrix;
use engine_kernel::interval::Interval;
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::ri;
use engine_number_theory::rational::rq;

pub use crate::native::exact::mub6_field::inv_sqrt6;
pub use crate::native::exact::mub6_zerorel_variety::{
    verify_triple_pairwise_mu, verify_unnormalized_chm_pair_mu, PairwiseMuPrecheckError,
};

fn refused_cover_certificate(label: &str) -> CoverCertificate {
    CoverCertificate {
        region_label: format!("{label}:REFUSED_NON_PAIRWISE_MU_SEED_TRIPLE"),
        certified: 0,
        off_torus: 0,
        uncertified: 1,
        complete: false,
        min_gap: None,
        max_depth_used: 0,
    }
}

pub fn tao_s6_columns() -> [ExactVec; D] {
    let s6 = tao_s6_matrix();
    let s = inv_sqrt6();
    std::array::from_fn(|col| std::array::from_fn(|row| s6[row][col].mul(&s)))
}

pub fn tao_seed_triple_columns() -> Vec<ExactVec> {
    let mut cols = Vec::with_capacity(3 * D);
    for idx in 0..D {
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        v[idx] = Cyc24::rat(ri(1));
        cols.push(v);
    }
    cols.extend_from_slice(&f6_family_columns(0, 0));
    cols.extend_from_slice(&tao_s6_columns());
    cols
}

pub fn verify_tao_seed_triple_pairwise_mu() -> Result<(), PairwiseMuPrecheckError> {
    verify_triple_pairwise_mu(&tao_seed_triple_columns())
}

pub fn tao_seed_triple_is_pairwise_mu() -> bool {
    verify_tao_seed_triple_pairwise_mu().is_ok()
}

pub fn verify_f6_tao_transition_mu() -> Result<(), PairwiseMuPrecheckError> {
    verify_unnormalized_chm_pair_mu(&standard_fourier_f6(), &tao_s6_matrix())
}

pub fn try_tao_seed_enclosed(
) -> Result<(EnclosedTriple, EnclosedTripleF64), PairwiseMuPrecheckError> {
    let cols = tao_seed_triple_columns();
    verify_triple_pairwise_mu(&cols)?;
    Ok((
        EnclosedTriple::from_exact_columns(&cols),
        EnclosedTripleF64::from_exact_columns(&cols),
    ))
}

pub fn tao_seed_enclosed() -> (EnclosedTriple, EnclosedTripleF64) {
    let cols = tao_seed_triple_columns();
    (
        EnclosedTriple::from_exact_columns(&cols),
        EnclosedTripleF64::from_exact_columns(&cols),
    )
}

pub fn narrow_torus_cell() -> VectorBox {
    let lo = ri(28) / ri(100) - ri(2) / ri(100);
    let hi = ri(28) / ri(100) + ri(2) / ri(100);
    std::array::from_fn(|_| Interval::new(lo.clone(), hi.clone()))
}

pub fn wide_torus_cell() -> VectorBox {
    let lo = ri(28) / ri(100) - ri(18) / ri(100);
    let hi = ri(28) / ri(100) + ri(18) / ri(100);
    std::array::from_fn(|_| Interval::new(lo.clone(), hi.clone()))
}

pub fn smoke_basis_box_col0_near_e0() -> BasisBox {
    let small = Interval::new(rq(-1, 20), rq(1, 20));
    let mut near_e0: VectorBox = std::array::from_fn(|_| small.clone());
    near_e0[0] = Interval::new(rq(9, 10), rq(1, 1));
    near_e0[1] = small;
    let wide = Interval::new(rq(-1, 1), rq(1, 1));
    let wide_col: VectorBox = std::array::from_fn(|_| wide.clone());
    let mut bbox: BasisBox = std::array::from_fn(|_| wide_col.clone());
    bbox[0] = near_e0;
    bbox
}

pub fn tao_seed_smoke_check() -> (bool, Option<String>) {
    let cols = tao_seed_triple_columns();
    if verify_triple_pairwise_mu(&cols).is_err() {
        return (false, None);
    }
    let bbox = smoke_basis_box_col0_near_e0();
    let basis_cert = certify_basis_box_excludes_fourth_for_triple(&cols, &bbox);
    let enclosed = EnclosedTriple::from_exact_columns(&cols);
    let vgap = enclosed.residual_sq_lower(&bbox[0]);
    let excluded = basis_cert.is_some() && (vgap > BigRational::zero());
    (
        excluded,
        if excluded {
            Some(vgap.to_string())
        } else {
            None
        },
    )
}

pub fn try_cover_triple_region(
    columns: &[ExactVec],
    region: VectorBox,
    max_depth: u32,
    label: &str,
) -> Result<CoverCertificate, PairwiseMuPrecheckError> {
    verify_triple_pairwise_mu(columns)?;
    let exact = EnclosedTriple::from_exact_columns(columns);
    let report = cover_region(&exact, region, max_depth);
    Ok(report.certificate(label))
}

pub fn try_cover_tao_region(
    region: VectorBox,
    max_depth: u32,
) -> Result<CoverCertificate, PairwiseMuPrecheckError> {
    let (exact, _) = try_tao_seed_enclosed()?;
    let report = cover_region(&exact, region, max_depth);
    Ok(report.certificate("tao_seed_I_F6_S6_region"))
}

pub fn cover_tao_region(region: VectorBox, max_depth: u32) -> CoverCertificate {
    let label = "tao_seed_I_F6_S6_region";
    let Ok((exact, _)) = try_tao_seed_enclosed() else {
        return refused_cover_certificate(label);
    };
    let report = cover_region(&exact, region, max_depth);
    report.certificate(label)
}

pub fn cover_tao_region_prefiltered(region: VectorBox, max_depth: u32) -> CoverCertificate {
    let label = "tao_seed_I_F6_S6_prefiltered_region";
    let Ok((exact, fast)) = try_tao_seed_enclosed() else {
        return refused_cover_certificate(label);
    };
    let report = cover_region_prefiltered(&exact, &fast, region, max_depth);
    report.certificate(label)
}

pub fn cover_tao_narrow_cell(max_depth: u32) -> CoverCertificate {
    cover_tao_region(narrow_torus_cell(), max_depth)
}

pub fn cover_tao_wide_cell(max_depth: u32) -> CoverCertificate {
    cover_tao_region_prefiltered(wide_torus_cell(), max_depth)
}

pub fn tao_gauge_fixed_chunk_cover(
    presplit_depth: u32,
    chunk_index: usize,
    max_depth: u32,
) -> CoverCertificate {
    let label = format!(
        "tao_seed_I_F6_S6_presplit{presplit_depth}_chunk{chunk_index}_depth{max_depth}"
    );
    let Ok((exact, fast)) = try_tao_seed_enclosed() else {
        return refused_cover_certificate(&label);
    };
    let chunks = presplit_region(gauge_fixed_torus_region(), presplit_depth);
    let Some(chunk) = chunks.get(chunk_index).cloned() else {
        return CoverCertificate {
            region_label: format!("{label}:CHUNK_INDEX_OUT_OF_RANGE"),
            certified: 0,
            off_torus: 0,
            uncertified: 1,
            complete: false,
            min_gap: None,
            max_depth_used: 0,
        };
    };
    let report = cover_region_prefiltered(&exact, &fast, chunk, max_depth);
    report.certificate(&label)
}

pub fn tao_gauge_fixed_cover_parallel(
    presplit_depth: u32,
    max_depth: u32,
    n_threads: usize,
) -> CoverCertificate {
    let out_label = format!(
        "tao_seed_I_F6_S6_gauge_fixed_5_torus_presplit{presplit_depth}_depth{max_depth}"
    );
    let Ok((exact, fast)) = try_tao_seed_enclosed() else {
        return refused_cover_certificate(&out_label);
    };
    let label = "tao_seed_I_F6_S6";
    let report = run_cover_parallel_with(
        &exact,
        &fast,
        gauge_fixed_torus_region(),
        presplit_depth,
        max_depth,
        label,
        n_threads,
    );
    report.certificate(&out_label)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BoxRecord {
    pub index: usize,
    pub num: String,
    pub den: String,
    pub gap: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComplexMetadata {
    pub region_label: String,
    pub box_count: usize,
    pub contiguous: bool,
    pub partition_of: String,
    pub presplit_depth: u32,
    pub certified: usize,
    pub off_torus: usize,
    pub uncertified: usize,
    pub complete: bool,
    pub min_gap: String,
    pub max_depth_used: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KernelReflectionScaledArtifact {
    pub schema_version: String,
    pub seed: (i64, i64),
    pub seed_name: String,
    pub authority_effect: String,
    pub seed_triple_pairwise_mu: bool,
    pub mub_nonexistence_established: bool,
    pub region: String,
    pub complex: ComplexMetadata,
    pub cover: CoverCertificate,
    pub lean_consume_target: String,
    pub held_out_claim: String,
    pub firewall: String,
    pub boxes: Vec<BoxRecord>,
}

pub fn build_kernel_reflection_tao_s6_complex(
    presplit_depth: u32,
) -> KernelReflectionScaledArtifact {
    let parent_region = narrow_torus_cell();
    let boxes = presplit_region(parent_region, presplit_depth);
    let box_count = boxes.len();
    let region_label = format!("tao_seed_I_F6_S6_narrow_cell_presplit{presplit_depth}_complex");

    let Ok((exact, _)) = try_tao_seed_enclosed() else {
        let refused_label = format!("{region_label}:REFUSED_NON_PAIRWISE_MU_SEED_TRIPLE");
        return KernelReflectionScaledArtifact {
            schema_version: "omega.mub.kernel-reflection-scaled.v1".to_string(),
            seed: (0, 0),
            seed_name: "tao_s6".to_string(),
            authority_effect: "None".to_string(),
            seed_triple_pairwise_mu: false,
            mub_nonexistence_established: false,
            region: format!("narrow_torus_cell_{box_count}_box_presplit{presplit_depth}_complex (refused: seed triple {{I_6, F_6, S_6}} is not pairwise MU)"),
            complex: ComplexMetadata {
                region_label: refused_label.clone(),
                box_count,
                contiguous: true,
                partition_of: "narrow_torus_cell".to_string(),
                presplit_depth,
                certified: 0,
                off_torus: 0,
                uncertified: box_count,
                complete: false,
                min_gap: "0/1".to_string(),
                max_depth_used: 0,
            },
            cover: CoverCertificate {
                region_label: refused_label,
                certified: 0,
                off_torus: 0,
                uncertified: box_count,
                complete: false,
                min_gap: None,
                max_depth_used: 0,
            },
            lean_consume_target: "MUB.FiniteVectorCover.no_mu_vector_in_cover / MUB.KernelReflectionTaoHaagerup".to_string(),
            held_out_claim: "refused: {I_6, F_6, S_6} fails pairwise mutual unbiasedness (shared column 0)".to_string(),
            firewall: "AuthorityEffect: None; seed triple fails pairwise MU; mints no authority".to_string(),
            boxes: Vec::new(),
        };
    };

    let mut records = Vec::with_capacity(box_count);
    let mut min_gap: Option<BigRational> = None;
    let mut uncertified = 0usize;

    for (index, vbox) in boxes.iter().enumerate() {
        let gap = exact.residual_sq_lower(vbox);
        if gap <= BigRational::zero() {
            uncertified += 1;
            continue;
        }
        if min_gap.as_ref().is_none_or(|cur_min| &gap < cur_min) {
            min_gap = Some(gap.clone());
        }
        records.push(BoxRecord {
            index,
            num: gap.numer().to_string(),
            den: gap.denom().to_string(),
            gap: format!("{}/{}", gap.numer(), gap.denom()),
        });
    }

    let certified = records.len();
    let complete = uncertified == 0 && certified == box_count && min_gap.is_some();
    let min_gap_str = match min_gap {
        Some(ref r) => format!("{}/{}", r.numer(), r.denom()),
        None => "0/1".to_string(),
    };

    let complex = ComplexMetadata {
        region_label: region_label.clone(),
        box_count,
        contiguous: true,
        partition_of: "narrow_torus_cell".to_string(),
        presplit_depth,
        certified,
        off_torus: 0,
        uncertified,
        complete,
        min_gap: min_gap_str.clone(),
        max_depth_used: 0,
    };

    let cover = CoverCertificate {
        region_label,
        certified,
        off_torus: 0,
        uncertified,
        complete,
        min_gap: if complete { Some(min_gap_str) } else { None },
        max_depth_used: 0,
    };

    KernelReflectionScaledArtifact {
        schema_version: "omega.mub.kernel-reflection-scaled.v1".to_string(),
        seed: (0, 0),
        seed_name: "tao_s6".to_string(),
        authority_effect: "None".to_string(),
        seed_triple_pairwise_mu: true,
        mub_nonexistence_established: false,
        region: format!("narrow_torus_cell_{box_count}_box_presplit{presplit_depth}_complex (stated region; not full 5-torus)"),
        complex,
        cover,
        lean_consume_target: "MUB.FiniteVectorCover.no_mu_vector_in_cover / MUB.KernelReflectionTaoHaagerup".to_string(),
        held_out_claim: "stated-region narrow torus cell check on terms of pairwise-MU seed triple".to_string(),
        firewall: "AuthorityEffect: None; stated region only; not full 5-torus reflection; mints no authority".to_string(),
        boxes: records,
    }
}

pub fn write_kernel_reflection_tao_s6_artifact(presplit_depth: u32) -> Result<PathBuf, String> {
    let artifact = build_kernel_reflection_tao_s6_complex(presplit_depth);
    if !artifact.seed_triple_pairwise_mu
        || !artifact.complex.complete
        || artifact.complex.uncertified != 0
    {
        return Err(format!(
            "refusing incomplete or non-pairwise-MU artifact: seed_triple_pairwise_mu={} complete={} uncertified={}",
            artifact.seed_triple_pairwise_mu, artifact.complex.complete, artifact.complex.uncertified
        ));
    }
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/mub/artifacts");
    std::fs::create_dir_all(&dir).map_err(|e| format!("mkdir: {e}"))?;
    let path = dir.join("kernel_reflection_tao_s6_box_cover.json");
    let json = serde_json::to_string_pretty(&artifact).map_err(|e| format!("serde: {e}"))?;
    std::fs::write(&path, json).map_err(|e| format!("write: {e}"))?;
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::campaign::mub6_dita_seed_cover::dita_seed_triple_columns_qa;
    use crate::native::exact::d6_exact_curvature_cochain::canonical_triple_exact;

    #[test]
    fn test_tao_s6_columns_orthonormal_and_mu_to_standard() {
        let cols = tao_s6_columns();
        assert_eq!(cols.len(), D);
        let one = Cyc24::rat(ri(1));
        let sixth = Cyc24::rat(ri(1) / ri(6));

        for j in 0..D {
            let mut norm_sq = Cyc24::zero();
            for k in 0..D {
                norm_sq = norm_sq.add(&cols[j][k].mul(&cols[j][k].conj()));
            }
            assert_eq!(norm_sq, one, "Column {j} must have norm 1");

            for k in (j + 1)..D {
                let mut ip = Cyc24::zero();
                for r in 0..D {
                    ip = ip.add(&cols[j][r].conj().mul(&cols[k][r]));
                }
                assert_eq!(ip, Cyc24::zero(), "Columns {j} and {k} must be orthogonal");
            }

            for r in 0..D {
                let entry_mod_sq = cols[j][r].mul(&cols[j][r].conj());
                assert_eq!(
                    entry_mod_sq, sixth,
                    "Entry ({r}, {j}) squared modulus must be exactly 1/6"
                );
            }
        }
    }

    #[test]
    fn test_tao_seed_triple_rejected_by_pairwise_mu_precheck() {
        assert!(!tao_seed_triple_is_pairwise_mu());
        assert_eq!(
            verify_tao_seed_triple_pairwise_mu(),
            Err(PairwiseMuPrecheckError::PairNotMutuallyUnbiased {
                basis_a: 1,
                basis_b: 2,
                col_i: 0,
                col_j: 0,
                observed_overlap_sq: Cyc24::one(),
            })
        );
        assert_eq!(
            verify_f6_tao_transition_mu(),
            Err(PairwiseMuPrecheckError::UnnormalizedTransitionNotUnbiased {
                row: 0,
                col: 0,
                observed_mod_sq: Cyc24::rat(ri(36)),
            })
        );
        assert_eq!(tao_seed_smoke_check(), (false, None));
    }

    #[test]
    fn test_tao_narrow_cell_and_reflection_fail_closed_while_genuine_triples_pass() {
        let cert = cover_tao_narrow_cell(24);
        assert!(!cert.complete);
        assert_eq!(cert.certified, 0);
        assert!(cert.uncertified > 0);
        assert!(cert.min_gap.is_none());

        let complex = build_kernel_reflection_tao_s6_complex(6);
        assert!(!complex.seed_triple_pairwise_mu);
        assert!(!complex.mub_nonexistence_established);
        assert!(!complex.complex.complete);
        assert_eq!(complex.complex.certified, 0);
        assert_eq!(complex.complex.uncertified, 64);
        assert!(complex.boxes.is_empty());
        assert!(write_kernel_reflection_tao_s6_artifact(6).is_err());

        // Positive controls: canonical T_0 and genuine Dita seed (0, 8, qa=1) pass precheck & narrow cell cover.
        let t0 = canonical_triple_exact();
        let t0_cert = try_cover_triple_region(&t0, narrow_torus_cell(), 24, "t0_narrow").unwrap();
        assert!(t0_cert.complete);
        assert_eq!(t0_cert.uncertified, 0);

        let dita_08 = dita_seed_triple_columns_qa(0, 8, 1);
        assert!(verify_triple_pairwise_mu(&dita_08).is_ok());
    }
}
