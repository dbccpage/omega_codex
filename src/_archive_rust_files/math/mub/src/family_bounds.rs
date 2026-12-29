//! Sovereign zero-float native Rust verifiers for Noah Erlwein's continuous-family
//! agreement bounds `[E_-, E_+]` (Feature F10):
//!
//! 1. `kits/boundary.zip` (fixed `alpha = 1` global minimum `E_-`, 12 minimizing rays,
//!    degree-8 9-block exterior Gram, 4-cell degree-6 cover, and independent all-integer
//!    `Q(sqrt2, sqrt3, sqrt5, i)` Cholesky + orbit audit).
//! 2. `kits/family-maximum.zip` (continuous-family maximum `E_+` at the algebraic tip
//!    `exp(i pi/6) * sqrt(-9 + 6 sqrt(3))`, 787-square quadtree cover, 21 localized boxes,
//!    moving-tip concavity, degree-8 `[112, 112, 112]` tip exterior lift, 24-cap Newton
//!    contraction, 24-cap moving Hessian audit, exact `Q(s, r, i)` single unitary orbit,
//!    and 37-digit tip height strictly below the isolated `T_0` wall `(24 - sqrt(6))/120`).
//! 3. `kits/family-minimum.zip` (184.78 MB hydrated archive, streaming cross-platform positioned-read
//!    replay of all 8 stages: fixed `alpha = 1` + tight bracket, marked-root chart,
//!    infinitesimal 12x12 joint minimum, inner closed disk `|alpha|^2 <= 49/64` [190 Gram
//!    cards + 117 proved cells], centered local caps with uniform integer weights, 16
//!    near-square exterior cards, 12-ray cap join + 90 basis controls, and 10-level
//!    marked-chart refinement chain verifying all 3,129 distinct `factor.json.gz` vertices,
//!    2,518 strict exterior cells, and 88 terminal local cells).
//!
//! Includes fail-closed Git LFS pointer detection and pinned SHA-256 digest guards.
//! Zero floating-point operations anywhere in this module tree.
//!
//! AuthorityEffect: None.

#[path = "family_bounds_boundary.rs"]
mod boundary;
#[path = "family_bounds_chart.rs"]
mod chart;
#[path = "family_bounds_fixed_int.rs"]
mod fixed_int;
#[path = "family_bounds_sample.rs"]
pub mod sample;
#[path = "family_bounds_gram.rs"]
mod gram;
#[path = "family_bounds_maximum.rs"]
mod maximum;
#[path = "family_bounds_minimum.rs"]
mod minimum;

use std::fmt;
use std::path::Path;

use serde::Serialize;

use crate::archive_io::{
    parse_lfs_pointer, sha256_reader, sha256_hex, ZipBytesArchive,
    ZipFileArchive,
};
use boundary::{
    verify_boundary_from_source, ArchiveSource, BoundaryMutations, BOUNDARY_ZIP_SHA256,
};
use fixed_int::format_rational;
use maximum::{
    verify_family_maximum_from_source, MaximumMutations, FAMILY_MAXIMUM_ZIP_SHA256,
};
use minimum::{
    verify_family_minimum_from_zip, MinimumMutations, FAMILY_MINIMUM_ZIP_SHA256,
};

/// Exact 134-byte Git LFS v1 pointer payload for `kits/family-minimum.zip` when unhydrated.
pub const FAMILY_MINIMUM_LFS_POINTER: &[u8] = b"version https://git-lfs.github.com/spec/v1\noid sha256:85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8\nsize 184784045\n";

/// Pinned SHA-256 of `kits/boundary.zip` (`1,171,376` bytes).
pub const BOUNDARY_ARCHIVE_SHA256: &str = BOUNDARY_ZIP_SHA256;

/// Pinned SHA-256 of `kits/family-maximum.zip` (`260,355` bytes).
pub const FAMILY_MAXIMUM_ARCHIVE_SHA256: &str = FAMILY_MAXIMUM_ZIP_SHA256;

/// Pinned SHA-256 of `kits/family-minimum.zip` (`184,784,045` bytes).
pub const FAMILY_MINIMUM_ARCHIVE_SHA256: &str = FAMILY_MINIMUM_ZIP_SHA256;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum FamilyBoundsError {
    Io(String),
    LfsPointerDetected { oid_sha256: String, declared_size: u64 },
    ArchiveDigestMismatch { expected: String, actual: String },
    InvalidArchive(String),
    CertificateFailed(String),
}

impl fmt::Display for FamilyBoundsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(msg) => write!(f, "I/O error: {msg}"),
            Self::LfsPointerDetected {
                oid_sha256,
                declared_size,
            } => write!(
                f,
                "Git LFS pointer detected instead of hydrated archive (oid sha256:{oid_sha256}, declared size {declared_size} bytes)"
            ),
            Self::ArchiveDigestMismatch { expected, actual } => write!(
                f,
                "archive SHA-256 mismatch: expected {expected}, got {actual}"
            ),
            Self::InvalidArchive(msg) => write!(f, "invalid archive: {msg}"),
            Self::CertificateFailed(msg) => write!(f, "certificate check failed: {msg}"),
        }
    }
}

impl std::error::Error for FamilyBoundsError {}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub minimum_agreement_lower: String,
    pub minimum_agreement_upper: String,
    pub exterior_degree8_lower: String,
    pub exterior_4cell_lower: String,
    pub independent_cholesky_lower: String,
    pub equality_rays: usize,
    pub pairwise_separations_checked: usize,
    pub cap_tangent_upper: String,
    pub independent_mub_checks: usize,
    pub orbit_verified_images: usize,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FamilyMaximumReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub outer_witness_squares: usize,
    pub rows_witness_squares: usize,
    pub spectral_witness_squares: usize,
    pub localized_boxes: usize,
    pub tip_gram_lower: String,
    pub tip_height_lower: String,
    pub tip_height_upper: String,
    pub tip_percent_outward: [String; 2],
    pub moving_hessian_min_curvature: String,
    pub tip_equality_rays: usize,
    pub unitary_generators: usize,
    pub unitary_orbit_diameter: usize,
    pub unitary_orbits: usize,
    pub strictly_below_isolated_wall: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FamilyMinimumReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub minimum_agreement_lower: String,
    pub minimum_agreement_upper: String,
    pub tight_bracket_lower: String,
    pub disk_radius_squared: String,
    pub disk_vertex_count: usize,
    pub disk_proved_cells: usize,
    pub disk_unresolved_cells: usize,
    pub disk_lower: String,
    pub outer_strict_cells: usize,
    pub terminal_local_cells: usize,
    pub largest_residual_coordinate: String,
    pub verified_chart_vertices: usize,
    pub near_exterior_cards: usize,
    pub near_halfwidth: String,
    pub least_outer_lower: String,
    pub near_exterior_lower: String,
    pub endpoint_rays_joined: usize,
    pub basis_column_controls: usize,
    pub accepted: bool,
}

/// Fail closed if `bytes` is a Git LFS v1 pointer rather than a hydrated binary archive.
pub fn check_not_lfs_pointer(bytes: &[u8]) -> Result<(), FamilyBoundsError> {
    if let Some(ptr) = parse_lfs_pointer(bytes) {
        return Err(FamilyBoundsError::LfsPointerDetected {
            oid_sha256: ptr.oid_sha256,
            declared_size: ptr.size,
        });
    }
    Ok(())
}

fn check_digest(actual: &str, expected: Option<&str>) -> Result<(), FamilyBoundsError> {
    if let Some(exp) = expected {
        if actual != exp {
            return Err(FamilyBoundsError::ArchiveDigestMismatch {
                expected: exp.to_string(),
                actual: actual.to_string(),
            });
        }
    }
    Ok(())
}

/// Verify `kits/boundary.zip` on disk (checks LFS pointer, pinned SHA-256, internal
/// `SHA256.json`, and all 5 proof stages B1-B5).
pub fn verify_boundary_archive(path: &Path) -> Result<BoundaryReport, FamilyBoundsError> {
    let bytes = std::fs::read(path)
        .map_err(|err| FamilyBoundsError::Io(format!("failed reading {}: {err}", path.display())))?;
    verify_boundary_bytes(&bytes, Some(BOUNDARY_ARCHIVE_SHA256))
}

/// Verify `kits/boundary.zip` from an in-memory byte slice with optional pinned SHA-256 check.
pub fn verify_boundary_bytes(
    bytes: &[u8],
    expected_sha256: Option<&str>,
) -> Result<BoundaryReport, FamilyBoundsError> {
    check_not_lfs_pointer(bytes)?;
    let actual_sha = sha256_hex(bytes);
    check_digest(&actual_sha, expected_sha256)?;
    let archive = ZipBytesArchive::from_bytes(bytes).map_err(FamilyBoundsError::InvalidArchive)?;
    let data = verify_boundary_from_source(&archive, true, &BoundaryMutations::default())
        .map_err(FamilyBoundsError::CertificateFailed)?;
    Ok(BoundaryReport {
        authority_effect: "None",
        archive_sha256: actual_sha,
        minimum_agreement_lower: format_rational(&data.core.narrow.agreement.lo_rational()),
        minimum_agreement_upper: format_rational(&data.core.narrow.agreement.hi_rational()),
        exterior_degree8_lower: format_rational(&data.core.exterior_degree8_lower),
        exterior_4cell_lower: format_rational(&data.exterior_4cell_lower),
        independent_cholesky_lower: format_rational(&data.independent_cholesky_lower),
        equality_rays: data.core.equality_rays,
        pairwise_separations_checked: data.core.pairwise_separations_checked,
        cap_tangent_upper: format_rational(&data.core.cap_tangent_upper),
        independent_mub_checks: data.independent_mub_checks,
        orbit_verified_images: data.orbit_verified_images,
        accepted: true,
    })
}

/// Verify `kits/family-maximum.zip` on disk (checks LFS pointer, pinned SHA-256, internal
/// `SHA256.json`, and all 7 proof stages M1-M7).
pub fn verify_family_maximum_archive(
    path: &Path,
) -> Result<FamilyMaximumReport, FamilyBoundsError> {
    let bytes = std::fs::read(path)
        .map_err(|err| FamilyBoundsError::Io(format!("failed reading {}: {err}", path.display())))?;
    verify_family_maximum_bytes(&bytes, Some(FAMILY_MAXIMUM_ARCHIVE_SHA256))
}

/// Verify `kits/family-maximum.zip` from an in-memory byte slice with optional pinned SHA-256 check.
pub fn verify_family_maximum_bytes(
    bytes: &[u8],
    expected_sha256: Option<&str>,
) -> Result<FamilyMaximumReport, FamilyBoundsError> {
    check_not_lfs_pointer(bytes)?;
    let actual_sha = sha256_hex(bytes);
    check_digest(&actual_sha, expected_sha256)?;
    let archive = ZipBytesArchive::from_bytes(bytes).map_err(FamilyBoundsError::InvalidArchive)?;
    let data = verify_family_maximum_from_source(&archive, true, &MaximumMutations::default())
        .map_err(FamilyBoundsError::CertificateFailed)?;
    Ok(FamilyMaximumReport {
        authority_effect: "None",
        archive_sha256: actual_sha,
        outer_witness_squares: data.outer_witness_squares,
        rows_witness_squares: data.rows_squares,
        spectral_witness_squares: data.spectral_squares,
        localized_boxes: data.localized_boxes,
        tip_gram_lower: format_rational(&data.tip_gram_lower),
        tip_height_lower: format_rational(&data.tip_height_lower),
        tip_height_upper: format_rational(&data.tip_height_upper),
        tip_percent_outward: data.tip_percent_outward,
        moving_hessian_min_curvature: format_rational(&data.moving_hessian_min_curvature),
        tip_equality_rays: data.tip_equality_rays,
        unitary_generators: data.unitary_generators,
        unitary_orbit_diameter: data.unitary_orbit_diameter,
        unitary_orbits: data.unitary_orbits,
        strictly_below_isolated_wall: data.strictly_below_isolated_wall,
        accepted: true,
    })
}

/// Verify hydrated `kits/family-minimum.zip` on disk using cross-platform positioned reads
/// (`pread` on Unix, `seek_read` on Windows; checks LFS pointer, pinned SHA-256, and stages F1-F8).
pub fn verify_family_minimum_archive(
    path: &Path,
) -> Result<FamilyMinimumReport, FamilyBoundsError> {
    verify_family_minimum_archive_with_digest(path, Some(FAMILY_MINIMUM_ARCHIVE_SHA256))
}

/// Verify `kits/family-minimum.zip` on disk with an optional caller-specified SHA-256 digest.
pub fn verify_family_minimum_archive_with_digest(
    path: &Path,
    expected_sha256: Option<&str>,
) -> Result<FamilyMinimumReport, FamilyBoundsError> {
    use std::io::Read;
    let io_error = |err: std::io::Error| FamilyBoundsError::Io(format!("{}: {err}", path.display()));
    let mut file = std::fs::File::open(path).map_err(io_error)?;
    if file.metadata().map_err(io_error)?.len() <= 1024 {
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(io_error)?;
        return verify_family_minimum_bytes(&bytes, expected_sha256);
    }
    let actual_sha = sha256_reader(&mut file).map_err(FamilyBoundsError::Io)?;
    check_digest(&actual_sha, expected_sha256)?;
    let archive = ZipFileArchive::from_file(file, path).map_err(FamilyBoundsError::InvalidArchive)?;
    minimum_report(&archive, actual_sha)
}

fn minimum_report(
    archive: &impl ArchiveSource,
    actual_sha: String,
) -> Result<FamilyMinimumReport, FamilyBoundsError> {
    let data = verify_family_minimum_from_zip(archive, &MinimumMutations::default())
        .map_err(FamilyBoundsError::CertificateFailed)?;
    Ok(FamilyMinimumReport {
        authority_effect: "None",
        archive_sha256: actual_sha,
        minimum_agreement_lower: format_rational(&data.minimum_agreement_lower),
        minimum_agreement_upper: format_rational(&data.minimum_agreement_upper),
        tight_bracket_lower: format_rational(&data.tight_bracket_lower),
        disk_radius_squared: format_rational(&data.disk_radius_squared),
        disk_vertex_count: data.disk_vertex_count,
        disk_proved_cells: data.disk_proved_cells,
        disk_unresolved_cells: data.disk_unresolved_cells,
        disk_lower: format_rational(&data.disk_lower),
        outer_strict_cells: data.outer_strict_cells,
        terminal_local_cells: data.terminal_local_cells,
        largest_residual_coordinate: format_rational(&data.largest_residual_coord),
        verified_chart_vertices: data.verified_chart_vertices,
        near_exterior_cards: data.near_exterior_cards,
        near_halfwidth: format_rational(&data.near_halfwidth),
        least_outer_lower: format_rational(&data.least_outer_lower),
        near_exterior_lower: format_rational(&data.near_exterior_lower),
        endpoint_rays_joined: data.endpoint_rays_joined,
        basis_column_controls: data.basis_column_controls,
        accepted: true,
    })
}

/// Verify all eight stages directly from hydrated archive bytes.
pub fn verify_family_minimum_bytes(
    bytes: &[u8],
    expected_sha256: Option<&str>,
) -> Result<FamilyMinimumReport, FamilyBoundsError> {
    check_not_lfs_pointer(bytes)?;
    let actual_sha = sha256_hex(bytes);
    check_digest(&actual_sha, expected_sha256)?;
    let archive = ZipBytesArchive::from_bytes(bytes).map_err(FamilyBoundsError::InvalidArchive)?;
    minimum_report(&archive, actual_sha)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;
    use std::path::PathBuf;

    use num_bigint::BigInt;
    use num_rational::BigRational;
    use num_traits::Zero;

    use crate::archive_io::{parse_decimal_rational, parse_json};
    use crate::family_bounds::boundary::run_local_boundary;
    use crate::family_bounds::fixed_int::{scale_bigint, BigR, ScaleR};
    use crate::family_bounds::minimum::{
        run_verify_disk_partition, verify_chart_vertices_batch, verify_stage_f6_and_f7,
        verify_terminal_open_cells,
    };

    fn kits_dir() -> PathBuf {
        super::experiments_root().join("kits/one-equator-three-axes/kits")
    }

    #[test]
    fn stack_i256_scale_r_matches_bigint_reference_exact() {
        let samples = [
            BigRational::zero(),
            BigRational::new(BigInt::from(1), BigInt::from(3)),
            BigRational::new(BigInt::from(-7), BigInt::from(19)),
            BigRational::new(BigInt::from(170_791_134), BigInt::from(1_000_000_000)),
            BigRational::new(BigInt::from(-999_999_999_999i64), BigInt::from(137)),
            BigRational::new(BigInt::from(1), BigInt::from(10u64).pow(12)),
        ];
        let s = scale_bigint();
        for a_q in &samples {
            let a = ScaleR::from_rational(a_q).expect("a");
            let ab = BigR::from_scale_r(a);
            for b_q in &samples {
                let b = ScaleR::from_rational(b_q).expect("b");
                let bb = BigR::from_scale_r(b);

                let sum = a + b;
                let sum_b = ab.add(&bb);
                assert_eq!(sum.lo.to_bigint(), sum_b.lo);
                assert_eq!(sum.hi.to_bigint(), sum_b.hi);

                let diff = a - b;
                let diff_b = ab.sub(&bb);
                assert_eq!(diff.lo.to_bigint(), diff_b.lo);
                assert_eq!(diff.hi.to_bigint(), diff_b.hi);

                let prod = a * b;
                let prod_b = ab.mul(&bb);
                assert_eq!(prod.lo.to_bigint(), prod_b.lo);
                assert_eq!(prod.hi.to_bigint(), prod_b.hi);
            }
            if !a.lo.is_negative() {
                let rt = a.sqrt().expect("sqrt");
                let rt_sq = rt * rt;
                assert!(rt_sq.lo <= a.lo && a.hi <= rt_sq.hi);
            }
            if a.lo.is_positive() {
                let inv = ScaleR::ONE.checked_div(a).expect("div");
                let prod = inv * a;
                assert!(prod.lo.to_bigint() <= s && s <= prod.hi.to_bigint());
            }
        }
        // Check floor exact_mid on negative odd sum (-5 // 2 == -3).
        let neg_odd = ScaleR::from_raw(
            fixed_int::I256::from_i128(-3),
            fixed_int::I256::from_i128(-2),
        );
        assert_eq!(neg_odd.exact_mid().lo.to_bigint(), BigInt::from(-3));
    }

    #[test]
    fn fail_closed_lfs_pointer_detection_refuses_134_byte_pointer() {
        assert_eq!(FAMILY_MINIMUM_LFS_POINTER.len(), 134);
        let err = check_not_lfs_pointer(FAMILY_MINIMUM_LFS_POINTER)
            .expect_err("LFS pointer must be rejected");
        assert_eq!(
            err,
            FamilyBoundsError::LfsPointerDetected {
                oid_sha256: FAMILY_MINIMUM_ARCHIVE_SHA256.to_string(),
                declared_size: 184_784_045,
            }
        );

        let err2 = verify_family_minimum_bytes(
            FAMILY_MINIMUM_LFS_POINTER,
            Some(FAMILY_MINIMUM_ARCHIVE_SHA256),
        )
        .expect_err("verify_family_minimum_bytes must reject LFS pointer before ZIP/digest");
        assert_eq!(err2, err);
    }

    #[test]
    fn minimum_bytes_replays_members_after_zip_validation() {
        let bytes = std::fs::read(kits_dir().join("boundary.zip")).unwrap();
        assert!(matches!(verify_family_minimum_bytes(&bytes, None),
            Err(FamilyBoundsError::CertificateFailed(_))));
    }

    #[test]
    fn archive_digest_mismatch_fails_closed_on_single_byte_flip() {
        let boundary_path = kits_dir().join("boundary.zip");
        let mut bytes = std::fs::read(&boundary_path).expect("read boundary.zip");
        let last = bytes.len() - 1;
        bytes[last] ^= 0x01;
        let err = verify_boundary_bytes(&bytes, Some(BOUNDARY_ARCHIVE_SHA256))
            .expect_err("1-byte flip must fail digest check");
        assert!(matches!(err, FamilyBoundsError::ArchiveDigestMismatch { .. }));

        let max_path = kits_dir().join("family-maximum.zip");
        let mut max_bytes = std::fs::read(&max_path).expect("read family-maximum.zip");
        max_bytes[0] ^= 0x01;
        let err_max = verify_family_maximum_bytes(&max_bytes, Some(FAMILY_MAXIMUM_ARCHIVE_SHA256))
            .expect_err("1-byte flip on family-maximum must fail digest check");
        assert!(matches!(
            err_max,
            FamilyBoundsError::ArchiveDigestMismatch { .. }
        ));
    }

    #[test]
    fn verify_boundary_archive_full_replay_and_negative_controls() {
        let path = kits_dir().join("boundary.zip");
        let t0 = std::time::Instant::now();
        let report = verify_boundary_archive(&path).expect("boundary.zip full replay PASS");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(report.accepted);
        assert_eq!(report.authority_effect, "None");
        assert_eq!(report.archive_sha256, BOUNDARY_ARCHIVE_SHA256);
        assert_eq!(report.equality_rays, 12);
        assert_eq!(report.pairwise_separations_checked, 66);
        assert_eq!(report.independent_mub_checks, 171);
        assert_eq!(report.orbit_verified_images, 54);

        let e_lo = parse_decimal_rational(&report.minimum_agreement_lower).unwrap();
        let e_hi = parse_decimal_rational(&report.minimum_agreement_upper).unwrap();
        let ext8 = parse_decimal_rational(&report.exterior_degree8_lower).unwrap();
        let ext4 = parse_decimal_rational(&report.exterior_4cell_lower).unwrap();
        let chol = parse_decimal_rational(&report.independent_cholesky_lower).unwrap();
        let cap_tan = parse_decimal_rational(&report.cap_tangent_upper).unwrap();
        assert!(e_lo <= e_hi);
        assert!(ext8 > e_hi);
        assert!(ext4 > e_hi);
        assert!(chol > e_hi);
        assert!(cap_tan < BigRational::new(BigInt::from(415), BigInt::from(10_000)));
        eprintln!("[boundary] PASS in {elapsed_ms} ms: {report:?}");

        // Negative controls on real boundary.zip archive
        let bytes = std::fs::read(&path).expect("read boundary.zip");
        let archive = ZipBytesArchive::from_bytes(&bytes).expect("zip");

        // NC-B1: Subtract 10^18 from block-0 diagonal of cell-0.json.gz -> breaks PD
        let err_pd = verify_boundary_from_source(
            &archive,
            false,
            &BoundaryMutations {
                cell0_diag_subtract: 1_000_000_000_000_000_000,
                ..Default::default()
            },
        )
        .expect_err("perturbed cell-0 diagonal must fail certify_pd");
        assert!(err_pd.contains("nonpositive pivot"), "unexpected err: {err_pd}");

        // NC-B2: Tighten local cap radius to 300/10000 (< tangent ~0.03164) -> fails tangent < cap
        let err_cap = verify_boundary_from_source(
            &archive,
            false,
            &BoundaryMutations {
                override_cap_radius: Some(BigRational::new(BigInt::from(300), BigInt::from(10_000))),
                ..Default::default()
            },
        )
        .expect_err("tightened cap radius 300/10000 must fail tangent < cap");
        assert!(err_cap.contains("cap"), "unexpected err: {err_cap}");

        // NC-B3: Drop 1 ray from the 12-ray orbit -> fails distinct_images == 12
        let err_orb = verify_boundary_from_source(
            &archive,
            false,
            &BoundaryMutations {
                drop_one_orbit_ray: true,
                ..Default::default()
            },
        )
        .expect_err("dropped orbit ray must fail 12-ray check");
        assert!(err_orb.contains("12 distinct orbit rays"), "unexpected err: {err_orb}");
    }

    #[test]
    fn verify_family_maximum_archive_full_replay_and_negative_controls() {
        let path = kits_dir().join("family-maximum.zip");
        let t0 = std::time::Instant::now();
        let report =
            verify_family_maximum_archive(&path).expect("family-maximum.zip full replay PASS");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(report.accepted);
        assert_eq!(report.authority_effect, "None");
        assert_eq!(report.archive_sha256, FAMILY_MAXIMUM_ARCHIVE_SHA256);
        assert_eq!(report.outer_witness_squares, 787);
        assert_eq!(report.rows_witness_squares, 315);
        assert_eq!(report.spectral_witness_squares, 472);
        assert_eq!(report.localized_boxes, 21);
        assert_eq!(report.tip_gram_lower, "4438965751882187/25000000000000000");
        assert_eq!(report.tip_equality_rays, 24);
        assert_eq!(report.unitary_generators, 3);
        assert_eq!(report.unitary_orbit_diameter, 5);
        assert_eq!(report.unitary_orbits, 1);
        assert!(report.strictly_below_isolated_wall);
        assert_eq!(
            report.tip_percent_outward,
            [
                "17.7558630075735680075988118320310222505".to_string(),
                "17.7558630075735680075988118320310222506".to_string(),
            ]
        );
        let curv = parse_decimal_rational(&report.moving_hessian_min_curvature).unwrap();
        assert!(curv > BigRational::new(BigInt::from(122), BigInt::from(100)));
        eprintln!("[family-maximum] PASS in {elapsed_ms} ms: {report:?}");

        // Negative controls on real family-maximum.zip archive
        let bytes = std::fs::read(&path).expect("read family-maximum.zip");
        let archive = ZipBytesArchive::from_bytes(&bytes).expect("zip");

        // NC-M1: Drop 1 leaf from the 787-square cover -> fails quadtree completeness
        let err_leaf = verify_family_maximum_from_source(
            &archive,
            false,
            &MaximumMutations {
                drop_one_witness_leaf: true,
                ..Default::default()
            },
        )
        .expect_err("dropped witness leaf must fail quadtree completeness");
        assert!(err_leaf.contains("uncovered quadtree cell"), "unexpected err: {err_leaf}");

        // NC-M2: Perturb 1 entry of tip factor.json.gz -> lowers L and breaks Stage M4 gap check
        let err_fac = verify_family_maximum_from_source(
            &archive,
            false,
            &MaximumMutations {
                perturb_tip_factor: Some((0, 0, 1_000_000_000_000)),
                ..Default::default()
            },
        )
        .expect_err("perturbed tip factor must fail");
        assert!(
            err_fac.contains("energy gap") || err_fac.contains("localize"),
            "unexpected err: {err_fac}"
        );

        // NC-M3: Break 1 basis permutation in symmetry_exact -> fails Q(s,r,i) automorphism check
        let err_sym = verify_family_maximum_from_source(
            &archive,
            false,
            &MaximumMutations {
                corrupt_symmetry_perm: true,
                ..Default::default()
            },
        )
        .expect_err("corrupted symmetry permutation must fail");
        assert!(err_sym.contains("symmetry_exact"), "unexpected err: {err_sym}");

        // NC-M4: Inflate moving-tip energy by 2/10^14 (pushes E - L = 4.682e-13 > 46/10^14)
        // -> fails Stage M4 exterior gap inequality E - L < e
        let err_gap = verify_family_maximum_from_source(
            &archive,
            false,
            &MaximumMutations {
                inflate_tip_energy: Some(BigRational::new(BigInt::from(2), BigInt::from(10u64).pow(14))),
                ..Default::default()
            },
        )
        .expect_err("inflated moving-tip energy must fail E - L < e");
        assert!(err_gap.contains("energy gap"), "unexpected err: {err_gap}");
    }

    #[cfg(target_os = "linux")]
    fn read_process_vm_hwm() -> Option<String> {
        std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(str::to_string))
    }

    #[cfg(not(target_os = "linux"))]
    fn read_process_vm_hwm() -> Option<String> {
        None
    }

    #[test]
    fn verify_family_minimum_archive_full_replay_and_negative_controls() {
        let path = kits_dir().join("family-minimum.zip");
        let t0 = std::time::Instant::now();
        let report =
            verify_family_minimum_archive(&path).expect("family-minimum.zip full replay PASS");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(report.accepted);
        assert_eq!(report.authority_effect, "None");
        assert_eq!(report.archive_sha256, FAMILY_MINIMUM_ARCHIVE_SHA256);
        assert_eq!(report.disk_radius_squared, "49/64");
        assert_eq!(report.disk_vertex_count, 190);
        assert_eq!(report.disk_proved_cells, 117);
        assert_eq!(report.disk_unresolved_cells, 76);
        assert_eq!(report.outer_strict_cells, 2518);
        assert_eq!(report.terminal_local_cells, 88);
        assert_eq!(report.largest_residual_coordinate, "7/65536");
        assert_eq!(report.verified_chart_vertices, 3129);
        assert_eq!(report.near_exterior_cards, 16);
        assert_eq!(report.near_halfwidth, "1/5000");
        assert_eq!(report.endpoint_rays_joined, 12);
        assert_eq!(report.basis_column_controls, 90);

        let e_hi = parse_decimal_rational(&report.minimum_agreement_upper).unwrap();
        let disk_lo = parse_decimal_rational(&report.disk_lower).unwrap();
        let outer_lo = parse_decimal_rational(&report.least_outer_lower).unwrap();
        let near_lo = parse_decimal_rational(&report.near_exterior_lower).unwrap();
        assert!(disk_lo > e_hi);
        assert!(outer_lo > e_hi);
        assert!(near_lo > e_hi);
        let vm_hwm = read_process_vm_hwm().unwrap_or_else(|| "VmHWM: unavailable".to_string());
        eprintln!("[family-minimum] PASS in {elapsed_ms} ms ({vm_hwm}): {report:?}");

        // Targeted negative controls executing the exact real verifier stages on real archive data!
        let archive = ZipFileArchive::open(&path).expect("open streaming family-minimum.zip");

        // NC-F1: Perturb 1 entry of chart vertex (0, 0) factor.json.gz -> lower drops below receipt
        let err_vfac = verify_chart_vertices_batch(
            &archive,
            &[(BigRational::zero(), BigRational::zero())],
            Some((0, 0, 1_000_000_000_000)),
        )
        .expect_err("perturbed chart factor.json.gz must fail");
        assert!(err_vfac.contains("replayed lower"), "unexpected err: {err_vfac}");

        // NC-F2: Move 1 terminal open cell of outer-65536.json outside [-1/5000, +1/5000]^2
        let o65_raw = archive
            .read_member("2026-11-30/MUB6-family-floor/chart/outer-65536.json")
            .expect("read outer-65536");
        let o65 = parse_json(&o65_raw).expect("parse outer-65536");
        let mut cells: Vec<(i64, i64, i64)> = o65
            .get("unresolved_at_requested_target")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                let c = r.get("cell").unwrap().as_array().unwrap();
                (
                    c[0].as_i64().unwrap(),
                    c[1].as_i64().unwrap(),
                    c[2].as_i64().unwrap(),
                )
            })
            .collect();
        cells[0].0 = 20; // 20/65536 > 1/5000
        let err_term = verify_terminal_open_cells(&cells)
            .expect_err("terminal cell outside [-1/5000, +1/5000]^2 must fail");
        assert!(err_term.contains("outside [-1/5000, +1/5000]^2"), "unexpected err: {err_term}");

        // NC-F3: Tamper inner-disk node (0, 0) lower below TARGET -> verify_disk fails 49/64
        let idx_raw = archive
            .read_member("2026-11-30/MUB6-family-floor/search/grid/index.json")
            .expect("read index.json");
        let idx_json = parse_json(&idx_raw).expect("parse index.json");
        let mut pts = HashMap::new();
        for row in idx_json.get("nodes").unwrap().as_array().unwrap() {
            let i = row.get("i").unwrap().as_i64().unwrap();
            let j = row.get("j").unwrap().as_i64().unwrap();
            let den = row.get("den").unwrap().as_i64().unwrap();
            let lo = row.get("lower").unwrap().as_exact_rational().unwrap();
            pts.insert(
                (
                    BigRational::new(BigInt::from(i), BigInt::from(den)),
                    BigRational::new(BigInt::from(j), BigInt::from(den)),
                ),
                lo,
            );
        }
        pts.insert(
            (BigRational::zero(), BigRational::zero()),
            BigRational::new(BigInt::from(17), BigInt::from(100)),
        );
        let err_disk = run_verify_disk_partition(&pts, &e_hi)
            .expect_err("tampered inner-disk vertex lower must fail radius 49/64");
        assert!(err_disk.contains("49/64"), "unexpected err: {err_disk}");

        // NC-F4: Tamper localizer.json cap center -> join_caps fails d^2 < 10^-14
        let narrow = run_local_boundary(&archive, 41).expect("narrow");
        let err_join = verify_stage_f6_and_f7(&archive, &narrow, true)
            .expect_err("tampered localizer cap center must fail join_caps");
        assert!(err_join.contains("join_caps"), "unexpected err: {err_join}");
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
