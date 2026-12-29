//! Exact 370-row Gershgorin row-ratio comparator for Noah Erlwein's `published` job (Feature F05).
//!
//! Performs zero-float exact algebraic cross-multiplication in `Z[sqrt(2), sqrt(3)]`
//! across all 370 congruence rows of `S = W^T Q W`, verifying symmetry, positive diagonals,
//! the uniform `99,999 / 100,000` lower floor, exact pairwise ordering, and the strict open
//! bracket `(9_999_985 / 10_000_000, 9_999_987 / 10_000_000)` at zero-based row `23`.
//!
//! AuthorityEffect: None.

use std::cmp::Ordering;
use std::path::Path;

use num_bigint::BigInt;
use serde::Serialize;

use crate::archive_io::{gunzip_bytes, sha256_hex, ZipBytesArchive};
use crate::isolated_wall::{
    compute_packed_congruence_s, f4_add, f4_exact_sign, f4_mul, f4_scale, f4_sub, f4_zero,
    parse_psd_witness_bytes, parse_q_artifact_bytes, F4Int, WallCertError, PSD_WITNESS_SHA256,
    Q_EXACT_GZ_SHA256, Q_EXACT_JSON_SHA256,
};

pub const V13_ZIP_SHA256: &str =
    "57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63";
pub const BASELINE_V1_ZIP_SHA256: &str =
    "e5f90a3af5b504e7bd13fb7588c038b5d8b78487f2ae07c6c83c9eddfd49f75f";
pub const CHECK_MARGIN_EXACT_SHA256: &str =
    "ccee50851d71d6bf5cbb28e9f31cadf4cade37dcd0366343e4d5e4074e331108";

pub const PUBLISHED_ROWS: usize = 370;
pub const PUBLISHED_WORST_ROW: usize = 23;
pub const ALL_ROWS_FLOOR_NUM: i64 = 99_999;
pub const ALL_ROWS_FLOOR_DEN: i64 = 100_000;
pub const BRACKET_LO_NUM: i64 = 9_999_985;
pub const BRACKET_HI_NUM: i64 = 9_999_987;
pub const BRACKET_DEN: i64 = 10_000_000;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RowRatioSummary {
    pub authority_effect: &'static str,
    pub rows_checked: usize,
    pub symmetric: bool,
    pub all_diagonals_positive: bool,
    pub all_rows_sdd: bool,
    pub all_rows_above_99999_percent: bool,
    pub worst_row: usize,
    pub strictly_above_bracket_lo: bool,
    pub strictly_below_bracket_hi: bool,
    pub bracket_holds: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum PublishedRatioError {
    MissingArchive {
        path: String,
        expected_sha256: &'static str,
    },
    DigestMismatch {
        item: String,
        expected: String,
        actual: String,
    },
    ArchiveFormat(String),
    NonSquareOrWrongShape {
        expected_rows: usize,
        actual_rows: usize,
    },
    NonSymmetric {
        row: usize,
        col: usize,
    },
    NonPositiveDiagonal {
        row: usize,
    },
    DiagonalDominanceFailed {
        row: usize,
    },
    InvalidBracket,
}

/// Exact algebraic comparison of two positive-denominator `F4Int` ratios `m1 / d1` vs `m2 / d2`.
pub fn compare_f4_ratios(
    m1: &F4Int,
    d1: &F4Int,
    m2: &F4Int,
    d2: &F4Int,
) -> Result<Ordering, PublishedRatioError> {
    if f4_exact_sign(d1) != Ordering::Greater || f4_exact_sign(d2) != Ordering::Greater {
        return Err(PublishedRatioError::NonPositiveDiagonal { row: 0 });
    }
    let lhs = f4_mul(m1, d2);
    let rhs = f4_mul(m2, d1);
    let diff = f4_sub(&lhs, &rhs);
    Ok(f4_exact_sign(&diff))
}

/// Exact zero-float strict open-interval test: `lo_num / den < margin / diag < hi_num / den`.
pub fn ratio_in_open_bracket(
    margin: &F4Int,
    diag: &F4Int,
    lo_num: i64,
    hi_num: i64,
    den: i64,
) -> Result<(bool, bool), PublishedRatioError> {
    if den <= 0 || lo_num >= hi_num {
        return Err(PublishedRatioError::InvalidBracket);
    }
    if f4_exact_sign(diag) != Ordering::Greater {
        return Err(PublishedRatioError::NonPositiveDiagonal { row: 0 });
    }
    let den_big = BigInt::from(den);
    let lo_big = BigInt::from(lo_num);
    let hi_big = BigInt::from(hi_num);
    let scaled_margin = f4_scale(margin, &den_big);
    let lo_bound = f4_scale(diag, &lo_big);
    let hi_bound = f4_scale(diag, &hi_big);
    let above_lo = f4_exact_sign(&f4_sub(&scaled_margin, &lo_bound)) == Ordering::Greater;
    let below_hi = f4_exact_sign(&f4_sub(&scaled_margin, &hi_bound)) == Ordering::Less;
    Ok((above_lo, below_hi))
}

/// Evaluate exact symmetry, positive diagonals, strict diagonal dominance, the `99.999%`
/// uniform floor, exact worst-row index, and the open bracket `(0.9999985, 0.9999987)`
/// on a symmetric `F4Int` congruence matrix `S`.
pub fn verify_s_matrix_ratios(
    s_matrix: &[Vec<F4Int>],
    expected_worst_row: Option<usize>,
) -> Result<RowRatioSummary, PublishedRatioError> {
    let n = s_matrix.len();
    if n == 0 {
        return Err(PublishedRatioError::NonSquareOrWrongShape {
            expected_rows: 1,
            actual_rows: 0,
        });
    }
    for row in s_matrix {
        if row.len() != n {
            return Err(PublishedRatioError::NonSquareOrWrongShape {
                expected_rows: n,
                actual_rows: row.len(),
            });
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            if s_matrix[i][j] != s_matrix[j][i] {
                return Err(PublishedRatioError::NonSymmetric { row: i, col: j });
            }
        }
    }

    let floor_num = BigInt::from(ALL_ROWS_FLOOR_NUM);
    let floor_den = BigInt::from(ALL_ROWS_FLOOR_DEN);

    let mut all_rows_above_99999_percent = true;
    let mut worst: Option<(F4Int, F4Int, usize)> = None;

    for (i, row) in s_matrix.iter().enumerate() {
        let diag = &row[i];
        if f4_exact_sign(diag) != Ordering::Greater {
            return Err(PublishedRatioError::NonPositiveDiagonal { row: i });
        }
        let mut off_diag_abs = f4_zero();
        for (j, entry) in row.iter().enumerate() {
            if j == i {
                continue;
            }
            match f4_exact_sign(entry) {
                Ordering::Greater => off_diag_abs = f4_add(&off_diag_abs, entry),
                Ordering::Less => off_diag_abs = f4_sub(&off_diag_abs, entry),
                Ordering::Equal => {}
            }
        }
        let margin = f4_sub(diag, &off_diag_abs);
        if f4_exact_sign(&margin) != Ordering::Greater {
            return Err(PublishedRatioError::DiagonalDominanceFailed { row: i });
        }

        // Exact floor check: margin / diag > 99_999 / 100_000
        let lhs_floor = f4_scale(&margin, &floor_den);
        let rhs_floor = f4_scale(diag, &floor_num);
        if f4_exact_sign(&f4_sub(&lhs_floor, &rhs_floor)) != Ordering::Greater {
            all_rows_above_99999_percent = false;
        }

        let is_smaller = match &worst {
            None => true,
            Some((w_margin, w_diag, _)) => {
                compare_f4_ratios(&margin, diag, w_margin, w_diag)? == Ordering::Less
            }
        };
        if is_smaller {
            worst = Some((margin, diag.clone(), i));
        }
    }

    let (worst_margin, worst_diag, worst_row) = worst.ok_or(
        PublishedRatioError::NonSquareOrWrongShape {
            expected_rows: 1,
            actual_rows: 0,
        },
    )?;

    let (strictly_above_bracket_lo, strictly_below_bracket_hi) = ratio_in_open_bracket(
        &worst_margin,
        &worst_diag,
        BRACKET_LO_NUM,
        BRACKET_HI_NUM,
        BRACKET_DEN,
    )?;
    let bracket_holds = strictly_above_bracket_lo && strictly_below_bracket_hi;
    let worst_row_ok = expected_worst_row.map_or(true, |want| worst_row == want);
    let accepted = all_rows_above_99999_percent && bracket_holds && worst_row_ok;

    Ok(RowRatioSummary {
        authority_effect: "None",
        rows_checked: n,
        symmetric: true,
        all_diagonals_positive: true,
        all_rows_sdd: true,
        all_rows_above_99999_percent,
        worst_row,
        strictly_above_bracket_lo,
        strictly_below_bracket_hi,
        bracket_holds,
        accepted,
    })
}

fn map_wall_error(err: WallCertError) -> PublishedRatioError {
    match err {
        WallCertError::MissingArtifact {
            expected_path,
            expected_sha256,
        } => PublishedRatioError::MissingArchive {
            path: expected_path,
            expected_sha256,
        },
        WallCertError::DigestMismatch {
            file,
            expected,
            actual,
        } => PublishedRatioError::DigestMismatch {
            item: file,
            expected,
            actual,
        },
        other => PublishedRatioError::ArchiveFormat(format!("{other:?}")),
    }
}

/// Verify all 370 row ratios from an extracted evidence directory containing
/// `global-wall-certificate-Q-exact.json[.gz]` and `global-wall-certificate-psd-witness.json`.
pub fn verify_published_ratios_from_evidence_dir(
    evidence_dir: &Path,
    require_published_digests: bool,
) -> Result<RowRatioSummary, PublishedRatioError> {
    let q_plain = evidence_dir.join("global-wall-certificate-Q-exact.json");
    let q_gz = evidence_dir.join("global-wall-certificate-Q-exact.json.gz");
    let psd_path = evidence_dir.join("global-wall-certificate-psd-witness.json");

    let q_json_bytes = if q_plain.exists() {
        let bytes = std::fs::read(&q_plain)
            .map_err(|err| PublishedRatioError::ArchiveFormat(format!("read failed: {err}")))?;
        if require_published_digests {
            let actual = sha256_hex(&bytes);
            if actual != Q_EXACT_JSON_SHA256 {
                return Err(PublishedRatioError::DigestMismatch {
                    item: q_plain.display().to_string(),
                    expected: Q_EXACT_JSON_SHA256.to_string(),
                    actual,
                });
            }
        }
        bytes
    } else if q_gz.exists() {
        let gz = std::fs::read(&q_gz)
            .map_err(|err| PublishedRatioError::ArchiveFormat(format!("read failed: {err}")))?;
        if require_published_digests {
            let actual_gz = sha256_hex(&gz);
            if actual_gz != Q_EXACT_GZ_SHA256 {
                return Err(PublishedRatioError::DigestMismatch {
                    item: q_gz.display().to_string(),
                    expected: Q_EXACT_GZ_SHA256.to_string(),
                    actual: actual_gz,
                });
            }
        }
        let decompressed = gunzip_bytes(&gz).map_err(PublishedRatioError::ArchiveFormat)?;
        if require_published_digests {
            let actual_json = sha256_hex(&decompressed);
            if actual_json != Q_EXACT_JSON_SHA256 {
                return Err(PublishedRatioError::DigestMismatch {
                    item: format!("{} (decompressed)", q_gz.display()),
                    expected: Q_EXACT_JSON_SHA256.to_string(),
                    actual: actual_json,
                });
            }
        }
        decompressed
    } else {
        return Err(PublishedRatioError::MissingArchive {
            path: q_gz.display().to_string(),
            expected_sha256: Q_EXACT_GZ_SHA256,
        });
    };

    if !psd_path.exists() {
        return Err(PublishedRatioError::MissingArchive {
            path: psd_path.display().to_string(),
            expected_sha256: PSD_WITNESS_SHA256,
        });
    }
    let psd_bytes = std::fs::read(&psd_path)
        .map_err(|err| PublishedRatioError::ArchiveFormat(format!("read failed: {err}")))?;
    if require_published_digests {
        let actual_psd = sha256_hex(&psd_bytes);
        if actual_psd != PSD_WITNESS_SHA256 {
            return Err(PublishedRatioError::DigestMismatch {
                item: psd_path.display().to_string(),
                expected: PSD_WITNESS_SHA256.to_string(),
                actual: actual_psd,
            });
        }
    }

    let qa = parse_q_artifact_bytes(&q_json_bytes).map_err(map_wall_error)?;
    let pw = parse_psd_witness_bytes(&psd_bytes).map_err(map_wall_error)?;
    let s_mat =
        compute_packed_congruence_s(441, PUBLISHED_ROWS, &qa.tri, &pw.w_mat).map_err(map_wall_error)?;
    verify_s_matrix_ratios(&s_mat, Some(PUBLISHED_WORST_ROW))
}

pub(crate) fn verify_published_ratios_from_v13_bytes(
    bytes: &[u8],
    label: &str,
) -> Result<RowRatioSummary, PublishedRatioError> {
    let actual_outer = sha256_hex(bytes);
    if actual_outer != V13_ZIP_SHA256 {
        return Err(PublishedRatioError::DigestMismatch {
            item: label.to_string(),
            expected: V13_ZIP_SHA256.to_string(),
            actual: actual_outer,
        });
    }
    let outer_zip =
        ZipBytesArchive::from_bytes(bytes).map_err(PublishedRatioError::ArchiveFormat)?;
    let v1_entry = outer_zip
        .entries()
        .iter()
        .find(|e| e.name.ends_with("baseline/mub6-wall-artifacts-v1.zip"))
        .ok_or_else(|| {
            PublishedRatioError::ArchiveFormat(
                "nested baseline/mub6-wall-artifacts-v1.zip not found in v1.3 archive".to_string(),
            )
        })?;
    let v1_bytes = outer_zip
        .read_member_entry(v1_entry)
        .map_err(PublishedRatioError::ArchiveFormat)?;
    let actual_v1 = sha256_hex(&v1_bytes);
    if actual_v1 != BASELINE_V1_ZIP_SHA256 {
        return Err(PublishedRatioError::DigestMismatch {
            item: v1_entry.name.clone(),
            expected: BASELINE_V1_ZIP_SHA256.to_string(),
            actual: actual_v1,
        });
    }
    let inner_zip =
        ZipBytesArchive::from_bytes(&v1_bytes).map_err(PublishedRatioError::ArchiveFormat)?;
    let q_entry = inner_zip
        .entries()
        .iter()
        .find(|e| e.name.ends_with("global-wall-certificate-Q-exact.json.gz"))
        .ok_or_else(|| {
            PublishedRatioError::ArchiveFormat(
                "global-wall-certificate-Q-exact.json.gz not found in v1 archive".to_string(),
            )
        })?;
    let psd_entry = inner_zip
        .entries()
        .iter()
        .find(|e| e.name.ends_with("global-wall-certificate-psd-witness.json"))
        .ok_or_else(|| {
            PublishedRatioError::ArchiveFormat(
                "global-wall-certificate-psd-witness.json not found in v1 archive".to_string(),
            )
        })?;

    let q_gz_bytes = inner_zip
        .read_member_entry(q_entry)
        .map_err(PublishedRatioError::ArchiveFormat)?;
    let actual_q_gz = sha256_hex(&q_gz_bytes);
    if actual_q_gz != Q_EXACT_GZ_SHA256 {
        return Err(PublishedRatioError::DigestMismatch {
            item: q_entry.name.clone(),
            expected: Q_EXACT_GZ_SHA256.to_string(),
            actual: actual_q_gz,
        });
    }
    let q_json_bytes = gunzip_bytes(&q_gz_bytes).map_err(PublishedRatioError::ArchiveFormat)?;
    let actual_q_json = sha256_hex(&q_json_bytes);
    if actual_q_json != Q_EXACT_JSON_SHA256 {
        return Err(PublishedRatioError::DigestMismatch {
            item: format!("{} (decompressed)", q_entry.name),
            expected: Q_EXACT_JSON_SHA256.to_string(),
            actual: actual_q_json,
        });
    }

    let psd_bytes = inner_zip
        .read_member_entry(psd_entry)
        .map_err(PublishedRatioError::ArchiveFormat)?;
    let actual_psd = sha256_hex(&psd_bytes);
    if actual_psd != PSD_WITNESS_SHA256 {
        return Err(PublishedRatioError::DigestMismatch {
            item: psd_entry.name.clone(),
            expected: PSD_WITNESS_SHA256.to_string(),
            actual: actual_psd,
        });
    }

    let qa = parse_q_artifact_bytes(&q_json_bytes).map_err(map_wall_error)?;
    let pw = parse_psd_witness_bytes(&psd_bytes).map_err(map_wall_error)?;
    let s_mat =
        compute_packed_congruence_s(441, PUBLISHED_ROWS, &qa.tri, &pw.w_mat).map_err(map_wall_error)?;
    verify_s_matrix_ratios(&s_mat, Some(PUBLISHED_WORST_ROW))
}

/// Full fail-closed verifier directly from external Zenodo `mub6-wall-artifacts-v1.3.zip`.
pub fn verify_published_ratios_from_v13_zip(
    v13_zip_path: &Path,
) -> Result<RowRatioSummary, PublishedRatioError> {
    if !v13_zip_path.exists() {
        return Err(PublishedRatioError::MissingArchive {
            path: v13_zip_path.display().to_string(),
            expected_sha256: V13_ZIP_SHA256,
        });
    }
    let bytes = std::fs::read(v13_zip_path)
        .map_err(|err| PublishedRatioError::ArchiveFormat(format!("read failed: {err}")))?;
    verify_published_ratios_from_v13_bytes(&bytes, &v13_zip_path.display().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isolated_wall::{f4_exact_sign_quad2, f4_from_i64};
    use num_traits::{One, Zero};

    /// Build Pell unit `(1 + sqrt(2))^k = a_k + b_k sqrt(2)`.
    /// Notice `(sqrt(2) - 1)^k = (-1)^k * (a_k - b_k sqrt(2))` has magnitude `< 10^{-30}` for `k = 80`.
    fn pell_unit_pow(k: usize) -> (BigInt, BigInt) {
        let mut a = BigInt::one();
        let mut b = BigInt::zero();
        for _ in 0..k {
            let next_a = &a + (&b << 1usize);
            let next_b = &a + &b;
            a = next_a;
            b = next_b;
        }
        (a, b)
    }

    #[test]
    fn exact_f4_cancellation_sign_and_ratio_comparator() {
        // (1 + sqrt(2))^80 -> |a_80 - b_80 sqrt(2)| = (sqrt(2) - 1)^80 < 3 * 10^{-31}.
        // Since 80 is even, a_80^2 - 2 b_80^2 = +1, so a_80 - b_80 sqrt(2) > 0,
        // and the 64-bit fast path (~5e-20 width) is forced to delegate to Quadratic<2>!
        let (a80, b80) = pell_unit_pow(80);
        let tiny_pos: F4Int = [a80.clone(), -b80.clone(), BigInt::zero(), BigInt::zero()];
        assert_eq!(f4_exact_sign(&tiny_pos), Ordering::Greater);
        assert_eq!(f4_exact_sign_quad2(&tiny_pos), Ordering::Greater);

        // Odd power k = 81: a_81^2 - 2 b_81^2 = -1, so a_81 - b_81 sqrt(2) < 0.
        let (a81, b81) = pell_unit_pow(81);
        let tiny_neg: F4Int = [a81.clone(), -b81.clone(), BigInt::zero(), BigInt::zero()];
        assert_eq!(f4_exact_sign(&tiny_neg), Ordering::Less);
        assert_eq!(f4_exact_sign_quad2(&tiny_neg), Ordering::Less);

        // Combine all four basis elements with extreme cancellation:
        // (a_80 - b_80 sqrt(2)) * (2 + sqrt(3)) > 0, magnitude < 10^{-30}.
        let factor = f4_from_i64([2, 0, 1, 0]);
        let mixed_tiny = f4_mul(&tiny_pos, &factor);
        assert_eq!(f4_exact_sign(&mixed_tiny), Ordering::Greater);
        assert_eq!(f4_exact_sign_quad2(&mixed_tiny), Ordering::Greater);

        // Near-equal ratios differing by `< 10^{-30}`:
        // m1/d1 = 1 - tiny_pos / d, m2/d2 = 1 / 1 => m1/d1 < m2/d2.
        let d = f4_from_i64([10, 1, 1, 1]);
        let m1 = f4_sub(&d, &mixed_tiny);
        let one = f4_from_i64([1, 0, 0, 0]);
        assert_eq!(
            compare_f4_ratios(&m1, &d, &one, &one).expect("valid ratios"),
            Ordering::Less
        );
        assert_eq!(
            compare_f4_ratios(&one, &one, &m1, &d).expect("valid ratios"),
            Ordering::Greater
        );
        assert_eq!(
            compare_f4_ratios(&m1, &d, &m1, &d).expect("valid ratios"),
            Ordering::Equal
        );
    }

    fn build_synthetic_370_matrix() -> Vec<Vec<F4Int>> {
        // Construct a symmetric 370x370 matrix over Z[sqrt(2), sqrt(3)] where:
        // - Every diagonal is D = 10_000_000 * (10 + sqrt(2) + sqrt(3) + sqrt(6))
        // - Off-diagonal pair (23, 24) has value V_23 = 14 * (10 + sqrt(2) + sqrt(3) + sqrt(6))
        //   Wait: if ONLY (23, 24) had V_23, rows 23 and 24 would tie!
        //   So couple (23, 0) with 7*U and (23, 1) with 7*U (total 14*U on row 23 -> ratio = 1 - 14/10_000_000 = 0.9999986,
        //   strictly inside (0.9999985, 0.9999987)!), while rows 0 and 1 get only 7*U (ratio = 0.9999993),
        //   and all remaining adjacent pairs (i, i+1) get 2*U (ratio >= 0.9999996)!
        let u = f4_from_i64([10, 1, 1, 1]);
        let diag = f4_scale(&u, &BigInt::from(10_000_000i64));
        let seven_u = f4_scale(&u, &BigInt::from(7i64));
        let neg_seven_u = f4_scale(&u, &BigInt::from(-7i64));
        let two_u = f4_scale(&u, &BigInt::from(2i64));

        let mut s = vec![vec![f4_zero(); PUBLISHED_ROWS]; PUBLISHED_ROWS];
        for i in 0..PUBLISHED_ROWS {
            s[i][i] = diag.clone();
        }
        // Row 23 gets |7 U| + |-7 U| = 14 U -> margin/diag = 9_999_986 / 10_000_000 = 0.9999986!
        // Perturb slightly with irrational sqrt(2) so it is genuinely non-rational too:
        // Add +1*sqrt(2) to S[23][0] and S[0][23] (relative perturbation ~ 10^{-8}, well inside (0.9999985, 0.9999987)).
        let coupling_a = f4_add(&seven_u, &f4_from_i64([0, 1, 0, 0]));
        s[23][0] = coupling_a.clone();
        s[0][23] = coupling_a;
        s[23][1] = neg_seven_u.clone();
        s[1][23] = neg_seven_u;

        // Add small irrational couplings across other rows (total off-diag <= 4 U per row -> ratio >= 0.9999996).
        for i in 2..(PUBLISHED_ROWS - 1) {
            if i == 23 || i + 1 == 23 {
                continue;
            }
            s[i][i + 1] = two_u.clone();
            s[i + 1][i] = two_u.clone();
        }
        s
    }

    #[test]
    fn synthetic_370_row_s_matrix_reproduces_row_23_open_bracket() {
        let s = build_synthetic_370_matrix();
        let report = verify_s_matrix_ratios(&s, Some(PUBLISHED_WORST_ROW))
            .expect("synthetic 370-row S matrix must verify");
        assert_eq!(report.authority_effect, "None");
        assert_eq!(report.rows_checked, 370);
        assert!(report.symmetric);
        assert!(report.all_diagonals_positive);
        assert!(report.all_rows_sdd);
        assert!(report.all_rows_above_99999_percent);
        assert_eq!(report.worst_row, 23);
        assert!(report.strictly_above_bracket_lo);
        assert!(report.strictly_below_bracket_hi);
        assert!(report.bracket_holds);
        assert!(report.accepted);
    }

    #[test]
    fn open_bracket_rejects_exact_endpoints() {
        let u = f4_from_i64([5, 1, 2, 1]);
        let diag = f4_scale(&u, &BigInt::from(BRACKET_DEN));
        let at_lo = f4_scale(&u, &BigInt::from(BRACKET_LO_NUM));
        let at_hi = f4_scale(&u, &BigInt::from(BRACKET_HI_NUM));

        let (above_lo, below_hi) =
            ratio_in_open_bracket(&at_lo, &diag, BRACKET_LO_NUM, BRACKET_HI_NUM, BRACKET_DEN)
                .unwrap();
        assert!(!above_lo);
        assert!(below_hi);

        let (above_lo, below_hi) =
            ratio_in_open_bracket(&at_hi, &diag, BRACKET_LO_NUM, BRACKET_HI_NUM, BRACKET_DEN)
                .unwrap();
        assert!(above_lo);
        assert!(!below_hi);
    }

    #[test]
    fn negative_controls_for_sdd_symmetry_and_worst_row() {
        let base = build_synthetic_370_matrix();

        // 1. Symmetry broken.
        let mut nonsym = base.clone();
        nonsym[23][0] = f4_add(&nonsym[23][0], &f4_from_i64([1, 0, 0, 0]));
        assert!(matches!(
            verify_s_matrix_ratios(&nonsym, Some(23)),
            Err(PublishedRatioError::NonSymmetric { row: 0, col: 23 })
        ));

        // 2. Non-positive diagonal.
        let mut nonpos = base.clone();
        nonpos[5][5] = f4_from_i64([0, 0, 0, 0]);
        assert!(matches!(
            verify_s_matrix_ratios(&nonpos, Some(23)),
            Err(PublishedRatioError::NonPositiveDiagonal { row: 5 })
        ));

        // 3. Diagonal dominance violated.
        let mut nonsdd = base.clone();
        nonsdd[10][11] = nonsdd[10][10].clone();
        nonsdd[11][10] = nonsdd[10][10].clone();
        assert!(matches!(
            verify_s_matrix_ratios(&nonsdd, Some(23)),
            Err(PublishedRatioError::DiagonalDominanceFailed { row: 10 })
        ));

        // 4. Row 23 margin lowered to 0.99998 (below 99.999% floor and below bracket).
        let mut low_margin = base.clone();
        let u = f4_from_i64([10, 1, 1, 1]);
        let bump = f4_scale(&u, &BigInt::from(200i64));
        low_margin[23][2] = bump.clone();
        low_margin[2][23] = bump;
        let report_low = verify_s_matrix_ratios(&low_margin, Some(23)).expect("still SDD");
        assert!(!report_low.all_rows_above_99999_percent);
        assert!(!report_low.bracket_holds);
        assert!(!report_low.accepted);

        // 5. Row 24 made strictly smaller than row 23 (split across cols 2 and 3 so row 24 is unique worst).
        let mut wrong_row = base.clone();
        let bump8 = f4_scale(&u, &BigInt::from(8i64));
        wrong_row[24][2] = bump8.clone();
        wrong_row[2][24] = bump8.clone();
        wrong_row[24][3] = bump8.clone();
        wrong_row[3][24] = bump8;
        let report_wrong = verify_s_matrix_ratios(&wrong_row, Some(23)).expect("still SDD");
        assert_eq!(report_wrong.worst_row, 24);
        assert!(!report_wrong.accepted);
    }

    #[test]
    fn missing_or_corrupted_v13_zip_fails_closed() {
        let missing = Path::new("/nonexistent/mub6-wall-artifacts-v1.3.zip");
        assert!(matches!(
            verify_published_ratios_from_v13_zip(missing),
            Err(PublishedRatioError::MissingArchive {
                expected_sha256,
                ..
            }) if expected_sha256 == V13_ZIP_SHA256
        ));

        let corrupt = b"corrupted-not-v13-archive";
        assert!(matches!(
            verify_published_ratios_from_v13_bytes(corrupt, "corrupt.zip"),
            Err(PublishedRatioError::DigestMismatch { .. })
        ));
    }
}
