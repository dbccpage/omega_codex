//! Root-gauge normalization of an integer edge table, and a zero loop-sum
//! check on marked triangles.
//!
//! Port of `code/python/src/wdp/genesis_bridges/gauge_and_transport.py` and of
//! its alias modules `root_gauge.py` and `marked_gauge.py` (omega_codex
//! 7871113). No legacy code reused: anomalon cdbd787a9f
//! `omega_wdp/src/genesis_gauge_result.rs` works on the Source-23 result key,
//! not on a bare table.
//!
//! Difference from the Python: [`verify_marked_transport`] refuses a table that
//! is not square. The Python only bounded the indices by the row count, so a
//! short row raised an uncaught `IndexError` and extra columns were ignored.

use num_bigint::BigInt;

use super::core::{refuse, Outcome, RefusalCode};

fn is_square(table: &[Vec<BigInt>]) -> bool {
    table.iter().all(|row| row.len() == table.len())
}

/// Returns `A'[i][j] = A[i][j] - (A[0][j] - A[0][i])`, the table shifted by the
/// potential `phi[j] = A[0][j]`. Row 0 of the result is zero when `A[0][0] = 0`.
/// Refuses an empty or non-square table.
pub fn root_gauge_normalize(table: &[Vec<BigInt>]) -> Outcome<Vec<Vec<BigInt>>> {
    if table.is_empty() || !is_square(table) {
        return refuse(
            RefusalCode::InvalidInput,
            "Table must be a non-empty square matrix",
        );
    }
    let phi = &table[0];
    Ok(table
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row.iter()
                .enumerate()
                .map(|(j, a)| a - (&phi[j] - &phi[i]))
                .collect()
        })
        .collect())
}

/// For each marked `(i, j, k)` checks `A[i][j] + A[j][k] - A[i][k] == 0`.
/// Refuses a non-square table or an index outside `0..n` (`InvalidInput`), and
/// a non-zero loop sum (`CertificateMismatch`, first failing triangle).
pub fn verify_marked_transport(
    source_table: &[Vec<BigInt>],
    markings: &[(i64, i64, i64)],
) -> Outcome<bool> {
    if !is_square(source_table) {
        return refuse(RefusalCode::InvalidInput, "Table must be a square matrix");
    }
    let n = source_table.len();
    let idx = |v: i64| usize::try_from(v).ok().filter(|&u| u < n);
    for &(i, j, k) in markings {
        let (Some(a), Some(b), Some(c)) = (idx(i), idx(j), idx(k)) else {
            return refuse(
                RefusalCode::InvalidInput,
                format!("Marking indices ({i}, {j}, {k}) out of bounds"),
            );
        };
        let t = source_table;
        let loop_sum = &t[a][b] + &t[b][c] - &t[a][c];
        if loop_sum != BigInt::from(0) {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Nonzero loop curvature at triangle ({i}, {j}, {k}): {loop_sum}"),
            );
        }
    }
    Ok(true)
}
