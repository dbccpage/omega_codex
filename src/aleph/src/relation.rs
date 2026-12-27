//! Mirrors `Aleph.Relation` (`fm/lean/Aleph/0.0.0.0.1.Relation.lean`, **WIR**).

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelationVerdict {
    pub irrefl: bool,
    pub symm: bool,
    pub witness_valid: bool,
    pub endpoints_distinct: bool,
}

pub fn check_matrix_square(rel: &[Vec<bool>]) -> Result<usize, AlephError> {
    let n = rel.len();
    for (i, row) in rel.iter().enumerate() {
        if row.len() != n {
            return Err(AlephError::DimensionMismatch {
                expected: n,
                actual: row.len(),
                context: format!("relation::check_matrix_square row {i}"),
            });
        }
    }
    Ok(n)
}

pub fn is_irrefl(rel: &[Vec<bool>]) -> bool {
    rel.iter()
        .enumerate()
        .all(|(i, row)| row.get(i).is_some_and(|&v| !v))
}

pub fn is_symm(rel: &[Vec<bool>]) -> bool {
    let n = rel.len();
    if rel.iter().any(|row| row.len() != n) {
        return false;
    }
    for (i, row) in rel.iter().enumerate() {
        for (j, &val) in row.iter().enumerate() {
            if val && !rel[j][i] {
                return false;
            }
        }
    }
    true
}

/// Checks whether `(rel, left, right)` forms a valid `Aleph.Relation.Witnessed` (WIR).
pub fn check_wir(
    rel: &[Vec<bool>],
    left: Option<usize>,
    right: Option<usize>,
) -> Result<RelationVerdict, AlephError> {
    let n = check_matrix_square(rel)?;
    let irrefl = is_irrefl(rel);
    let symm = is_symm(rel);
    let (witness_valid, endpoints_distinct) = match (left, right) {
        (Some(a), Some(b)) => {
            if a >= n || b >= n {
                return Err(AlephError::OutOfRange {
                    field: "left/right".to_string(),
                    detail: format!("witness indices ({a}, {b}) out of bounds for n={n}"),
                });
            }
            let holds = rel[a][b];
            (irrefl && holds, a != b)
        }
        (None, None) => (false, false),
        _ => {
            return Err(AlephError::MalformedInput(
                "both left and right must be provided or both omitted".to_string(),
            ))
        }
    };
    Ok(RelationVerdict {
        irrefl,
        symm,
        witness_valid,
        endpoints_distinct,
    })
}

