//! Mirrors `AuthorizationIncompleteness` (`fm/lean/Aleph/0.0.0.0.5.AuthIncompleteness.lean`).

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuthVerdict {
    pub adequate: bool,
    pub factors_through_authorizer: Option<bool>,
    pub first_split: Option<[usize; 2]>,
}

/// Checks `Adequate`, optional `FactorsThrough`, and the first validity-splitting pair.
pub fn check_auth(
    report: &[i64],
    valid: &[bool],
    authorize_map: Option<&[[i64; 2]]>,
) -> Result<AuthVerdict, AlephError> {
    if report.len() != valid.len() {
        return Err(AlephError::DimensionMismatch {
            expected: report.len(),
            actual: valid.len(),
            context: "auth::check_auth (report vs valid)".to_string(),
        });
    }
    let n = report.len();
    let mut first_split: Option<[usize; 2]> = None;
    'outer: for a in 0..n {
        for b in 0..n {
            if report[a] == report[b] && valid[a] != valid[b] {
                first_split = Some([a, b]);
                break 'outer;
            }
        }
    }
    let adequate = first_split.is_none();
    let factors_through_authorizer = authorize_map.map(|pairs| {
        report.iter().zip(valid.iter()).all(|(&r, &v)| {
            let auth_val = pairs
                .iter()
                .find(|entry| entry[0] == r)
                .map(|entry| entry[1] != 0)
                .unwrap_or(false);
            auth_val == v
        })
    });
    Ok(AuthVerdict {
        adequate,
        factors_through_authorizer,
        first_split,
    })
}

