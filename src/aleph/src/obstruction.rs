//! Mirrors `Aleph.Report` (`0.0.0.0.2.Reports.lean`), `Aleph.Obstruction` (`0.0.0.0.3.Obstruction.lean`),
//! and `AlephCore.Kernel` (`1.0.Core.lean`).

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cert {
    pub a: usize,
    pub b: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObstructionVerdict {
    pub has_obstruction: bool,
    pub first_cert: Option<Cert>,
    pub fiber_constant: bool,
    pub push_need_apart_irrefl: bool,
    pub kernel_pattern: Vec<Vec<bool>>,
}

/// Canonical lexicographic search for the first pair `(a, b)` with `pi[a] == pi[b] && need[a] != need[b]`.
pub fn find_first_obstruction(pi: &[i64], need: &[i64]) -> Result<Option<Cert>, AlephError> {
    if pi.len() != need.len() {
        return Err(AlephError::DimensionMismatch {
            expected: pi.len(),
            actual: need.len(),
            context: "obstruction::find_first_obstruction (pi vs need)".to_string(),
        });
    }
    let n = pi.len();
    for a in 0..n {
        for b in 0..n {
            if pi[a] == pi[b] && need[a] != need[b] {
                return Ok(Some(Cert { a, b }));
            }
        }
    }
    Ok(None)
}

pub fn kernel_pattern(pi: &[i64]) -> Vec<Vec<bool>> {
    pi.iter()
        .map(|&a| pi.iter().map(|&b| a == b).collect())
        .collect()
}

pub fn check_obstruction(pi: &[i64], need: &[i64]) -> Result<ObstructionVerdict, AlephError> {
    let first_cert = find_first_obstruction(pi, need)?;
    let has_obstruction = first_cert.is_some();
    let fiber_constant = !has_obstruction;
    let push_need_apart_irrefl = !has_obstruction;
    Ok(ObstructionVerdict {
        has_obstruction,
        first_cert,
        fiber_constant,
        push_need_apart_irrefl,
        kernel_pattern: kernel_pattern(pi),
    })
}

/// Exact port of `AlephCore.Kernel.finDecode` / `scanFrom`.
pub fn fin_decode(c: &[i64], d: &[bool], y: i64) -> Result<bool, AlephError> {
    if c.len() != d.len() {
        return Err(AlephError::DimensionMismatch {
            expected: c.len(),
            actual: d.len(),
            context: "obstruction::fin_decode (c vs d)".to_string(),
        });
    }
    for (&ci, &di) in c.iter().zip(d.iter()) {
        if ci == y {
            return Ok(di);
        }
    }
    Ok(false)
}

