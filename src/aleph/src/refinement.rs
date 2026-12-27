//! Mirrors `Aleph.Refinement` (`0.0.0.0.4.Refinement.lean`) and `AlephCore.Kernel.Joint`.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementVerdict {
    pub joint_pairs: Vec<[i64; 2]>,
    pub joint_refines_pi: bool,
    pub joint_refines_need: bool,
    pub joint_idempotent: bool,
    pub strictly_separates_cert: bool,
}

pub fn refines_pairs(p: &[[i64; 2]], q: &[i64]) -> bool {
    let n = p.len();
    if q.len() != n {
        return false;
    }
    for a in 0..n {
        for b in 0..n {
            if p[a] == p[b] && q[a] != q[b] {
                return false;
            }
        }
    }
    true
}

pub fn check_joint(pi: &[i64], need: &[i64]) -> Result<RefinementVerdict, AlephError> {
    if pi.len() != need.len() {
        return Err(AlephError::DimensionMismatch {
            expected: pi.len(),
            actual: need.len(),
            context: "refinement::check_joint (pi vs need)".to_string(),
        });
    }
    let n = pi.len();
    let joint_pairs: Vec<[i64; 2]> = pi
        .iter()
        .zip(need.iter())
        .map(|(&p, &q)| [p, q])
        .collect();
    let joint_refines_pi = refines_pairs(&joint_pairs, pi);
    let joint_refines_need = refines_pairs(&joint_pairs, need);
    let mut joint_idempotent = true;
    'idem: for a in 0..n {
        for b in 0..n {
            let lhs = joint_pairs[a] == joint_pairs[b] && need[a] == need[b];
            let rhs = joint_pairs[a] == joint_pairs[b];
            if lhs != rhs {
                joint_idempotent = false;
                break 'idem;
            }
        }
    }
    let mut strictly_separates_cert = false;
    'sep: for a in 0..n {
        for b in 0..n {
            if pi[a] == pi[b] && need[a] != need[b] && joint_pairs[a] != joint_pairs[b] {
                strictly_separates_cert = true;
                break 'sep;
            }
        }
    }
    Ok(RefinementVerdict {
        joint_pairs,
        joint_refines_pi,
        joint_refines_need,
        joint_idempotent,
        strictly_separates_cert,
    })
}

