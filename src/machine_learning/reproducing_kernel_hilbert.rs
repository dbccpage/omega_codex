//! `reproducing_kernel_hilbert` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5a4d8047;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5a4d8047<T> = std::result::Result<T, BoundaryError_5a4d8047>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reproducing_kernel_hilbert` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReproducingKernelHilbert {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ReproducingKernelHilbert {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: code/rust/src/sciences/machine_learning/src/reproducing_kernel_hilbert.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:reproducing-kernel-hilbert:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ReproducingKernelHilbert::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ReproducingKernelHilbert::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Strict positive-definiteness of a symmetric integer Gram matrix of order at most 3,
/// by Sylvester's criterion on the leading principal minors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PositiveDefiniteGram {
    order: usize,
    leading_minors: Vec<i128>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GramError {
    Bound,
    Shape,
    Symmetry,
    Minor { index: usize, value: i128 },
    Overflow,
}

impl std::fmt::Display for GramError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bound => write!(f, "Gram order must be in 1..=3"),
            Self::Shape => write!(f, "Gram matrix must be square"),
            Self::Symmetry => write!(f, "Gram matrix must be symmetric"),
            Self::Minor { index, value } => {
                write!(f, "leading minor {index} is {value}, not positive")
            }
            Self::Overflow => write!(f, "checked determinant overflow"),
        }
    }
}

impl std::error::Error for GramError {}

impl PositiveDefiniteGram {
    pub fn certify(order: usize, gram: &[i64]) -> Result<Self, GramError> {
        if !(1..=3).contains(&order) {
            return Err(GramError::Bound);
        }
        let cells = order.checked_mul(order).ok_or(GramError::Overflow)?;
        if gram.len() != cells {
            return Err(GramError::Shape);
        }
        for i in 0..order {
            for j in 0..order {
                if gram.get(i * order + j) != gram.get(j * order + i) {
                    return Err(GramError::Symmetry);
                }
            }
        }
        let mut leading_minors = Vec::with_capacity(order);
        for k in 1..=order {
            let det = leading_det(order, gram, k)?;
            if det <= 0 {
                return Err(GramError::Minor { index: k, value: det });
            }
            leading_minors.push(det);
        }
        Ok(Self { order, leading_minors })
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn leading_minors(&self) -> &[i128] {
        &self.leading_minors
    }
}

fn entry(order: usize, gram: &[i64], i: usize, j: usize) -> Result<i128, GramError> {
    gram.get(i * order + j).copied().map(i128::from).ok_or(GramError::Shape)
}

fn cofactor_2x2(a: i128, b: i128, c: i128, d: i128) -> Result<i128, GramError> {
    let ad = a.checked_mul(d).ok_or(GramError::Overflow)?;
    let bc = b.checked_mul(c).ok_or(GramError::Overflow)?;
    ad.checked_sub(bc).ok_or(GramError::Overflow)
}

fn leading_det_2(order: usize, gram: &[i64]) -> Result<i128, GramError> {
    let a = entry(order, gram, 0, 0)?;
    let b = entry(order, gram, 0, 1)?;
    let c = entry(order, gram, 1, 0)?;
    let d = entry(order, gram, 1, 1)?;
    cofactor_2x2(a, b, c, d)
}

fn read_row_3(order: usize, gram: &[i64], r: usize) -> Result<(i128, i128, i128), GramError> {
    Ok((
        entry(order, gram, r, 0)?,
        entry(order, gram, r, 1)?,
        entry(order, gram, r, 2)?,
    ))
}

fn leading_det_3(order: usize, gram: &[i64]) -> Result<i128, GramError> {
    let (a, b, c) = read_row_3(order, gram, 0)?;
    let (d, e, f) = read_row_3(order, gram, 1)?;
    let (g, h, i) = read_row_3(order, gram, 2)?;
    let t1 = cofactor_2x2(e, f, h, i)?;
    let t2 = cofactor_2x2(d, f, g, i)?;
    let t3 = cofactor_2x2(d, e, g, h)?;
    let p1 = a.checked_mul(t1).ok_or(GramError::Overflow)?;
    let p2 = b.checked_mul(t2).ok_or(GramError::Overflow)?;
    let p3 = c.checked_mul(t3).ok_or(GramError::Overflow)?;
    p1.checked_sub(p2)
        .and_then(|v| v.checked_add(p3))
        .ok_or(GramError::Overflow)
}

fn leading_det(order: usize, gram: &[i64], k: usize) -> Result<i128, GramError> {
    match k {
        1 => entry(order, gram, 0, 0),
        2 => leading_det_2(order, gram),
        3 => leading_det_3(order, gram),
        _ => Err(GramError::Bound),
    }
}

#[cfg(test)]
mod exact_gram_tests {
    use super::*;

    #[test]
    fn a_diagonally_dominant_pair_is_positive_definite() {
        let gram = PositiveDefiniteGram::certify(2, &[2, 1, 1, 2]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(gram.order(), 2);
        assert_eq!(gram.leading_minors(), &[2, 3]);
    }

    #[test]
    fn an_indefinite_pair_is_refused() {
        assert!(matches!(
            PositiveDefiniteGram::certify(2, &[1, 2, 2, 1]),
            Err(GramError::Minor { index: 2, value: -3 })
        ));
    }
}
