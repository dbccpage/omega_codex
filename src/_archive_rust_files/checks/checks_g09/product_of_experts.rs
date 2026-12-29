//! Published F4 numerical normalization. Scores are finite/nonnegative, not bounded by one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PoeError {
    EmptyCandidates,
    EmptyExperts,
    Ragged {
        candidate: usize,
        expected: usize,
        actual: usize,
    },
    InvalidScore {
        candidate: usize,
        expert: usize,
    },
    EmptyJointSupport,
}
/// Log-domain port of ReliabilityModels.normalized_product_of_experts.
/// Finite log/exp precision and very small normalized tails remain platform dependent.
pub fn normalized_product_of_experts(rows: &[Vec<f64>]) -> Result<Vec<f64>, PoeError> {
    let first = rows.first().ok_or(PoeError::EmptyCandidates)?;
    let experts = first.len();
    if experts == 0 {
        return Err(PoeError::EmptyExperts);
    }
    let mut log_masses = Vec::with_capacity(rows.len());
    let mut maximum = f64::NEG_INFINITY;
    for (candidate, row) in rows.iter().enumerate() {
        if row.len() != experts {
            return Err(PoeError::Ragged {
                candidate,
                expected: experts,
                actual: row.len(),
            });
        }
        let mut has_zero = false;
        let mut log_mass = 0.0;
        for (expert, &p) in row.iter().enumerate() {
            if p < 0.0 || !p.is_finite() {
                return Err(PoeError::InvalidScore { candidate, expert });
            }
            if p == 0.0 {
                has_zero = true;
            } else if !has_zero {
                log_mass += p.ln();
            }
        }
        if has_zero {
            log_masses.push(None);
        } else {
            maximum = maximum.max(log_mass);
            log_masses.push(Some(log_mass));
        }
    }
    if maximum == f64::NEG_INFINITY {
        return Err(PoeError::EmptyJointSupport);
    }
    let masses: Vec<f64> = log_masses
        .iter()
        .map(|v| v.map_or(0.0, |v| (v - maximum).exp()))
        .collect();
    let denominator: f64 = masses.iter().sum();
    Ok(masses.into_iter().map(|m| m / denominator).collect())
}
