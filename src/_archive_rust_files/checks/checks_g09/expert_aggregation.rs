//! Source decision helpers accompanying F5's engineering positioning statement.
//! These thresholded binary decisions do not compare normalized PoE rankings.
#[derive(Debug, Clone, Copy)]
pub enum VerdictInput {
    Bool(bool),
    Integer(i128),
    Float(f64),
    Other,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AggregationError {
    LengthMismatch,
    EmptyEnsemble,
    InvalidThreshold,
    VerdictType { index: usize },
    VerdictValue { index: usize },
    InvalidWeight { index: usize },
}
fn verdicts(values: &[VerdictInput]) -> Result<Vec<bool>, AggregationError> {
    values
        .iter()
        .enumerate()
        .map(|(index, v)| match v {
            VerdictInput::Bool(b) => Ok(*b),
            VerdictInput::Integer(0) => Ok(false),
            VerdictInput::Integer(1) => Ok(true),
            VerdictInput::Integer(_) => Err(AggregationError::VerdictValue { index }),
            VerdictInput::Float(_) | VerdictInput::Other => {
                Err(AggregationError::VerdictType { index })
            }
        })
        .collect()
}
/// Validate every verdict before conjunction; the empty conjunction accepts.
pub fn product_of_experts_pass(values: &[VerdictInput]) -> Result<bool, AggregationError> {
    Ok(verdicts(values)?.into_iter().all(|v| v))
}
/// Inclusive weighted threshold, preserving the source's max-weight scaling.
/// A nonempty zero-weight ensemble refuses even at threshold zero.
/// Floating arithmetic is executable evidence, not the exact ordered-field theorem.
pub fn mixture_of_experts_pass(
    values: &[VerdictInput],
    weights: &[f64],
    threshold: f64,
) -> Result<bool, AggregationError> {
    if values.len() != weights.len() {
        return Err(AggregationError::LengthMismatch);
    }
    if values.is_empty() {
        return Err(AggregationError::EmptyEnsemble);
    }
    if !threshold.is_finite() || !(0.0..=1.0).contains(&threshold) {
        return Err(AggregationError::InvalidThreshold);
    }
    let bits = verdicts(values)?;
    let mut maximum = 0.0_f64;
    for (index, &w) in weights.iter().enumerate() {
        if !w.is_finite() || w < 0.0 {
            return Err(AggregationError::InvalidWeight { index });
        }
        maximum = maximum.max(w);
    }
    if maximum == 0.0 {
        return Ok(false);
    }
    let mut denominator = 0.0;
    let mut numerator = 0.0;
    for (&w, b) in weights.iter().zip(bits) {
        let scaled = w / maximum;
        denominator += scaled;
        numerator += scaled * u8::from(b) as f64;
    }
    Ok(numerator / denominator >= threshold)
}
