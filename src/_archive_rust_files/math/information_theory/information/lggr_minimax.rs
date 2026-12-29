//! Checked rational transport of DER-219. Canonical integer kernels remain the
//! computation; exact common denominators and preflight checks prevent overflow.
//! Refusal is a runtime limit, not failure of the unbounded Lean theorem.
use super::decoder_minimax as canonical;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, ToPrimitive};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MinimaxError {
    ScaledTargetOutsideI64,
    WidthOverflow,
    MidpointOverflow,
    ErrorOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinimaxResult {
    pub scale: BigInt,
    pub width: Q,
    pub radius: Q,
    pub midpoint: BTreeMap<i64, Q>,
    pub midpoint_error: Q,
}

/// Every row is a distinct listed occurrence. Repeated reports form a fibre;
/// repeated rows are retained. Empty input returns zero with no occupied reports.
/// Off-image reports are absent from `midpoint`; no decoder default is imposed.
pub fn rational_minimax(table: &[(i64, Q)]) -> Result<MinimaxResult, MinimaxError> {
    let scale = table
        .iter()
        .fold(BigInt::one(), |d, (_, q)| d.lcm(q.denom()));
    let mut encoded = Vec::with_capacity(table.len());
    let mut report_ids = BTreeMap::new();
    for (report, q) in table {
        let id = report_ids.len();
        report_ids.entry(*report).or_insert(id);
        encoded.push(
            (q.numer() * (&scale / q.denom()))
                .to_i64()
                .ok_or(MinimaxError::ScaledTargetOutsideI64)?,
        );
    }
    let hs: Vec<_> = (0..table.len()).collect();
    let p = |x: usize| report_ids[&table[x].0];
    let f = |x: usize| encoded[x];
    let mut sums = BTreeMap::new();
    for (&report, &id) in &report_ids {
        let (lo, hi) = canonical::lo_hi(&p, &f, &hs, id);
        hi.checked_sub(lo).ok_or(MinimaxError::WidthOverflow)?;
        lo.checked_add(hi).ok_or(MinimaxError::MidpointOverflow)?;
        sums.insert(report, canonical::mid(&p, &f, &hs, id));
    }
    for (x, (report, _)) in table.iter().enumerate() {
        encoded[x]
            .checked_mul(2)
            .and_then(|v| v.checked_sub(sums[report]))
            .and_then(i64::checked_abs)
            .ok_or(MinimaxError::ErrorOverflow)?;
    }
    let width = Q::new(canonical::max_width(&p, &f, &hs).into(), scale.clone());
    let twice_scale: BigInt = &scale * 2;
    let midpoint_error = Q::new(
        canonical::worst(2, &f, &|x| sums[&table[x].0], &hs).into(),
        twice_scale.clone(),
    );
    let midpoint = sums
        .into_iter()
        .map(|(r, s)| (r, Q::new(s.into(), twice_scale.clone())))
        .collect();
    Ok(MinimaxResult {
        scale,
        radius: &width / Q::from_integer(2.into()),
        width,
        midpoint,
        midpoint_error,
    })
}

/// Integer decoder optimum for the two-point problem. Widen before every sum
/// and difference. Euclidean division matches Lean Int even for negative sums.
pub fn integer_two_point(a: i64, b: i64) -> Option<(i64, u64)> {
    if a > b {
        return None;
    }
    let (a, b) = (i128::from(a), i128::from(b));
    Some(((a + b).div_euclid(2) as i64, ((b - a + 1) / 2) as u64))
}
