//! Which part of a prompt carries the effect: remove each part and rescore.

use super::QuipRefusal;

#[derive(Clone, Debug, PartialEq)]
pub struct PartEffect {
    pub part: usize,
    /// Score of the full prompt minus the score without this part.
    pub effect: f64,
}

/// Leave-one-out effects, largest magnitude first. Costs `parts + 1` scores.
/// Two parts that say the same thing each score zero here, because either one
/// covers for the other. Finding those needs joint removals.
pub fn leave_one_out(parts: &[&str], mut score: impl FnMut(&str) -> f64) -> Result<Vec<PartEffect>, QuipRefusal> {
    if parts.len() < 2 {
        return Err(QuipRefusal::BadText("ablation needs at least two parts"));
    }
    let full = score(&parts.join("\n"));
    let mut out = Vec::with_capacity(parts.len());
    for part in 0..parts.len() {
        let rest: Vec<&str> = parts.iter().enumerate().filter(|(i, _)| *i != part).map(|(_, p)| *p).collect();
        let effect = full - score(&rest.join("\n"));
        if !effect.is_finite() {
            return Err(QuipRefusal::BadText("score is not finite"));
        }
        out.push(PartEffect { part, effect });
    }
    out.sort_by(|a, b| b.effect.abs().total_cmp(&a.effect.abs()).then(a.part.cmp(&b.part)));
    Ok(out)
}
