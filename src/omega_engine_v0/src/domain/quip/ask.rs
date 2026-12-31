//! Choosing the one question expected to remove the most ambiguity.

use super::state::QuipState;
use super::QuipRefusal;

#[derive(Clone, Debug, PartialEq)]
pub struct Question {
    pub text: String,
    /// `reply_given_reading[a][i]` = probability of reply `a` if reading `i` is
    /// the intended one. Each column sums to 1.
    pub reply_given_reading: Vec<Vec<f64>>,
    /// What asking costs the person, in bits.
    pub cost_bits: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuestionScore {
    pub index: usize,
    /// Expected entropy drop in bits. Never negative.
    pub drop_bits: f64,
    /// Drop minus cost.
    pub net_bits: f64,
}

/// Expected drop in the state's entropy after the reply (a Holevo quantity).
pub fn expected_drop(state: &QuipState, q: &Question) -> Result<f64, QuipRefusal> {
    let p = state.weights();
    let table = &q.reply_given_reading;
    if table.is_empty() || table.iter().any(|row| row.len() != p.len()) {
        return Err(QuipRefusal::BadLikelihood("table shape does not match the readings"));
    }
    if table.iter().flatten().any(|x| !x.is_finite() || *x < 0.0) || !q.cost_bits.is_finite() || q.cost_bits < 0.0 {
        return Err(QuipRefusal::BadLikelihood("negative or non-finite value"));
    }
    if (0..p.len()).any(|i| (table.iter().map(|row| row[i]).sum::<f64>() - 1.0).abs() > 1e-9) {
        return Err(QuipRefusal::BadLikelihood("replies for a reading must sum to 1"));
    }
    let mut after = 0.0;
    for row in table {
        let joint: Vec<f64> = row.iter().zip(p).map(|(l, w)| l * w).collect();
        let prob: f64 = joint.iter().sum();
        if prob > 1e-12 {
            let posterior: Vec<f64> = joint.iter().map(|x| x / prob).collect();
            after += prob * state.entropy_with(&posterior);
        }
    }
    Ok((state.entropy_bits() - after).max(0.0))
}

/// Best question by drop minus cost, or `None` when no question is worth asking.
pub fn best_question(state: &QuipState, questions: &[Question]) -> Result<Option<QuestionScore>, QuipRefusal> {
    let mut best: Option<QuestionScore> = None;
    for (index, q) in questions.iter().enumerate() {
        let drop_bits = expected_drop(state, q)?;
        let net_bits = drop_bits - q.cost_bits;
        if net_bits > 1e-9 && best.as_ref().map_or(true, |b| net_bits > b.net_bits + 1e-12) {
            best = Some(QuestionScore { index, drop_bits, net_bits });
        }
    }
    Ok(best)
}
