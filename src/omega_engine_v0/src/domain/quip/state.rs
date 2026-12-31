//! The k by k state of a reading set, and its ordinary-probability twins.

use super::QuipRefusal;
use crate::white_barn::{DensityMatrix, C64};

/// What must match on both sides before two states are compared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    /// Model, prompt template and sampling settings that produced the readings.
    pub sampler: String,
    /// How a reading became a vector or a similarity.
    pub feature_map: String,
    /// What decided agree / contradict / unrelated.
    pub pair_checker: String,
    /// Number of samples requested.
    pub samples: usize,
}

/// One distinct reading and how many samples produced it.
#[derive(Clone, Debug, PartialEq)]
pub struct Reading {
    pub text: String,
    pub count: u64,
    pub features: Vec<f64>,
}

#[derive(Clone, Debug)]
pub struct QuipState {
    terms: Terms,
    weights: Vec<f64>,
    /// Unit feature vectors, one per reading.
    vectors: Vec<Vec<f64>>,
}

pub(crate) fn shannon_bits(p: &[f64]) -> f64 {
    p.iter().filter(|&&x| x > 1e-12).map(|x| -x * x.log2()).sum::<f64>().max(0.0)
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// Entropy in bits of `sum_i w_i |v_i><v_i|`, computed from the Gram matrix.
fn gram_spectrum(weights: &[f64], vectors: &[&[f64]]) -> Vec<f64> {
    let k = weights.len();
    let mut data = vec![C64::ZERO; k * k];
    for i in 0..k {
        for j in 0..k {
            data[i * k + j] = C64::real((weights[i] * weights[j]).sqrt() * dot(vectors[i], vectors[j]));
        }
    }
    DensityMatrix { dim: k, data }.eigenvalues()
}

impl QuipState {
    pub fn try_new(terms: Terms, readings: &[Reading]) -> Result<Self, QuipRefusal> {
        if readings.is_empty() {
            return Err(QuipRefusal::NoReadings);
        }
        if [&terms.sampler, &terms.feature_map, &terms.pair_checker].iter().any(|t| t.trim().is_empty()) {
            return Err(QuipRefusal::BadTerms("empty term"));
        }
        if readings.iter().any(|r| r.count == 0) {
            return Err(QuipRefusal::ZeroWeight);
        }
        let total: u64 = readings.iter().map(|r| r.count).sum();
        if total != terms.samples as u64 {
            return Err(QuipRefusal::BadTerms("sample count differs from the readings"));
        }
        let dim = readings[0].features.len();
        let mut vectors = Vec::with_capacity(readings.len());
        for r in readings {
            if r.features.len() != dim || dim == 0 {
                return Err(QuipRefusal::BadFeatures("feature lengths differ or are zero"));
            }
            let norm = dot(&r.features, &r.features).sqrt();
            if !norm.is_finite() || norm < 1e-12 {
                return Err(QuipRefusal::BadFeatures("zero or non-finite vector"));
            }
            vectors.push(r.features.iter().map(|x| x / norm).collect());
        }
        let weights = readings.iter().map(|r| r.count as f64 / total as f64).collect();
        Ok(QuipState { terms, weights, vectors })
    }

    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    pub fn weights(&self) -> &[f64] {
        &self.weights
    }

    /// Eigenvalues of the k by k Gram matrix, largest first.
    pub fn spectrum(&self) -> Vec<f64> {
        self.reweighted_spectrum(&self.weights)
    }

    fn reweighted_spectrum(&self, weights: &[f64]) -> Vec<f64> {
        let refs: Vec<&[f64]> = self.vectors.iter().map(Vec::as_slice).collect();
        gram_spectrum(weights, &refs)
    }

    /// Von Neumann entropy in bits.
    pub fn entropy_bits(&self) -> f64 {
        shannon_bits(&self.spectrum())
    }

    /// Entropy after the readings are given other probabilities.
    pub(crate) fn entropy_with(&self, weights: &[f64]) -> f64 {
        shannon_bits(&self.reweighted_spectrum(weights))
    }

    pub fn purity(&self) -> f64 {
        self.spectrum().iter().map(|x| x * x).sum()
    }

    /// Twin 1: entropy of the reading frequencies, ignoring similarity.
    pub fn frequency_entropy_bits(&self) -> f64 {
        shannon_bits(&self.weights)
    }

    /// Twin 2: the same state with its off-diagonal terms removed in the
    /// feature basis. The quantum wording must beat this to be kept.
    pub fn diagonal_entropy_bits(&self) -> f64 {
        let dim = self.vectors[0].len();
        let diag: Vec<f64> = (0..dim)
            .map(|a| self.weights.iter().zip(&self.vectors).map(|(w, v)| w * v[a] * v[a]).sum())
            .collect();
        shannon_bits(&diag)
    }
}

/// Quantum Jensen-Shannon divergence in bits, in `[0, 1]`.
/// Refused unless both states have the same `Terms`.
pub fn divergence_bits(a: &QuipState, b: &QuipState) -> Result<f64, QuipRefusal> {
    if a.terms != b.terms || a.vectors[0].len() != b.vectors[0].len() {
        return Err(QuipRefusal::TermsDiffer);
    }
    let weights: Vec<f64> = a.weights.iter().chain(&b.weights).map(|w| w / 2.0).collect();
    let vectors: Vec<&[f64]> = a.vectors.iter().chain(&b.vectors).map(Vec::as_slice).collect();
    let mixed = shannon_bits(&gram_spectrum(&weights, &vectors));
    Ok((mixed - (a.entropy_bits() + b.entropy_bits()) / 2.0).clamp(0.0, 1.0))
}
