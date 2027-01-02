//! --- yaml
//! title: conformal_volume
//! file_name: conformal_volume.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/conformal_volume.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Omega-015: Conformal Volume verification (Lambda-060 frontier).
//!
//! Compares the volume measure derived from a causal set to the expected
//! continuum volume. If they match, the solution is geometric ("Real");
//! if they diverge, the solution is "Noise" (dust).
//!
//! Input: CausalSet + dimension estimate d.
//! Output: ConformalVolumeVerdict { volume_ratio, is_geometric, confidence }.

use crate::causal_set::{myrheim_meyer_dimension, CausalSet};

/// Result of the Omega-015 conformal volume check.
#[derive(Debug, Clone)]
pub struct ConformalVolumeVerdict {
    /// Mean ratio V_discrete / V_continuum over sampled intervals.
    pub volume_ratio: f64,
    /// True if the volume measure is consistent with a d-dimensional manifold.
    pub is_geometric: bool,
    /// Confidence in [0, 1]; 1 when ratio ≈ 1.
    pub confidence: f64,
    /// Number of intervals sampled.
    pub samples_used: usize,
}

const DEFAULT_RATIO_LOW: f64 = 0.2;
const DEFAULT_RATIO_HIGH: f64 = 5.0;
const MIN_INTERVAL_SIZE: usize = 2;
const MAX_SAMPLES: usize = 200;

/// Compute the conformal volume verdict for a causal set and dimension.
///
/// For each causally related pair (a, b), the discrete volume is |I(a,b)| (element count)
/// and the continuum proxy is L^d where L = longest_chain(a,b). For a manifold-like
/// sprinkling, n ~ L^d so the ratio n / L^d should be roughly constant (≈ 1).
pub fn conformal_volume_verdict(
    cs: &CausalSet,
    dimension: f64,
    ratio_low: Option<f64>,
    ratio_high: Option<f64>,
    max_samples: Option<usize>,
) -> ConformalVolumeVerdict {
    let ratio_low = ratio_low.unwrap_or(DEFAULT_RATIO_LOW);
    let ratio_high = ratio_high.unwrap_or(DEFAULT_RATIO_HIGH);
    let max_samples = max_samples.unwrap_or(MAX_SAMPLES);

    let mut ratios = Vec::new();

    let n_events = cs.events.len();
    if n_events >= 2 {
        let approx_pairs = n_events.saturating_mul(n_events.saturating_sub(1)) / 2;
        let effective_max_samples = max_samples.max(1);
        let stride = (approx_pairs / effective_max_samples).max(1);

        let mut pair_index: usize = 0;

        for (i, a_ev) in cs.events.iter().enumerate() {
            for (j, b_ev) in cs.events.iter().enumerate() {
                if i == j {
                    continue;
                }

                let current_index = pair_index;
                pair_index = pair_index.wrapping_add(1);

                if current_index % stride != 0 {
                    continue;
                }

                let a = a_ev.label;
                let b = b_ev.label;
                if !cs.precedes(a, b) {
                    continue;
                }
                let n = cs.interval(a, b).len();
                if n < MIN_INTERVAL_SIZE {
                    continue;
                }
                let l = cs.longest_chain(a, b);
                let l_f = (l.max(1)) as f64;
                let d = dimension.max(0.1);
                let v_continuum = l_f.powf(d);
                if v_continuum < 1e-30 {
                    continue;
                }
                let r = n as f64 / v_continuum;
                ratios.push(r);
            }
        }
    }

    if ratios.is_empty() {
        return ConformalVolumeVerdict {
            volume_ratio: 0.0,
            is_geometric: false,
            confidence: 0.0,
            samples_used: 0,
        };
    }

    let volume_ratio = ratios.iter().sum::<f64>() / ratios.len() as f64;
    let is_geometric = volume_ratio >= ratio_low && volume_ratio <= ratio_high;
    let deviation = (volume_ratio - 1.0).abs();
    let confidence = (1.0 - (deviation / 2.0).min(1.0)).max(0.0);

    ConformalVolumeVerdict {
        volume_ratio,
        is_geometric,
        confidence,
        samples_used: ratios.len(),
    }
}

/// Convenience: compute dimension from the causal set (largest interval) then run verdict.
pub fn conformal_volume_verdict_auto_dim(
    cs: &CausalSet,
    ratio_low: Option<f64>,
    ratio_high: Option<f64>,
) -> ConformalVolumeVerdict {
    let mut best_dim = 2.0f64;
    let mut best_n = 0usize;

    // Full scan over all ordered pairs: we keep the interval with maximum size (and valid
    // Myrheim-Meyer dimension). Iteration order is irrelevant—we always get the global max.
    for a_ev in &cs.events {
        for b_ev in &cs.events {
            let a = a_ev.label;
            let b = b_ev.label;
            if a == b || !cs.precedes(a, b) {
                continue;
            }
            let n = cs.interval(a, b).len();
            if n >= 3 && n > best_n {
                let d = myrheim_meyer_dimension(cs, a, b);
                if d > 0.0 {
                    best_n = n;
                    best_dim = d;
                }
            }
        }
    }

    conformal_volume_verdict(cs, best_dim, ratio_low, ratio_high, None)
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, BTreeSet};

    fn minkowski_like_chain(n: usize) -> CausalSet {
        // Linear chain: 0 -> 1 -> ... -> n-1. Longest chain = n-1, intervals have predictable volume.
        let events: Vec<crate::causal_set::CausalEvent> = (0..n)
            .map(|i| crate::causal_set::CausalEvent {
                label: i,
                coords: Vec::new(),
            })
            .collect();
        let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        for i in 0..n {
            let succs: BTreeSet<usize> = ((i + 1)..n).collect();
            if !succs.is_empty() {
                relation.insert(i, succs);
            }
        }
        CausalSet { events, relation }
    }

    fn _random_dag(n: usize, edge_prob: f64) -> CausalSet {
        use rand::prelude::*;
        let mut rng = rand::rng();
        let events: Vec<crate::causal_set::CausalEvent> = (0..n)
            .map(|i| crate::causal_set::CausalEvent {
                label: i,
                coords: Vec::new(),
            })
            .collect();
        let mut relation: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        for i in 0..n {
            let mut succs = BTreeSet::new();
            for j in (i + 1)..n {
                if rng.random::<f64>() < edge_prob {
                    succs.insert(j);
                }
            }
            if !succs.is_empty() {
                relation.insert(i, succs);
            }
        }
        CausalSet { events, relation }
    }

    #[test]
    fn empty_causal_set_returns_zero_confidence() {
        let events = vec![];
        let relation = HashMap::new();
        let cs = CausalSet { events, relation };
        let v = conformal_volume_verdict(&cs, 2.0, None, None, None);
        assert_eq!(v.samples_used, 0);
        assert!(!v.is_geometric);
        assert_eq!(v.confidence, 0.0);
    }

    #[test]
    fn single_element_no_intervals() {
        let events = vec![crate::causal_set::CausalEvent {
            label: 0,
            coords: Vec::new(),
        }];
        let relation = HashMap::new();
        let cs = CausalSet { events, relation };
        let v = conformal_volume_verdict(&cs, 2.0, None, None, None);
        assert_eq!(v.samples_used, 0);
    }

    #[test]
    fn chain_2d_geometric() {
        // 1->2->3->4->5: intervals like I(1,5) have n=5, L=4. For d=2, L^d=16, ratio = 5/16.
        // Many intervals: (1,2) n=2 L=1 -> 2/1=2; (1,3) n=3 L=2 -> 3/4=0.75; etc.
        let cs = minkowski_like_chain(8);
        let v = conformal_volume_verdict(&cs, 2.0, Some(0.1), Some(10.0), Some(100));
        assert!(v.samples_used > 0, "should have sampled intervals");
        // Chain is 1D-like (linear order); with d=2 we still get a finite ratio band.
        assert!(v.volume_ratio > 0.0);
    }

    #[test]
    fn verdict_auto_dim_smoke() {
        let cs = minkowski_like_chain(10);
        let v = conformal_volume_verdict_auto_dim(&cs, None, None);
        assert!(v.samples_used > 0);
        assert!(v.volume_ratio >= 0.0);
        assert!(v.confidence >= 0.0 && v.confidence <= 1.0);
    }
}
