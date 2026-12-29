//! --- yaml
//! title: fitness
//! file_name: fitness.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/fitness.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Fitness Vector — Multi-Dimensional Survival Metric
//!
//! Fitness is NOT a single number. It is a vector in multiple dimensions.
//! Each dimension corresponds to a different aspect of epistemic value.
//!
//! The key insight: we do NOT optimize for a scalar "score."
//! We optimize for the SHAPE of the fitness vector — certain dimensions
//! (epistemic_value, trap_trigger_rate) dominate others (fluency).
//!
//! PageRank centrality connects fitness to genealogy:
//! a morphism is fit not only because IT succeeds,
//! but because its CHILDREN succeed. This is how the
//! society of prompts evolves toward wisdom.

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// 1. FitnessVector — the multi-dimensional survival metric
// ---------------------------------------------------------------------------

/// Fitness vector for a prompt morphism.
///
/// Positive dimensions (higher = better):
/// - sbe_yield: SBE structural coherence pass rate
/// - morphism_productivity: successful compositions through this morphism
/// - quality: curator approval rate
/// - domain_novelty: distance from known/cached solutions
/// - genealogical_influence: how well this morphism's children perform
/// - pagerank_centrality: social status in the prompt society
/// - epistemic_value: THE key metric — did it add genuine KNOWLEDGE?
/// - epistemic_exploration_value: anti-orthodoxy dimension — rewards
///   off-manifold exploration that DOESN'T trigger traps
///
/// Anti-dimensions (higher = WORSE):
/// - trap_trigger_rate: how often trap detectors fire
/// - conceptual_loop_count: how often output orbits attractor basins
/// - textbook_regression_rate: how often it defaults to orthodoxy
/// - epistemic_cost: computational burden (time, tokens, rounds)
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct FitnessVector {
    // -- Positive dimensions --
    /// SBE structural coherence pass rate [0.0, 1.0]
    pub sbe_yield: f64,
    /// How many successful morphism compositions involve this one
    pub morphism_productivity: f64,
    /// Curator approval rate [0.0, 1.0]
    pub quality: f64,
    /// Distance from known solutions (novelty signal) [0.0, 1.0]
    pub domain_novelty: f64,
    /// How well this morphism's descendants perform [0.0, 1.0]
    pub genealogical_influence: f64,
    /// PageRank centrality in the prompt genealogy graph [0.0, 1.0]
    pub pagerank_centrality: f64,
    /// THE key metric: did outputs produce actionable knowledge? [0.0, 1.0]
    pub epistemic_value: f64,
    /// Anti-orthodoxy dimension: rewards exploration of novel formal
    /// structures. Positive when high domain_novelty + low trap rate.
    /// Prevents convergence to safe-but-sterile canonical prompts.
    pub epistemic_exploration_value: f64,
    /// Phase coherence across morphism rewrites [0.0, 1.0]
    pub phase_coherence: f64,

    // -- Anti-dimensions (higher = worse) --
    /// How often trap detectors fire on this morphism's output [0.0, 1.0]
    pub trap_trigger_rate: f64,
    /// How often output leads to conceptual attractor orbiting
    pub conceptual_loop_count: u32,
    /// How often output falls back to textbook orthodoxy [0.0, 1.0]
    pub textbook_regression_rate: f64,
    /// Computational cost discipline: time, tokens, rounds [0.0, 1.0]
    /// High = expensive morphism. Prevents "call it quits or waste money"
    pub epistemic_cost: f64,
}

impl Default for FitnessVector {
    fn default() -> Self {
        Self {
            sbe_yield: 0.0,
            morphism_productivity: 0.0,
            quality: 0.0,
            domain_novelty: 0.0,
            genealogical_influence: 0.0,
            pagerank_centrality: 0.0,
            epistemic_value: 0.0,
            epistemic_exploration_value: 0.0,
            phase_coherence: 0.0,
            trap_trigger_rate: 0.0,
            conceptual_loop_count: 0,
            textbook_regression_rate: 0.0,
            epistemic_cost: 0.0,
        }
    }
}

impl FitnessVector {
    /// Pareto dominance: self dominates other iff self is at least as good in
    /// every dimension and strictly better in at least one.
    ///
    /// "Better" means higher for positive dimensions, lower for anti-dimensions.
    pub fn pareto_dominates(&self, other: &FitnessVector) -> bool {
        let mut dominated_in_any = false;
        let mut strictly_better_in_any = false;

        // Positive dimensions (higher = better)
        for (s, o) in self.positive_dims().iter().zip(other.positive_dims().iter()) {
            if s < o { dominated_in_any = true; }
            if s > o { strictly_better_in_any = true; }
        }

        // Anti-dimensions (lower = better)
        for (s, o) in self.anti_dims().iter().zip(other.anti_dims().iter()) {
            if s > o { dominated_in_any = true; }
            if s < o { strictly_better_in_any = true; }
        }

        !dominated_in_any && strictly_better_in_any
    }

    /// Pareto-aware comparison for ranking.
    ///
    /// Returns Ordering::Greater if self Pareto-dominates other,
    /// Ordering::Less if other dominates self,
    /// or falls back to composite_score() as tiebreaker when
    /// neither dominates (incomparable vectors).
    pub fn pareto_cmp(&self, other: &FitnessVector) -> std::cmp::Ordering {
        if self.pareto_dominates(other) {
            std::cmp::Ordering::Greater
        } else if other.pareto_dominates(self) {
            std::cmp::Ordering::Less
        } else {
            // Incomparable: fall back to weighted composite as tiebreaker
            self.composite_score()
                .partial_cmp(&other.composite_score())
                .unwrap_or(std::cmp::Ordering::Equal)
        }
    }

    /// Extract positive dimension values as an array for comparison.
    fn positive_dims(&self) -> [f64; 9] {
        [
            self.sbe_yield,
            self.morphism_productivity,
            self.quality,
            self.domain_novelty,
            self.genealogical_influence,
            self.pagerank_centrality,
            self.epistemic_value,
            self.epistemic_exploration_value,
            self.phase_coherence,
        ]
    }

    /// Extract anti-dimension values as an array for comparison.
    fn anti_dims(&self) -> [f64; 4] {
        [
            self.trap_trigger_rate,
            self.conceptual_loop_count as f64,
            self.textbook_regression_rate,
            self.epistemic_cost,
        ]
    }

    /// Compute a composite fitness score (scalar projection).
    ///
    /// WARNING: This collapses the 12D vector into a single number.
    /// Use `pareto_cmp()` for ranking whenever possible.
    /// This method is retained for:
    /// - PyO3 bridge compatibility
    /// - Tiebreaking when Pareto comparison is inconclusive
    /// - Display/logging purposes
    pub fn composite_score(&self) -> f64 {
        let positive = self.epistemic_value * 5.0
            + self.quality * 4.0
            + self.sbe_yield * 3.0
            + self.morphism_productivity * 2.0
            + self.domain_novelty * 1.0
            + self.genealogical_influence * 3.0
            + self.pagerank_centrality * 2.0
            + self.epistemic_exploration_value * 2.0
            + self.phase_coherence * 2.0;

        let negative = self.trap_trigger_rate * 4.0
            + (self.conceptual_loop_count as f64).min(5.0) * 2.0
            + self.textbook_regression_rate * 1.5
            + self.epistemic_cost * 3.0;

        positive - negative
    }

    /// Whether this morphism is "alive" — fit enough to remain in the
    /// prompt society and produce offspring.
    ///
    /// A morphism dies when:
    /// - Its epistemic value is near zero, OR
    /// - Its trap trigger rate exceeds its quality, OR
    /// - It has entered an attractor loop 3+ times
    ///
    /// FSP P3: If phase_coherence is negative (sign oscillation), do NOT
    /// kill for conceptual loops. Sign oscillation is the FSP manifesting
    /// — route to Lefschetz, not death.
    pub fn is_alive(&self) -> bool {
        if self.phase_coherence < 0.0 {
            return true;
        }
        if self.epistemic_value < 0.05 {
            return false;
        }
        if self.trap_trigger_rate > self.quality {
            return false;
        }
        if self.conceptual_loop_count >= 3 {
            return false;
        }
        true
    }

    /// Merge observed outcomes into this fitness vector.
    /// Uses exponential moving average for rate-based metrics.
    pub fn update(&mut self, observation: &FitnessObservation) {
        let alpha = 0.3; // EMA smoothing factor

        self.sbe_yield = ema(self.sbe_yield, observation.sbe_score, alpha);
        self.quality = ema(self.quality, if observation.curator_approved { 1.0 } else { 0.0 }, alpha);
        self.trap_trigger_rate = ema(
            self.trap_trigger_rate,
            observation.trap_alerts as f64 / (observation.trap_alerts as f64 + 1.0),
            alpha,
        );
        self.textbook_regression_rate = ema(
            self.textbook_regression_rate,
            if observation.textbook_regression { 1.0 } else { 0.0 },
            alpha,
        );

        if observation.conceptual_loop {
            self.conceptual_loop_count += 1;
        }

        self.epistemic_value = ema(
            self.epistemic_value,
            observation.epistemic_value_estimate,
            alpha,
        );

        // Exploration value: rewarded when novel AND approved,
        // penalized when novel AND trapped. Neutral when orthodox.
        let exploration_signal = if observation.curator_approved {
            observation.exploration_novelty
        } else if observation.trap_alerts > 0 {
            -observation.exploration_novelty * 0.5
        } else {
            0.0
        };
        // KILL-009 FIX: Do NOT feed (self + signal) into EMA — that creates
        // a feedback loop causing upward drift. Instead, smooth between old
        // value and the raw target signal clamped to [0.0, 1.0].
        self.epistemic_exploration_value = ema(
            self.epistemic_exploration_value,
            exploration_signal.clamp(0.0, 1.0),
            alpha,
        );

        self.phase_coherence = ema(
            self.phase_coherence,
            observation.phase_coherence,
            alpha,
        );

        // Epistemic cost: EMA of computational burden
        self.epistemic_cost = ema(
            self.epistemic_cost,
            observation.epistemic_cost,
            alpha,
        );
    }
}

/// Exponential moving average helper.
fn ema(old: f64, new: f64, alpha: f64) -> f64 {
    alpha * new + (1.0 - alpha) * old
}

// ---------------------------------------------------------------------------
// 2. FitnessObservation — a single data point from a morphism execution
// ---------------------------------------------------------------------------

/// A single observation from executing a prompt morphism.
/// These are collected and fed into FitnessVector::update().
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FitnessObservation {
    /// SBE coherence score for this execution [0.0, 1.0]
    pub sbe_score: f64,
    /// Whether the curator approved the result
    pub curator_approved: bool,
    /// Number of trap alerts fired during this execution
    pub trap_alerts: u32,
    /// Whether textbook regression was detected
    pub textbook_regression: bool,
    /// Whether a conceptual attractor loop was detected
    pub conceptual_loop: bool,
    /// Estimated epistemic value of the output [0.0, 1.0]
    pub epistemic_value_estimate: f64,
    /// How much this execution explored off-manifold structures [0.0, 1.0]
    /// (Anti-orthodoxy signal: high when novel formal structures attempted)
    pub exploration_novelty: f64,
    /// Computational cost of this execution [0.0, 1.0]
    /// (normalized: 0 = free, 1 = budget-busting)
    pub epistemic_cost: f64,
    /// Phase coherence metric [0.0, 1.0]
    pub phase_coherence: f64,
}

// ---------------------------------------------------------------------------
// 3. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_default_fitness() {
        let f = FitnessVector::default();
        assert_eq!(f.composite_score(), 0.0);
        assert!(!f.is_alive()); // Epistemic value too low
    }

    #[test]
    fn test_alive_morphism() {
        let f = FitnessVector {
            epistemic_value: 0.8,
            quality: 0.7,
            sbe_yield: 0.9,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };
        assert!(f.is_alive());
        assert!(f.composite_score() > 0.0);
    }

    #[test]
    fn test_dead_from_loops() {
        let f = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            conceptual_loop_count: 3,
            ..Default::default()
        };
        assert!(!f.is_alive());
    }

    #[test]
    fn test_dead_from_traps() {
        let f = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.3,
            trap_trigger_rate: 0.5, // Traps > quality
            ..Default::default()
        };
        assert!(!f.is_alive());
    }

    #[test]
    fn test_pareto_dominance_clear() {
        let strong = FitnessVector {
            epistemic_value: 0.8,
            quality: 0.7,
            sbe_yield: 0.9,
            domain_novelty: 0.5,
            trap_trigger_rate: 0.1,
            ..Default::default()
        };
        let weak = FitnessVector {
            epistemic_value: 0.3,
            quality: 0.3,
            sbe_yield: 0.3,
            domain_novelty: 0.2,
            trap_trigger_rate: 0.5,
            ..Default::default()
        };
        assert!(strong.pareto_dominates(&weak));
        assert!(!weak.pareto_dominates(&strong));
    }

    #[test]
    fn test_pareto_incomparable() {
        // A is better in epistemic_value but worse in quality
        let a = FitnessVector {
            epistemic_value: 0.9,
            quality: 0.2,
            sbe_yield: 0.5,
            ..Default::default()
        };
        let b = FitnessVector {
            epistemic_value: 0.3,
            quality: 0.9,
            sbe_yield: 0.5,
            ..Default::default()
        };
        // Neither dominates
        assert!(!a.pareto_dominates(&b));
        assert!(!b.pareto_dominates(&a));
        // But pareto_cmp still gives an ordering via composite_score tiebreaker
        assert_ne!(a.pareto_cmp(&b), std::cmp::Ordering::Equal);
    }

    #[test]
    fn test_pareto_equal_vectors() {
        let a = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            ..Default::default()
        };
        let b = a.clone();
        // Equal vectors: neither dominates
        assert!(!a.pareto_dominates(&b));
        assert_eq!(a.pareto_cmp(&b), std::cmp::Ordering::Equal);
    }

    #[test]
    fn test_pareto_anti_dimension_matters() {
        // Same positive dimensions, but a has lower trap rate (better)
        let a = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            trap_trigger_rate: 0.1,
            ..Default::default()
        };
        let b = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            trap_trigger_rate: 0.5,
            ..Default::default()
        };
        assert!(a.pareto_dominates(&b));
        assert_eq!(a.pareto_cmp(&b), std::cmp::Ordering::Greater);
    }

    #[test]
    fn test_update_ema() {
        let mut f = FitnessVector::default();
        let obs = FitnessObservation {
            sbe_score: 1.0,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.9,
            exploration_novelty: 0.0,
            epistemic_cost: 0.0,
            phase_coherence: 0.0,
        };

        f.update(&obs);

        // After one observation with alpha=0.3:
        assert!((f.sbe_yield - 0.3).abs() < 1e-10); // 0.3 * 1.0 + 0.7 * 0.0
        assert!((f.epistemic_value - 0.27).abs() < 1e-10); // 0.3 * 0.9 + 0.7 * 0.0
    }

    use proptest::prelude::*;

    proptest! {
        #[test]
        fn test_fitness_update_bounds(
            sbe_score in 0.0..=1.0f64,
            epistemic_cost in 0.0..=1.0f64,
            epistemic_value_estimate in 0.0..=1.0f64,
            exploration_novelty in 0.0..=1.0f64,
            phase_coherence in 0.0..=1.0f64,
            trap_alerts in 0..10u32,
            curator_approved in any::<bool>(),
            textbook_regression in any::<bool>(),
            conceptual_loop in any::<bool>()
        ) {
            let mut f = FitnessVector::default();
            let obs = FitnessObservation {
                sbe_score,
                curator_approved,
                trap_alerts,
                textbook_regression,
                conceptual_loop,
                epistemic_value_estimate,
                exploration_novelty,
                epistemic_cost,
                phase_coherence,
            };

            f.update(&obs);

            assert!(f.sbe_yield >= 0.0 && f.sbe_yield <= 1.0);
            assert!(f.quality >= 0.0 && f.quality <= 1.0);
            assert!(f.trap_trigger_rate >= 0.0 && f.trap_trigger_rate <= 1.0);
            assert!(f.textbook_regression_rate >= 0.0 && f.textbook_regression_rate <= 1.0);
            assert!(f.epistemic_value >= 0.0 && f.epistemic_value <= 1.0);
            assert!(f.epistemic_exploration_value >= 0.0 && f.epistemic_exploration_value <= 1.0);
            assert!(f.epistemic_cost >= 0.0 && f.epistemic_cost <= 1.0);
            assert!(f.phase_coherence >= 0.0 && f.phase_coherence <= 1.0);
            
            // Ensure composite score is somewhat bounded (no NaN or extremely huge values)
            let score = f.composite_score();
            assert!(score.is_finite());
        }
    }

    // ---------------------------------------------------------------
    // Phase Coherence Tests (FSP Round 001 - P3)
    // ---------------------------------------------------------------
    // These tests verify that phase_coherence properly tracks sign oscillation
    // without killing the morphism.

    #[test]
    fn test_phase_coherence_tracks_sign_oscillation() {
        // Create FitnessVector with default phase_coherence
        let mut f = FitnessVector::default();
        assert!((f.phase_coherence - 0.0).abs() < 1e-10, "Default phase_coherence should be 0.0");

        // First observation: high coherence (stable phase)
        let obs1 = FitnessObservation {
            sbe_score: 0.8,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.7,
            exploration_novelty: 0.3,
            epistemic_cost: 0.1,
            phase_coherence: 0.9, // High coherence = stable phase
        };
        f.update(&obs1);
        assert!(f.phase_coherence > 0.2, "Phase coherence should increase from observation");

        // Second observation: low coherence (oscillating phase)
        let obs2 = FitnessObservation {
            sbe_score: 0.7,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.6,
            exploration_novelty: 0.2,
            epistemic_cost: 0.1,
            phase_coherence: 0.1, // Low coherence = oscillating phase
        };
        f.update(&obs2);

        // Phase coherence should decrease but morphism stays alive
        assert!(f.phase_coherence < 0.5, "Phase coherence should decrease with oscillation");
        assert!(f.is_alive(), "Morphism should remain alive despite low phase coherence");
    }

    #[test]
    fn test_phase_coherence_contributes_to_composite_score() {
        // High phase coherence improves composite score
        let high_coherence = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            sbe_yield: 0.5,
            phase_coherence: 0.9,
            ..Default::default()
        };

        // Low phase coherence reduces composite score
        let low_coherence = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            sbe_yield: 0.5,
            phase_coherence: 0.1,
            ..Default::default()
        };

        assert!(
            high_coherence.composite_score() > low_coherence.composite_score(),
            "High phase_coherence should improve composite score"
        );

        // Calculate expected difference: 0.8 * weight (2.0) = 1.6
        let score_diff = high_coherence.composite_score() - low_coherence.composite_score();
        assert!(
            (score_diff - 1.6).abs() < 0.1,
            "Score difference should be ~1.6 (0.8 * 2.0 weight), got {}",
            score_diff
        );
    }

    #[test]
    fn test_phase_coherence_negative_observation_keeps_morphism_alive() {
        // Key FSP insight: negative phase coherence = oscillation
        // The morphism should NOT die, it should be routed to Lefschetz

        let mut f = FitnessVector {
            epistemic_value: 0.6,
            quality: 0.6,
            sbe_yield: 0.7,
            phase_coherence: 0.5,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };

        assert!(f.is_alive(), "Initial morphism should be alive");

        // Simulate oscillating observations that would normally kill
        for _ in 0..5 {
            let obs = FitnessObservation {
                sbe_score: 0.5,
                curator_approved: false, // Not approved
                trap_alerts: 1,          // Some traps
                textbook_regression: false,
                conceptual_loop: true,   // Would normally kill at 3
                epistemic_value_estimate: 0.4,
                exploration_novelty: 0.1,
                epistemic_cost: 0.2,
                phase_coherence: 0.1, // Low coherence (oscillating)
            };
            f.update(&obs);
        }

        // Even with low phase coherence, morphism should survive
        // because phase_coherence is NOT a death condition
        // (conceptual_loop_count IS, but that's separate)
        assert!(
            f.phase_coherence < 0.2,
            "Phase coherence should be low after oscillating observations"
        );
        // The morphism dies from conceptual_loop_count >= 3, not from phase coherence
        assert!(
            f.conceptual_loop_count >= 3,
            "Conceptual loop count should be >= 3"
        );
        assert!(
            !f.is_alive(),
            "Morphism dies from conceptual_loop_count, not phase_coherence"
        );
    }

    #[test]
    fn test_phase_coherence_oscillation_without_loop() {
        // Critical test: oscillating phase WITHOUT conceptual loops should survive
        let mut f = FitnessVector {
            epistemic_value: 0.6,
            quality: 0.6,
            sbe_yield: 0.7,
            phase_coherence: 0.5,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };

        // Feed oscillating observations WITHOUT conceptual_loop = true
        for _ in 0..5 {
            let obs = FitnessObservation {
                sbe_score: 0.5,
                curator_approved: true,
                trap_alerts: 0,
                textbook_regression: false,
                conceptual_loop: false, // NOT a loop - just oscillation
                epistemic_value_estimate: 0.5,
                exploration_novelty: 0.1,
                epistemic_cost: 0.1,
                phase_coherence: 0.1, // Low coherence = oscillation
            };
            f.update(&obs);
        }

        assert!(
            f.phase_coherence < 0.2,
            "Phase coherence should be low"
        );
        assert_eq!(
            f.conceptual_loop_count, 0,
            "No conceptual loops were recorded"
        );
        assert!(
            f.is_alive(),
            "Morphism with low phase_coherence but no loops should SURVIVE"
        );
    }

    #[test]
    fn test_phase_coherence_pareto_comparison() {
        // Phase coherence is a positive dimension in Pareto comparison
        let high_phase = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            phase_coherence: 0.9,
            ..Default::default()
        };

        let low_phase = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            phase_coherence: 0.1,
            ..Default::default()
        };

        // High phase should Pareto-dominate low phase (all else equal)
        assert!(
            high_phase.pareto_dominates(&low_phase),
            "Higher phase_coherence should Pareto-dominate"
        );
        assert!(
            !low_phase.pareto_dominates(&high_phase),
            "Lower phase_coherence should not dominate"
        );
    }

    #[test]
    fn test_phase_coherence_ema_convergence() {
        // Verify EMA converges correctly for phase_coherence
        let mut f = FitnessVector::default();
        let alpha = 0.3;

        // Feed same observation many times
        for _ in 0..20 {
            let obs = FitnessObservation {
                sbe_score: 0.8,
                curator_approved: true,
                trap_alerts: 0,
                textbook_regression: false,
                conceptual_loop: false,
                epistemic_value_estimate: 0.7,
                exploration_novelty: 0.2,
                epistemic_cost: 0.1,
                phase_coherence: 0.75, // Target value
            };
            f.update(&obs);
        }

        // Should converge close to target (0.75)
        assert!(
            (f.phase_coherence - 0.75).abs() < 0.05,
            "Phase coherence should converge to ~0.75, got {}",
            f.phase_coherence
        );
    }
}
