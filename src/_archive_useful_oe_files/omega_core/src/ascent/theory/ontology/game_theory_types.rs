//! # Game Theory Types — Ontology Layer
//!
//! This module consolidates Nash equilibrium and related game-theoretic types
//! used across the Ascent Tower. Each variant is optimized for a specific
//! game structure (2-player, 2x2 binary, n-player).
//!
//! ## Variant Summary
//!
//! | Type | Players | Strategy Rep | Use Case |
//! |------|---------|--------------|----------|
//! | `NashEquilibrium` | 2 | Vec-based MixedStrategy | Sheaf-theoretic games |
//! | `BinaryNashEquilibrium` | 2 | [f64; 2] arrays | 2x2 matrix games |
//! | `NPlayerNashEquilibrium` | n | Vec<MixedStrategy> | General n-player games |
//!
//! ## Source Lambdas
//!
//! - `NashEquilibrium`: Originally in `l033/game_theoretic_sheaves.rs`
//! - `BinaryNashEquilibrium`: Originally `NashEquilibrium` in `l040/vol_iv_t2_logic_computation/game_theory.rs`
//! - `NPlayerNashEquilibrium`: Originally `NashEquilibrium` in `l250/game_semantics.rs`

use serde::{Deserialize, Serialize};

// ============================================================================
// 1. MixedStrategy — Common Type for Variable-Size Strategies
// ============================================================================

/// A mixed strategy represented as a probability distribution over actions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MixedStrategy {
    /// Probability of each pure strategy.
    pub probabilities: Vec<f64>,
}

impl MixedStrategy {
    /// Create a pure strategy (all weight on one action).
    pub fn pure(n_strategies: usize, action: usize) -> Self {
        let mut probs = vec![0.0; n_strategies];
        if action < n_strategies {
            probs[action] = 1.0;
        }
        Self {
            probabilities: probs,
        }
    }

    /// Create a uniform random strategy.
    pub fn uniform(n_strategies: usize) -> Self {
        let p = if n_strategies > 0 {
            1.0 / n_strategies as f64
        } else {
            0.0
        };
        Self {
            probabilities: vec![p; n_strategies],
        }
    }

    /// Check if this is a pure strategy.
    pub fn is_pure(&self) -> bool {
        self.probabilities.iter().filter(|&&p| p > 0.5).count() == 1
    }
}

// ============================================================================
// 2. NashEquilibrium — 2-Player Sheaf-Theoretic Games
// ============================================================================

/// Nash equilibrium for 2-player games with sheaf-theoretic structure.
///
/// Uses Vec-based MixedStrategy for arbitrary action spaces.
/// Tracks convergence iterations for iterative algorithms.
///
/// Originally in `l033/game_theoretic_sheaves.rs`.
#[derive(Debug, Clone)]
pub struct NashEquilibrium {
    /// Equilibrium strategy for player 1.
    pub strategy1: MixedStrategy,
    /// Equilibrium strategy for player 2.
    pub strategy2: MixedStrategy,
    /// Expected payoff for player 1 at equilibrium.
    pub payoff1: f64,
    /// Expected payoff for player 2 at equilibrium.
    pub payoff2: f64,
    /// True if equilibrium is pure (both players use pure strategies).
    pub is_pure: bool,
    /// Number of iterations to converge.
    pub iterations: usize,
}

// ============================================================================
// 3. BinaryNashEquilibrium — 2x2 Matrix Games
// ============================================================================

/// Nash equilibrium for 2x2 matrix games (binary action space).
///
/// Uses fixed-size arrays for efficient representation of the most common
/// game structure in textbook examples (Prisoner's Dilemma, Hawk-Dove, etc.).
///
/// Originally `NashEquilibrium` in `l040/vol_iv_t2_logic_computation/game_theory.rs`.
#[derive(Debug, Clone)]
pub struct BinaryNashEquilibrium {
    /// Player 1's strategy: probability of each action [p(A1), p(A2)].
    pub p1_strategy: [f64; 2],
    /// Player 2's strategy: probability of each action [p(B1), p(B2)].
    pub p2_strategy: [f64; 2],
    /// True if both players use pure strategies.
    pub is_pure: bool,
    /// Expected payoff for player 1.
    pub p1_payoff: f64,
    /// Expected payoff for player 2.
    pub p2_payoff: f64,
}

// ============================================================================
// 4. NPlayerNashEquilibrium — General N-Player Games
// ============================================================================

/// Nash equilibrium for general n-player games.
///
/// Supports arbitrary numbers of players with variable action spaces.
/// Used in game semantics and computational game theory.
///
/// Originally `NashEquilibrium` in `l250/game_semantics.rs`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NPlayerNashEquilibrium {
    /// Strategy profile: one MixedStrategy per player.
    pub strategies: Vec<MixedStrategy>,
    /// Expected payoff for each player at equilibrium.
    pub payoffs: Vec<f64>,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixed_strategy_pure() {
        let s = MixedStrategy::pure(3, 1);
        assert_eq!(s.probabilities, vec![0.0, 1.0, 0.0]);
        assert!(s.is_pure());
    }

    #[test]
    fn test_mixed_strategy_uniform() {
        let s = MixedStrategy::uniform(4);
        assert_eq!(s.probabilities.len(), 4);
        for &p in &s.probabilities {
            assert!((p - 0.25).abs() < 1e-10);
        }
        assert!(!s.is_pure());
    }

    #[test]
    fn test_nash_equilibrium_construction() {
        let eq = NashEquilibrium {
            strategy1: MixedStrategy::pure(2, 0),
            strategy2: MixedStrategy::pure(2, 1),
            payoff1: 3.0,
            payoff2: 2.0,
            is_pure: true,
            iterations: 10,
        };
        assert!(eq.is_pure);
    }

    #[test]
    fn test_binary_nash_equilibrium() {
        let eq = BinaryNashEquilibrium {
            p1_strategy: [0.5, 0.5],
            p2_strategy: [0.5, 0.5],
            is_pure: false,
            p1_payoff: 1.5,
            p2_payoff: 1.5,
        };
        assert!(!eq.is_pure);
    }

    #[test]
    fn test_n_player_nash_equilibrium() {
        let eq = NPlayerNashEquilibrium {
            strategies: vec![
                MixedStrategy::uniform(2),
                MixedStrategy::uniform(2),
                MixedStrategy::uniform(3),
            ],
            payoffs: vec![1.0, 2.0, 1.5],
        };
        assert_eq!(eq.strategies.len(), 3);
        assert_eq!(eq.payoffs.len(), 3);
    }
}
