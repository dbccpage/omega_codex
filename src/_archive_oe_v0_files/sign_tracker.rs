//! --- yaml
//! title: sign_tracker
//! file_name: sign_tracker.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/sign_tracker.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # SignTracker — Zero-Cost Sign Accumulation
//!
//! The fermion sign problem requires tracking accumulated signs through
//! chains of morphism compositions. This module provides:
//!
//! 1. **Compile-time tracking** via phantom type parameters (zero runtime cost)
//! 2. **Runtime tracking** via `SignAccumulator` for dynamic pipelines
//! 3. **EpistemicTrace integration** via `SignTraceData` for forensics
//!
//! Signs in fermionic systems follow Z₂ algebra — we track a single bit
//! that XORs through composition.

use serde::{Serialize, Deserialize};

use super::grassmann::Parity;

// ---------------------------------------------------------------------------
// 1. Type-level sign (compile-time)
// ---------------------------------------------------------------------------

/// Type-level positive sign (+1).
pub struct Pos;

/// Type-level negative sign (-1).
pub struct Neg;

/// Sign composition at the type level.
pub trait SignCompose<Rhs> {
    type Output;
}

impl SignCompose<Pos> for Pos { type Output = Pos; }
impl SignCompose<Neg> for Pos { type Output = Neg; }
impl SignCompose<Pos> for Neg { type Output = Neg; }
impl SignCompose<Neg> for Neg { type Output = Pos; }

/// Convert a type-level sign to a runtime value.
pub trait SignValue {
    fn value() -> i8;
}

impl SignValue for Pos { fn value() -> i8 { 1 } }
impl SignValue for Neg { fn value() -> i8 { -1 } }

// ---------------------------------------------------------------------------
// 2. SignAccumulator — runtime tracking for dynamic chains
// ---------------------------------------------------------------------------

/// Accumulates signs through a dynamic chain of fermionic operations.
///
/// Used when the composition structure isn't known at compile time
/// (e.g., runtime-constructed pipelines, Monte Carlo sampling).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SignAccumulator {
    /// Current accumulated sign (Z2 ring element).
    sign: Parity,
    /// Number of odd-parity factors incorporated.
    odd_count: u32,
    /// Number of sign flips from Koszul swaps.
    swap_flips: u32,
}

impl SignAccumulator {
    pub fn new() -> Self {
        Self { sign: Parity::Even, odd_count: 0, swap_flips: 0 }
    }

    /// Incorporate a factor with the given parity.
    pub fn multiply(&mut self, parity: Parity) {
        if parity == Parity::Odd {
            self.odd_count += 1;
        }
    }

    /// Record a swap between two elements with given parities.
    /// Koszul sign rule: swapping two odd elements introduces a minus sign.
    pub fn record_swap(&mut self, p1: Parity, p2: Parity) {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            self.sign = self.sign.flip();
            self.swap_flips += 1;
        }
    }

    /// Explicit sign flip.
    pub fn flip(&mut self) {
        self.sign = self.sign.flip();
    }

    /// Current accumulated sign.
    pub fn current_sign(&self) -> Parity {
        self.sign
    }

    /// Current parity from odd_count.
    pub fn current_parity(&self) -> Parity {
        Parity::from_count(self.odd_count as usize)
    }

    /// Compose two accumulators.
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            odd_count: self.odd_count + other.odd_count,
            swap_flips: self.swap_flips + other.swap_flips,
        }
    }

    /// Total swap flips recorded.
    pub fn swap_flips(&self) -> u32 {
        self.swap_flips
    }

    /// Reset for a new computation.
    pub fn reset(&mut self) {
        self.sign = Parity::Even;
        self.odd_count = 0;
        self.swap_flips = 0;
    }
}

impl Default for SignAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 3. SignTraceData — integration with EpistemicTrace
// ---------------------------------------------------------------------------

/// Sign tracking metadata suitable for embedding in `EpistemicTrace`.
///
/// Enables detection of sign cancellation patterns (analogous to
/// `ConceptualAttractorLoop` in the epistemic sieve).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTraceData {
    /// Final accumulated sign.
    pub accumulated_sign: Parity,
    /// Number of odd-parity morphisms in the composition chain.
    pub odd_morphism_count: u32,
    /// Number of Koszul sign flips.
    pub koszul_flips: u32,
    /// Per-round sign snapshots.
    pub round_signs: Vec<SignSnapshot>,
}

/// Snapshot of sign state at a particular computation step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignSnapshot {
    pub step: u32,
    pub sign: Parity,
    pub parity: Parity,
    pub cause: String,
}

impl SignTraceData {
    pub fn from_accumulator(acc: &SignAccumulator, rounds: Vec<SignSnapshot>) -> Self {
        Self {
            accumulated_sign: acc.current_sign(),
            odd_morphism_count: acc.odd_count,
            koszul_flips: acc.swap_flips(),
            round_signs: rounds,
        }
    }

    /// Detect sign cancellation patterns.
    ///
    /// High alternation rate (signs flipping back and forth) indicates
    /// the kind of near-cancellation that makes the sign problem hard.
    pub fn cancellation_severity(&self) -> f64 {
        if self.round_signs.len() < 2 {
            return 0.0;
        }

        let alternations: usize = self.round_signs.windows(2)
            .filter(|w| w[0].sign != w[1].sign)
            .count();

        alternations as f64 / (self.round_signs.len() - 1) as f64
    }

    /// Is the cancellation pattern severe enough to flag?
    pub fn has_cancellation_pattern(&self) -> bool {
        self.cancellation_severity() > 0.6
    }
}

// ---------------------------------------------------------------------------
// 4. SignCancellationSignature — for EpistemicTrace integration
// ---------------------------------------------------------------------------

/// Classification of detected sign cancellation patterns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignCancellationPattern {
    /// High-frequency alternation (+,-,+,-,...).
    HighFrequencyOscillation,
    /// Near-exact cancellation of large terms.
    LargeTermCancellation,
    /// Topological obstruction (from cohomology).
    TopologicalObstruction,
    /// Koszul sign accumulation from operator ordering.
    KoszulAccumulation,
    /// No pattern detected.
    None,
}

/// Signature of a detected sign cancellation pattern.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignCancellationSignature {
    pub pattern: SignCancellationPattern,
    pub severity: f64,
    pub affected_steps: Vec<u32>,
}

impl SignCancellationSignature {
    /// Suggest a mitigation strategy based on the detected pattern.
    pub fn suggest_mitigation(&self) -> &'static str {
        match self.pattern {
            SignCancellationPattern::KoszulAccumulation =>
                "Try reordering operators to minimize swaps",
            SignCancellationPattern::HighFrequencyOscillation =>
                "Consider meron cluster algorithm or sign decomposition",
            SignCancellationPattern::LargeTermCancellation =>
                "Try complex-weight formulation or Lefschetz thimbles",
            SignCancellationPattern::TopologicalObstruction =>
                "Factorize into sign-free subproblems via Mayer-Vietoris",
            SignCancellationPattern::None =>
                "No mitigation needed",
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_accumulator_basic() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_koszul_sign_rule() {
        let mut acc = SignAccumulator::new();

        // Swapping two odd (fermionic) elements → sign flip.
        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        // Swapping even × odd → no flip.
        acc.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        // Another odd × odd swap → back to positive.
        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_accumulator_compose() {
        let mut a = SignAccumulator::new();
        a.flip();

        let mut b = SignAccumulator::new();
        b.flip();

        let c = a.compose(&b);
        assert_eq!(c.current_sign(), Parity::Even); // Odd × Odd = Even
    }

    #[test]
    fn test_cancellation_detection() {
        let trace = SignTraceData {
            accumulated_sign: Parity::Even,
            odd_morphism_count: 4,
            koszul_flips: 4,
            round_signs: vec![
                SignSnapshot { step: 0, sign: Parity::Even, parity: Parity::Even, cause: "init".into() },
                SignSnapshot { step: 1, sign: Parity::Odd, parity: Parity::Odd, cause: "swap".into() },
                SignSnapshot { step: 2, sign: Parity::Even, parity: Parity::Even, cause: "swap".into() },
                SignSnapshot { step: 3, sign: Parity::Odd, parity: Parity::Odd, cause: "swap".into() },
                SignSnapshot { step: 4, sign: Parity::Even, parity: Parity::Even, cause: "swap".into() },
            ],
        };

        assert!(trace.has_cancellation_pattern());
        assert!(trace.cancellation_severity() > 0.9);
    }
}
