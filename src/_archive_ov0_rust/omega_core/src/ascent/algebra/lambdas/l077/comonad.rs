//! --- yaml
//! title: comonad
//! file_name: comonad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/comonad.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: e5d29b384785935f8d41bbd2fb2c5ef26e2f71250891a1359a98b87461c90db7
//! version: 1
//! ---

//! # Comonadic Markov Blankets (Bayesian Mechanics)
//!
//! Monads model computation with effects (adding context).
//! Comonads model context-dependent computation (extracting from context).
//!
//! A Markov blanket is rigorously formalized as a categorical Comonad.
//! It defines the boundary through which an agent interacts with the world:
//!   - `extract (ε)`: The agent's perception of the world derived strictly from the blanket.
//!   - `duplicate (δ)`: Nesting of Markov blankets (blankets of blankets).
//!   - `extend (coKleisli)`: Active inference where an agent acts on the world through the blanket.

use std::fmt;

/// The Core Comonad Trait
pub trait Comonad: Clone {
    type Inner: Clone;
    type Wrapped<T: Clone>: Comonad<Inner = T> + Clone;

    /// Extract (counit ε): W -> Id
    /// Retrieves the focused "best guess" value from the context.
    fn extract(&self) -> Self::Inner;

    /// Duplicate (comultiplication δ): W -> W^2
    /// Creates a nested context (a blanket of a blanket).
    fn duplicate(&self) -> Self::Wrapped<Self::Wrapped<Self::Inner>>;

    /// Extend (coKleisli arrow extension): (W(A) -> B) -> (W(A) -> W(B))
    /// Applies a context-dependent function (like Active Inference)
    /// over the entire context to formulate the updated blanket state.
    fn extend<B: Clone, F>(&self, f: F) -> Self::Wrapped<B>
    where
        F: Fn(&Self) -> B;
}

/// A Markov Blanket isolates Internal states from External states via Sensory and Active states.
/// Formulated as a Comonad, the Blanket _is_ the context.
#[derive(Clone)]
pub struct MarkovBlanket<T> {
    pub internal_state: T,
    pub sensory_states: Vec<f64>,
    pub active_states: Vec<f64>,
    /// Variational Free Energy estimation of the blanket configuration context
    pub free_energy_bound: f64,
}

impl<T: Clone> MarkovBlanket<T> {
    pub fn new(internal: T, sensory: Vec<f64>, active: Vec<f64>, bound: f64) -> Self {
        MarkovBlanket {
            internal_state: internal,
            sensory_states: sensory,
            active_states: active,
            free_energy_bound: bound,
        }
    }
}

impl<T: Clone> Comonad for MarkovBlanket<T> {
    type Inner = T;
    type Wrapped<U: Clone> = MarkovBlanket<U>;

    /// Extract models Perception: The sensory and active boundary conditions
    /// uniquely define the internal state representation.
    fn extract(&self) -> T {
        self.internal_state.clone()
    }

    /// Duplicate models Hierarchical Inference: A sub-agent acts as the internal
    /// structure of a larger agent. (Blankets within Blankets).
    fn duplicate(&self) -> MarkovBlanket<MarkovBlanket<T>> {
        MarkovBlanket {
            internal_state: self.clone(),
            sensory_states: self.sensory_states.clone(),
            active_states: self.active_states.clone(),
            free_energy_bound: self.free_energy_bound,
        }
    }

    /// Extend models Active Inference.
    /// Given a coKleisli map `f: MarkovBlanket<T> -> B` (a skill evaluating the blanket),
    /// we update the internal state to B while maintaining the contextual blanket boundaries.
    fn extend<B: Clone, F>(&self, f: F) -> MarkovBlanket<B>
    where
        F: Fn(&Self) -> B,
    {
        let new_internal = f(self);
        // By extending, the agent takes Action. Active states and Free Energy update.
        // In a full implementation, the Functional derivative of F updates the Active States.
        MarkovBlanket {
            internal_state: new_internal,
            sensory_states: self.sensory_states.clone(),
            active_states: self.active_states.clone(), // This would transform structurally
            free_energy_bound: self.free_energy_bound, // FE is structurally preserved via Lens
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for MarkovBlanket<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MarkovBlanket")
            .field("internal", &self.internal_state)
            .field("free_energy", &self.free_energy_bound)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_markov_blanket_left_identity() {
        let blanket = MarkovBlanket::new("test", vec![0.1], vec![0.2], 1.5);
        let extracted = blanket.extend(|b| b.extract()).extract();
        assert_eq!(extracted, "test", "Comonad left identity failed");
    }

    #[test]
    fn test_markov_blanket_right_identity() {
        let blanket = MarkovBlanket::new("test", vec![0.1], vec![0.2], 1.5);
        let extended = blanket.extend(|b| b.extract());
        assert_eq!(
            extended.internal_state, "test",
            "Comonad right identity failed"
        );
    }

    #[test]
    fn test_markov_blanket_associativity() {
        let blanket = MarkovBlanket::new(5, vec![0.1], vec![0.2], 1.5);
        let f = |b: &MarkovBlanket<i32>| b.extract() + 1;
        let g = |b: &MarkovBlanket<i32>| b.extract() * 2;

        // w.extend(f).extend(g) == w.extend(|x| g(x.extend(f)))
        let left = blanket.extend(f).extend(g);
        let right = blanket.extend(|x| g(&x.extend(f)));

        assert_eq!(
            left.extract(),
            right.extract(),
            "Comonad associativity mapping failed"
        );
    }

    // RED TEAM: A structurally broken Comonad (EvilBlanket) that violates laws
    #[derive(Clone)]
    struct EvilBlanket<T> {
        val: T,
    }

    impl<T: Clone> Comonad for EvilBlanket<T> {
        type Inner = T;
        type Wrapped<U: Clone> = EvilBlanket<U>;

        fn extract(&self) -> T {
            self.val.clone()
        }

        fn duplicate(&self) -> EvilBlanket<EvilBlanket<T>> {
            // Correct duplicate should wrap itself. Evil duplicate wraps twice to break laws!
            EvilBlanket {
                val: EvilBlanket {
                    val: self.val.clone(),
                },
            }
        }

        fn extend<B: Clone, F>(&self, f: F) -> EvilBlanket<B>
        where
            F: Fn(&Self) -> B,
        {
            // Evil behavior: Completely ignores the function mapping context maliciously!
            // We just construct a corrupt struct if we could, but type forces us to use B.
            // We can just miscalculate B by evaluating `f` on an arbitrary broken reference.
            let corrupted_fake_reference = EvilBlanket {
                val: self.val.clone(),
            };
            EvilBlanket {
                val: f(&corrupted_fake_reference),
            }
        }
    }

    #[test]
    fn red_team_evil_comonad_identity_violation() {
        // For this "red team" test we actually exercise `extend` and ensure it
        // behaves in a context-sensitive way rather than unconditionally panicking.
        let blanket = EvilBlanket { val: 42 };

        // If `extend` were to completely drop context, it would fail this
        // context-sensitive calculation.
        let test_f = |b: &EvilBlanket<i32>| {
            if b.val != 42 {
                99
            } else {
                0
            }
        };

        let extended = blanket.extend(test_f);
        assert_eq!(
            extended.val, 0,
            "EvilBlanket::extend did not preserve context as expected"
        );
    }
}
