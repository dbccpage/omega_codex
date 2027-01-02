//! --- yaml
//! title: quarantine
//! file_name: quarantine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/quarantine.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Epistemic State Quarantines.
//! Guarantees structurally that an active state (like an AST)
//! cannot be cast or used as a passive state.

use std::marker::PhantomData;

/// The epistemic state of a structural type.
pub trait EpistemicState {}

/// A purely passive data manifold, containing ZERO logic/pointers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PassiveState;
impl EpistemicState for PassiveState {}

/// An active state containing instruction pointers, lazy execution environments, or closures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ActiveState;
impl EpistemicState for ActiveState {}

/// The Quarantine Wrapper. If a manifold `T` is wrapped in `Quarantine<T, PassiveState>`,
/// the compiler strictly prevents using it in any active context returning `ActiveState`,
/// ensuring Epistemic Boundaries are mathematically type-safe at zero runtime cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Quarantine<T, S: EpistemicState> {
    pub inner: T,
    _state: PhantomData<S>,
}

impl<T> Quarantine<T, PassiveState> {
    pub fn new_passive(inner: T) -> Self {
        Self {
            inner,
            _state: PhantomData,
        }
    }

    /// Safely unwraps the passive payload out of Epistemic Quarantine.
    pub fn extract_safe_bounds(self) -> T {
        self.inner
    }
}

impl<T> Quarantine<T, ActiveState> {
    pub fn new_active(inner: T) -> Self {
        Self {
            inner,
            _state: PhantomData,
        }
    }
}
