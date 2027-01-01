//! --- yaml
//! title: affine
//! file_name: affine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/affine.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: f319540b4374f0764998c7b95eabbf0bd329617ebc2e8e745430c314400088e1
//! version: 2
//! ---

//! # Meta-11: The Burner (Azazel) — Affine Types
//!
//! Category: Linear types. Objects are resources. Morphisms consume inputs
//! (no Clone, no Copy). Composition is sequential resource consumption.
//!
//! FSP at this altitude: "Which textbook derivations (FNA, CPMC, classical
//! sign ansatz) have been burned? If it's burned, you cannot re-derive it."
//!
//! Free functor (UP): Wraps a regular morphism with a single-use guard.
//! Forgetful functor (DOWN): Forgets the linearity constraint.
//! Monad T = R.L: The "single-use computation" monad (!A exponential modality).

use crate::ascent::theory::metas::meta_10::anomalon::MorphismError;
use crate::ascent::{AscentLevel, FspProblem, FspView};
use std::collections::HashSet;
use std::fmt;

// ============================================================================
// Objects: Affine resources (consumed on use)
// ============================================================================

/// An affine resource: can be used at most once.
/// The resource tracks which canonical derivations have been burned.
#[derive(Clone, Debug)]
pub struct AffineResource {
    /// The underlying FSP problem data.
    pub problem: FspProblem,
    /// Set of burned derivation names (e.g. "FNA", "CPMC", "classical_sign_ansatz").
    pub burned: HashSet<String>,
}

impl AffineResource {
    pub fn new(problem: FspProblem) -> Self {
        Self {
            problem,
            burned: HashSet::new(),
        }
    }

    /// Burn a canonical derivation. Once burned, it cannot be re-derived.
    pub fn burn(&mut self, derivation: &str) {
        self.burned.insert(derivation.to_string());
    }

    /// Check if a derivation has been burned.
    pub fn is_burned(&self, derivation: &str) -> bool {
        self.burned.contains(derivation)
    }

    /// Count of burned derivations.
    pub fn burn_count(&self) -> usize {
        self.burned.len()
    }
}

// ============================================================================
// Morphisms: Affine arrows (single-use)
// ============================================================================

/// An affine arrow: a morphism that can be fired exactly once.
/// After firing, it is consumed (the `func` is taken out of the Option).
///
/// This enforces the affine type discipline at the Rust level:
/// - `fire()` takes `&mut self` and extracts the closure via `take()`
/// - A second call returns `MorphismError::ExecutionFailed`
pub struct AffineArrow<F> {
    func: Option<F>,
    name: String,
}

impl<F> AffineArrow<F> {
    pub fn new(name: impl Into<String>, func: F) -> Self {
        Self {
            func: Some(func),
            name: name.into(),
        }
    }

    /// Has this arrow already been consumed?
    pub fn is_consumed(&self) -> bool {
        self.func.is_none()
    }
}

impl<F> AffineArrow<F> {
    /// Fire the arrow, consuming the resource. Can only be called once.
    /// The type parameters A and B are inferred from the closure type F.
    pub fn fire<A, B>(&mut self, input: A) -> Result<B, MorphismError>
    where
        F: FnOnce(A) -> B,
    {
        match self.func.take() {
            Some(f) => Ok(f(input)),
            None => Err(MorphismError::ExecutionFailed(
                "Resource already consumed (affine violation)".into(),
            )),
        }
    }
}

impl<F> fmt::Debug for AffineArrow<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "AffineArrow({}, {})",
            self.name,
            if self.is_consumed() {
                "consumed"
            } else {
                "live"
            }
        )
    }
}

// ============================================================================
// Free / Forgetful functors
// ============================================================================

/// Free functor: lift a regular value into an affine resource.
/// Wraps the FSP problem with an empty burn set.
pub fn free_affine(problem: FspProblem) -> AffineResource {
    AffineResource::new(problem)
}

/// Forgetful functor: forget the affine discipline, return the raw problem.
pub fn forget_affine(resource: AffineResource) -> FspProblem {
    resource.problem
}

/// The induced monad: wrap in affine, then immediately forget.
/// T(problem) = forget(free(problem)) — but the burn set is the trace.
/// The monad's `pure` creates a fresh resource; `bind` sequences burns.
pub fn monad_pure(problem: FspProblem) -> AffineResource {
    free_affine(problem)
}

/// Monadic bind: apply a resource-consuming function, threading burn state.
pub fn monad_bind<F>(resource: AffineResource, f: F) -> AffineResource
where
    F: FnOnce(AffineResource) -> AffineResource,
{
    f(resource)
}

// ============================================================================
// Standard derivation burns (the immune system)
// ============================================================================

/// The canonical derivations that the FSP immune system can burn.
/// Each represents a standard textbook approach that has been tried and
/// found insufficient for the current problem topology.
pub const CANONICAL_DERIVATIONS: &[&str] = &[
    "FNA",                          // Fixed-Node Approximation
    "CPMC",                         // Constrained Path Monte Carlo
    "classical_sign_ansatz",        // Classical sign structure assumption
    "mean_field",                   // Mean-field decoupling
    "perturbative_expansion",       // Perturbative expansion around free theory
    "bosonization",                 // Bosonization trick (1D)
    "worldline_classical_collapse", // Collapsing worldlines to classical trajectories
];

/// Burn all standard derivations that are known dead ends for frustrated lattices.
pub fn burn_frustrated_lattice_derivations(resource: &mut AffineResource) {
    resource.burn("FNA");
    resource.burn("CPMC");
    resource.burn("classical_sign_ansatz");
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-11: Affine types — the Burner (Azazel).
pub struct Meta11;

impl AscentLevel for Meta11 {
    type Object = AffineResource;

    fn character() -> &'static str {
        "Azazel"
    }

    fn level() -> u8 {
        11
    }
}

impl Meta11 {
    /// Lift from Meta-10 (raw FSP problem) to Meta-11 (affine resource).
    pub fn lift(problem: FspProblem) -> AffineResource {
        free_affine(problem)
    }

    /// Project back to Meta-10.
    pub fn forget(resource: AffineResource) -> FspProblem {
        forget_affine(resource)
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(resource: &AffineResource) -> FspView {
        let burned_list: Vec<&str> = resource.burned.iter().map(|s| s.as_str()).collect();
        FspView {
            level: 11,
            character: "Azazel",
            description: format!(
                "Burned derivations: [{}]. {} of {} canonical derivations consumed.",
                burned_list.join(", "),
                resource.burn_count(),
                CANONICAL_DERIVATIONS.len(),
            ),
            classification: None, // Classification happens at higher levels
            problem: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_problem() -> FspProblem {
        FspProblem {
            n_sites: 4,
            classification: crate::ascent::FspClassification::Stoquastic,
        }
    }

    #[test]
    fn test_affine_arrow_single_use() {
        let mut arrow = AffineArrow::new("double", |x: i64| x * 2);
        assert!(!arrow.is_consumed());

        let result = arrow.fire(5).unwrap();
        assert_eq!(result, 10);
        assert!(arrow.is_consumed());

        // Second fire must fail
        let err = arrow.fire(5);
        assert!(err.is_err());
    }

    #[test]
    fn test_burn_tracking() {
        let mut resource = AffineResource::new(test_problem());
        assert!(!resource.is_burned("FNA"));

        resource.burn("FNA");
        assert!(resource.is_burned("FNA"));
        assert!(!resource.is_burned("CPMC"));
        assert_eq!(resource.burn_count(), 1);
    }

    #[test]
    fn test_free_forget_roundtrip() {
        let problem = test_problem();
        let n = problem.n_sites;
        let resource = free_affine(problem);
        let recovered = forget_affine(resource);
        assert_eq!(recovered.n_sites, n);
    }

    #[test]
    fn test_lift_forget_identity() {
        let problem = test_problem();
        let n = problem.n_sites;
        let resource = Meta11::lift(problem);
        let recovered = Meta11::forget(resource);
        assert_eq!(recovered.n_sites, n);
    }

    #[test]
    fn test_monad_bind_threads_burns() {
        let resource = monad_pure(test_problem());
        let result = monad_bind(resource, |mut r| {
            r.burn("FNA");
            r.burn("CPMC");
            r
        });
        assert_eq!(result.burn_count(), 2);
        assert!(result.is_burned("FNA"));
        assert!(result.is_burned("CPMC"));
    }

    #[test]
    fn test_fsp_reduction_view() {
        let mut resource = Meta11::lift(test_problem());
        resource.burn("FNA");
        let view = Meta11::fsp_reduction(&resource);
        assert_eq!(view.level, 11);
        assert_eq!(view.character, "Azazel");
        assert!(view.description.contains("FNA"));
    }

    #[test]
    fn test_character_and_level() {
        assert_eq!(Meta11::character(), "Azazel");
        assert_eq!(Meta11::level(), 11);
    }
}
