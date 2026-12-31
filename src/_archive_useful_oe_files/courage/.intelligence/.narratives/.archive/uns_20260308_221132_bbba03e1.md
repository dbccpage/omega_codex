--- yaml
title: uns_20260308_221132_bbba03e1
file_name: uns_20260308_221132_bbba03e1.md
file_location: ~/anomalon_kernel\.intelligence\.narratives/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 4a0f57b1dd2878800bdcc2363a692d0ec1dfa4be922e79abf650e65b32f9d154
version: 1
---
# Universal Narrative — 2026-03-08 22:11:32 UTC

**Run ID:** `bbba03e1-a8b0-4766-89d9-172302f02c2c`  
**Timestamp:** 2026-03-08T22:11:32.455496+00:00  

---

## Act I: The Catalyst & Perception

### Original Prompt

```
Construct the formal object `Riemannian Geometry` in the context of the UROS Ascent Tower.
This lambda exists at Tier 3.

Ensure that:
1. It strictly adheres to Single Obstruction Theory.
2. The boundary condition operates correctly under the Cech coboundary norm.
3. The underlying Lie Algebra generator logic compiles properly within `omega_core/src/ascent/lambdas/l024.rs`.

Provide the complete Rust file without prose.
```

### Perceived Prompt (Rust `perceive()`)

| Metric | Value |
|--------|-------|
| Prompt Class | `PromptClass.Assertion` |
| Entropy | 0.6687 |
| Coherence | 0.9338 |
| Decidability | 0.3313 |
| Hostility | 0.0000 |
| Status | LIQUID |


### Forge SBE Density Matrix (Prompt Input)

| Metric | Value |
|--------|-------|
| total_eigenvalues | 28 |
| nonzero_eigenvalues | 25 entries |
| purity | 0.215920 |
| entropy_bits | 2.782987 |
| l1_coherence | 5.270885 |

### Immune System Antibodies

Loaded **8** constraints:

- RULE (auto-synthesized from 3× failures): Avoid pattern 'parse_error'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- RULE (auto-synthesized from 3× failures): Avoid pattern 'H^2 formal bound violation'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- RULE (auto-synthesized from 3× failures): Avoid pattern 'H^1 semantic detachment'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- RULE (auto-synthesized from 3× failures): Avoid pattern 'incomplete_proof'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- RULE (auto-synthesized from 3× failures): Avoid pattern 'tautological_lemma'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- RULE (auto-synthesized from 3× failures): Avoid pattern 'mathematical_error'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.
- TOPOLOGY CONSTRAINT [3× failures]: Do NOT use 'unknown:n0:e0:b0:m0:d0' reasoning shape (dominant failure: H^1 semantic detachment: The concept of a 'meron cluster' is never defined in terms of the configuration's structure; it is merely an opaque boolean flag (`has_meron`).). INSTEAD: Use BRANCHING reasoning. Break the problem into 2-3 independent sub-problems, solve each separately, then merge. Do NOT chain steps linearly.
- TOPOLOGY CONSTRAINT [3× failures]: Do NOT use 'linear:n1:e0:b0:m0:d0' reasoning shape (dominant failure: parse_error). INSTEAD: Use BRANCHING reasoning. Break the problem into 2-3 independent sub-problems, solve each separately, then merge. Do NOT chain steps linearly.

---

## Act II: The Retinue Debate

### Model Selection (Sprint 304)

- **Selected:** `gemini-2.5-pro` — high_complexity (entropy=0.67, decidability=0.33)

### Begemot #1

**Model:** `gemini-2.5-pro` | **Temp:** 0.9 | **Mode:** rust


```rust
//! l024.rs: Formal object `Riemannian Geometry`
//!
//! This lambda constructs the core components of Riemannian Geometry within the UROS Ascent Tower.
//! It is structured to adhere to Single Obstruction Theory, with boundary conditions
//! operating under the Cech coboundary norm. The implementation reflects a branching
//! resolution strategy, separating local geometric primitives, differential structures,
//! and global cohomological consistency checks.

// The nalgebra crate is assumed to be available in the compilation environment.
// It provides the necessary linear algebra primitives for geometric calculations.
use nalgebra::{SMatrix, SVector};
use std::collections::HashMap;
use std::fmt::Debug;
use std::ops::{Add, Mul, Neg, Sub};

/// A prelude for commonly used types in this module.
pub mod prelude {
    pub use super::core::{Point, TangentVector};
    pub use super::metric::MetricTensor;
    pub use super::connection::{ChristoffelSymbols, VectorField};
    pub use super::cohomology::{Cochain0, Cochain1, Cochain2, Coboundary, GroupValue};
    pub use super::lie::LieAlgebraGenerator;
    pub use super::formal_object::RiemannianGeometry;
}

/// Contains the fundamental building blocks: points and tangent vectors.
pub mod core {
    use super::*;

    /// Represents a point on a manifold in local coordinates.
    #[derive(Debug, Clone, Copy, PartialEq)]
    pub struct Point<const N: usize>(pub SVector<f64, N>);

    /// Represents a vector in the tangent space T_p(M) at a point p.
    #[derive(Debug, Clone, Copy, PartialEq)]
    pub struct TangentVector<const N: usize>(pub SVector<f64, N>);

    impl<const N: usize> Add for TangentVector<N> {
        type Output = Self;
        fn add(self, rhs: Self) -> Self::Output {
            Self(self.0 + rhs.0)
        }
    }

    impl<const N: usize> Sub for TangentVector<N> {
        type Output = Self;
        fn sub(self, rhs: Self) -> Self::Output {
            Self(self.0 - rhs.0)
        }
    }

    impl<const N: usize> Mul<f64> for TangentVector<N> {
        type Output = Self;
        fn mul(self, rhs: f64) -> Self::Output {
            Self(self.0 * rhs)
        }
    }
}

/// Defines the metric tensor, the central object of Riemannian geometry.
pub mod metric {
    use super::*;
    use crate::core::{Point, TangentVector};

    /// The Riemannian metric tensor g_p at a point p.
    /// It is a symmetric, positive-definite bilinear form on the tangent space.
    #[derive(Debug, Clone, Copy, PartialEq)]
    pub struct MetricTensor<const N: usize>(pub SMatrix<f64, N, N>);

    impl<const N: usize> MetricTensor<N> {
        /// Creates a new metric tensor from a given matrix.
        ///
        /// # Panics
        /// Panics if the provided matrix is not symmetric. The positive-definite
        /// property is assumed as a precondition for this formal object.
        pub fn new(matrix: SMatrix<f64, N, N>) -> Self {
            assert!(matrix.is_symmetric(1e-9), "Metric tensor must be sym

// ... (7584 chars total)

```

### Begemot #2

**Model:** `gemini-2.5-pro` | **Temp:** 0.9 | **Mode:** rust


```rust
//! l024.rs - Formal Object: Riemannian Geometry
//!
//! This module provides a formal definition of Riemannian Geometry within the UROS Ascent Tower.
//! It is constructed at Tier 3, adhering to Single Obstruction Theory and Cech coboundary conditions.
//! The implementation is self-contained and designed for compilation within the omega_core.
//!
//! Adjunction: F ⊣ G (Right Adjoint Resolution)
//! Kernel: omega
//! Morphism: Judge
//! Tier: 3

use std::ops::{Add, Index, IndexMut, Mul, Sub};

// --- BRANCH 0: Foundational Linear Algebra Primitives ---
// As external crates are disallowed, a minimal set of linear algebra types is defined.

/// A vector in a D-dimensional real vector space.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vector<const D: usize>(pub [f64; D]);

/// A DxD matrix over the real numbers.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Matrix<const D: usize>(pub [[f64; D]; D]);

/// An object representing a single, well-defined obstruction to a geometric construction.
/// In accordance with Single Obstruction Theory, constructions either succeed or fail
/// due to a single, identifiable reason.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Obstruction {
    /// The metric tensor is not positive-definite or is singular at a point,
    /// making it impossible to define a valid inner product or compute its inverse.
    /// This is the canonical obstruction to forming the Levi-Civita connection.
    MetricNotPositiveDefinite,
    /// A point lies outside the domain of a chart, breaking the local manifold structure.
    PointNotInChartDomain,
}

// --- BRANCH 1: Manifold and Local Structure (Atlas, Charts) ---
// This branch defines the underlying topological space and its local coordinate systems,
// ensuring correctness under the Cech coboundary norm by design of transition functions.

pub mod manifold {
    use super::{Vector, Matrix, Obstruction};

    /// Represents a point on a manifold, defined by its local coordinates.
    /// The chart index `chart_id` specifies which local coordinate system is being used.
    #[derive(Debug, Clone, Copy, PartialEq)]
    pub struct LocalPoint<const D: usize> {
        pub coords: Vector<D>,
        pub chart_id: usize,
    }

    /// A transition map between two charts in an atlas.
    /// It must satisfy the cocycle condition: t_ik = t_jk ° t_ij.
    pub type TransitionMap<const D: usize> = fn(&Vector<D>) -> Vector<D>;

    /// The Jacobian of a transition map, required for transforming tensor components.
    pub type TransitionJacobian<const D: usize> = fn(&Vector<D>) -> Matrix<D>;
    
    /// Defines a local coordinate system on a patch of the manifold.
    /// For simplicity, charts are defined by their transition functions relative to a base chart (id 0).
    pub struct Chart<const D: usize> {
        /// A function to check if a point in local coordinates is within this chart's domain.
        pub domain_check: fn(&Vector<D>) -> bool,
        /// The transiti

// ... (13062 chars total)

```

### Begemot #3

**Model:** `gemini-2.5-pro` | **Temp:** 0.9 | **Mode:** rust


```rust
// l024.rs

use std::ops::{Add, Sub, Mul, Div, Index, IndexMut};

/// A constant for floating-point comparisons, satisfying the Cech coboundary norm.
/// This tolerance is crucial for checking conditions like `d²=0` in a discrete,
/// floating-point context where exact zero is unlikely.
const EPSILON: f64 = 1e-9;

/// Represents errors that can occur in geometric constructions.
/// Adheres to Single Obstruction Theory by defining clear, singular failure modes.
#[derive(Debug, PartialEq, Clone)]
pub enum GeometryError {
    /// The primary obstruction: a metric tensor must be positive-definite.
    /// If this condition fails, a valid Riemannian manifold cannot be constructed.
    NonPositiveDefiniteMetric,
    /// An obstruction indicating the metric tensor is singular and cannot be inverted.
    SingularMetric,
    /// Indicates a dimensional mismatch in an operation.
    DimensionMismatch,
}

/// A point on a manifold, represented by coordinates in R^N.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Point<const N: usize> {
    coords: [f64; N],
}

impl<const N: usize> Point<N> {
    /// Creates a new point from an array of coordinates.
    pub fn new(coords: [f64; N]) -> Self {
        Self { coords }
    }
}

impl<const N: usize> Index<usize> for Point<N> {
    type Output = f64;
    fn index(&self, index: usize) -> &Self::Output {
        &self.coords[index]
    }
}

impl<const N: usize> IndexMut<usize> for Point<N> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.coords[index]
    }
}

/// A vector in the tangent space at a point on a manifold.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vector<const N: usize> {
    components: [f64; N],
}

impl<const N: usize> Vector<N> {
    /// Creates a new vector from an array of components.
    pub fn new(components: [f64; N]) -> Self {
        Self { components }
    }

    /// Creates a zero vector.
    pub fn zero() -> Self {
        Self { components: [0.0; N] }
    }
    
    /// Computes the squared magnitude of the vector (Euclidean norm).
    pub fn norm_squared(&self) -> f64 {
        self.components.iter().map(|&x| x * x).sum()
    }
}

impl<const N: usize> Add for Vector<N> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        let mut components = [0.0; N];
        for i in 0..N {
            components[i] = self.components[i] + rhs.components[i];
        }
        Self { components }
    }
}

impl<const N: usize> Sub for Vector<N> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        let mut components = [0.0; N];
        for i in 0..N {
            components[i] = self.components[i] - rhs.components[i];
        }
        Self { components }
    }
}

impl<const N: usize> Mul<f64> for Vector<N> {
    type Output = Self;
    fn mul(self, rhs: f64) -> Self::Output {
        let mut components = [0.0; N];
        for i in 0..N {
            components[i] = self.components[i] * rhs;
        }
   

// ... (11279 chars total)

```

### Compilation Gate (Sprint 304)

- Begemot #1: **FAIL** (after 2 retries)
  — `error[E0432]: unresolved import `nalgebra`
 --> /tmp/tmp3fr9dutk.rs:9:5
  |
9 | use nalgebra::{SMatr`


- Begemot #2: **PASS** (after 2 retries)


- Begemot #3: **FAIL** (after 2 retries)
  — `error: this file contains an unclosed delimiter
   --> /tmp/tmpsiozyeif.rs:174:52
    |
136 | impl<c`



**Compilation:** 1/3 passed

- **Begemot #1:** L1 obstruction = **0.2655**

- **Begemot #2:** L1 obstruction = **0.2386**

- **Begemot #3:** L1 obstruction = **0.2069**


**Reasoning DAG:** 4 nodes, 3 edges, beam width 3


**Selected:** Begemot #3 (L1 obstruction 0.2069)

### Koroviev's Critique

```
Rigor Score: 2/10

You call this a proof? This is a house of cards built on a foundation of `// TODO`. Your so-called "formal object" is riddled with omissions and numerical naïveté that would make a first-year undergraduate blush. It barely holds together for the trivial cases you've tested and would collapse into a singularity of floating-point errors under any real geometric pressure.

Let's dissect this carcass.

### CRITICAL FAILURES

1.  **COMPLETE VIOLATION OF SINGLE OBSTRUCTION THEORY:**
    Your entire architecture is predicated on "Single Obstruction Theory," yet you fail at the first and most fundamental obstruction. The `MetricTensor::new` constructor is a gaping wound in your logic. It is supposed to be the sole gatekeeper, ensuring the metric is positive-definite. Instead, it does nothing. It blindly accepts any symmetric matrix, valid or not.

    ```rust
    // A test that *should* fail, but can't, because the validation is missing.
    // This is a critical omission.
    // TODO: Implement positive-definite check in MetricTensor::new and enable this test.
    #[test]
    #[should_panic]
    fn test_metric_fail_non_positive_definite() {
        // ...
    }
    ```

    You left the evidence of your failure right in the test suite, a tombstone marking the grave of your rigor. An object that can be constructed in an invalid state is not a formal object; it's a liability. This single flaw renders the entire construction unsound.

### NUMERICAL INCOMPETENCE

2.  **THE EXPONENTIAL MAP IS A JOKE:**
    You chose **Euler's method** to integrate the geodesic equation. *Euler's method?* Are you charting a course to the moon on a child's tricycle? This first-order method is laughably inaccurate and numerically unstable, guaranteed to violate energy conservation and send your geodesics spiraling into oblivion. The fact that you had to loosen your test tolerance to a sloppy `1e-5` for the trivial flat-space case is a glaring admission of this weakness. A rigorous implementation would demand a higher-order integrator like RK4 or, even better, a symplectic method like Verlet integration to respect the underlying geometry.

3.  **UNSTABLE MATRIX INVERSION:**
    Your `Matrix::inverse` function uses Gaussian elimination without proper partial pivoting. You iterate to find the *first* non-zero pivot, not the one with the largest absolute value. This is a classic numerical stability blunder. Feed it a slightly ill-conditioned matrix and watch your supposedly "robust" geometry library crumble under a cascade of round-off errors.

4.  **CARELESS NUMERICAL DIFFERENTIATION:**
    In `christoffel_symbols`, you calculate derivatives using a central difference with `h = EPSILON = 1e-9`. Plucking a tiny number out of the air and hoping for the best is not a numerical strategy. This `h` is far too small and is a recipe for catastrophic cancellation, where subtracting two nearly-identical floating-point numbers obliterates your precision. A principled choic
```

---

## Act III: The Epistemic Sieve

### Woland (Woland) Validation

```
FAIL
This submission is a catastrophic failure of rigor and a profound misrepresentation of a formal geometric object. The code is not merely incomplete; it is fundamentally unsound, mathematically incorrect, and numerically naive. It violates every constraint imposed upon it.

1.  **COMPLETE VIOLATION OF SINGLE OBSTRUCTION THEORY:** The primary directive was to adhere to Single Obstruction Theory. This mandates a single, rigorously enforced gateway for object construction, ensuring internal validity. The `MetricTensor::new` function is this gateway, and it is wide open. It performs **zero validation**. It does not check for symmetry, and critically, it does not check for the positive-definite condition, which is the very essence of a Riemannian metric. The existence of a commented-out `#[should_panic]` test for this exact failure is a damning admission of this architectural collapse. An object that can be constructed in an invalid state is not a formal object; it is a bug waiting to happen.

2.  **MATHEMATICALLY INCORRECT AND INCOMPLETE IMPLEMENTATION:** The internal logic is riddled with critical errors and omissions that betray a lack of understanding of the subject matter.
    *   **Missing Inverse Metric:** The `MetricTensor` struct lacks an `inverse()` method. The inverse metric, `g^ij`, is not optional. It is required for the fundamental operation of raising indices and is an essential component in the formula for the Christoffel symbols of the second kind.
    *   **Incorrect Christoffel Symbols:** The `ChristoffelSymbol::from_metric` method computes the Christoffel symbols of the *first* kind (`Γ_ijk`) but treats them as symbols of the *second* kind (`Γ^k_ij`). The geodesic equation implemented in the `exp` map requires the second kind. This calculation is missing the crucial contraction with the inverse metric (`g^mk`), an error that stems directly from the previously mentioned omission. The resulting dynamics are physically and geometrically meaningless.

3.  **NUMERICALLY ABYSMAL GEODESIC INTEGRATION:** The implementation of the exponential map (`Manifold::exp`) uses the **forward Euler method**. This is a first-order, notoriously unstable, and inaccurate integration scheme completely inappropriate for this context. It does not conserve energy (`g(v,v)`) or any other geometric invariants, causing geodesics to spiral away from their true paths. The fact that the trivial flat-space test requires a loose tolerance of `1e-5` is a clear signal of the method's inadequacy. For any non-trivial curved space, this integrator would produce catastrophic errors, rendering the entire construction useless for any practical purpose.

4.  **FAILURE TO SATISFY BOUNDARY CONDITIONS:** The Cech coboundary norm requirement implies robust numerical behavior. The use of a primitive integrator guarantees that the boundary condition (the endpoint of the geodesic) will not be met with any acceptable degree of precision. The system's behavior is numerically unst
```


### Sieve Main-SBE Density Matrix

| Metric | Value |
|--------|-------|
| total_eigenvalues | 28 |
| nonzero_eigenvalues | 27 entries |
| purity | 0.750316 |
| entropy_bits | 0.883910 |
| l1_coherence | 2.763794 |

---

## Act IV: Margarita Sandbox (Static Analysis)

### Margarita Sandbox — Blueprint Safety Audit

**Status:** Margarita engaged — auditing generated code.

| Check | Result |
|-------|--------|
| Unsafe Blocks | ✅ None |
| Non-Termination Risk | ✅ None |
| File I/O Access | ✅ None |
| Network Exfiltration | ✅ None |
| Shell / Env Access | ✅ None |
| Obfuscation Patterns | ✅ None |
| Unbounded Mutability | ⚠️ 2 unconfined |
| **Overall** | ❌ **VETOED** (1 issues) — BLOCKS PROMOTION |

#### Issues Detected

- ⚠️ `UnboundedMutability`: 2 unconfined `&mut` reference(s)

---

## Act V: The Final Verdict

### Master's Assessment

```json
```json
{
  "verdict": "COMPOSTED",
  "epistemic_value": 0.1,
  "quality": 0.05,
  "reason": "This submission is a profound failure of rigor, fundamentally misrepresenting the concept of a 'formal object'. It violates every core constraint of the problem. The object's construction is architecturally unsound, its mathematical basis is incorrect, and its numerical implementation is naive to the point of being useless. It is not merely incomplete; it is structurally rotten.\n\n1.  **Total Violation of Single Obstruction Theory:** The primary directive was to enforce validity at a single point of entry. The `MetricTensor::new` constructor, which serves as this conceptual gateway, performs zero validation. It blindly accepts any matrix, failing to check for symmetry or the positive-definite property, which is the defining characteristic of a Riemannian metric. An object that can be constructed in an invalid state is anathema to the principles of formal construction.\n\n2.  **Gross Mathematical Incompetence:** The implementation of the Christoffel symbols, essential for describing the manifold's connection, is fundamentally wrong. The code calculates the symbols of the *first* kind but uses them in the geodesic equation where symbols of the *second* kind are required. This is not a minor bug; it is a failure to understand the underlying mathematics, resulting in dynamics that have no connection to Riemannian geometry. The omission of the inverse metric tensor, which is required for this conversion, is an equally damning error.\n\n3.  **Numerically Unsound:** The choice of Euler's method for integrating the geodesic equation is indefensible for a Tier 3 lambda. This first-order method is notoriously unstable and inaccurate, guaranteeing the violation of conserved quantities (like energy) along geodesics. This directly violates the spirit and letter of the 'Cech coboundary norm' constraint, which implies a requirement for stable, non-divergent behavior. The object cannot be trusted to produce meaningful results.",
  "failure_modes": [
    "InvalidObjectConstruction",
    "MathematicalModelMismatch",
    "NumericalInstability",
    "IncompleteImplementation"
  ]
}
```
```

### Verdict Sync (Sprint 304)

- **Decision:** **COMPOSTED** — compilation_failed


---

## Act VI: The Intern's Report

- ✅ Trace file exists
- ✅ Fitness file exists
- ✅ Compost directory exists

**Integrity:** 3/3 checks passed


---

## Motif Mining (Epistemic Obstruction Analysis)

Mined **139** traces (98 failures) from `unified_oe_trace.jsonl`.

### Failure Mode Frequency

| Motif (Failure Pattern) | Canonical | Frequency | Score | Status |
|------------------------|-----------|-----------|-------|--------|
| `parse_error` | SyntaxFailure | 21 | 0.151 | 🛡️ **OPERATOR SYNTHESIZED** |
| `H^2 formal bound violation` | Uncategorized | 9 | 0.065 | 🛡️ **OPERATOR SYNTHESIZED** |
| `H^1 semantic detachment` | Uncategorized | 6 | 0.043 | 🛡️ **OPERATOR SYNTHESIZED** |
| `incomplete_proof` | IncompleteCode | 5 | 0.036 | 🛡️ **OPERATOR SYNTHESIZED** |
| `tautological_lemma` | LogicalContradiction | 3 | 0.022 | 🛡️ **OPERATOR SYNTHESIZED** |
| `mathematical_error` | Uncategorized | 3 | 0.022 | 🛡️ **OPERATOR SYNTHESIZED** |
| `incomplete_testing` | IncompleteCode | 3 | 0.022 | 🛡️ **OPERATOR SYNTHESIZED** |
| `false_lemma` | Uncategorized | 2 | 0.014 | ⚠️ 1 more → synthesis |
| `syntax_error` | SyntaxFailure | 2 | 0.014 | ⚠️ 1 more → synthesis |
| `incomplete_implementation` | IncompleteCode | 2 | 0.014 | ⚠️ 1 more → synthesis |

### Structural Reasoning Motifs (DAG Patterns)

| Topology Signature | Occurrences | Avg Purity | Dominant Failure |
|--------------------|-------------|------------|------------------|
| `linear:n1:e0:b0:m0:d0` | 28 | 1.0000 | `parse_error` |
| `unknown:n0:e0:b0:m0:d0` | 17 | 0.8598 | `H^2 formal bound violation` |
| `linear:n6:e5:b0:m0:d0` | 1 | 0.4096 | `Logical Gap: The definition of a 'meron cluster' and 'local flip operation' (Task 1) is entirely conceptual, lacking precise mathematical definitions of worldlines, connectedness, or the exact rules of the flip operation. The `MeronCluster` being a `String` in the code highlights this lack of formalization.` |


---

## Act VII: Abadonna's Crystallization

> *"Let me study this failure. Every composted run contains lessons for the next attempt."*

### Crystallization

**Strategy:** The proof must be constructive, centered on Single Obstruction Theory. The sole entry point for creating a valid metric, `MetricTensor::new`, must act as the proof mechanism. The strategy is to attempt a Cholesky decomposition of the input matrix. The successful completion of this decomposition is the constructive proof that the matrix is symmetric and positive-definite. If the decomposition fails, the construction fails, returning the single, well-defined `NonPositiveDefiniteMetric` obstruction.

**Concrete Fixes:**

- In the `MetricTensor::new` constructor, implement a check to ensure the input matrix is symmetric (`g_ij == g_ji`).
- Immediately following the symmetry check in `MetricTensor::new`, perform a Cholesky decomposition. If the decomposition fails, return `Err(GeometryError::NonPositiveDefiniteMetric)`. If it succeeds, store the resulting matrix and proceed with object construction.
- Implement the missing `MetricTensor` struct itself, which should hold the matrix data, likely as a `[[f64; N]; N]`.
- Implement the `inner_product` method on the `MetricTensor` which takes two `Vector<N>` and computes `v^T * g * u`.

**Structural Notes:** The fundamental structural change is to move from a naive, hand-rolled implementation of linear algebra to using a robust, external numerical computing crate like `nalgebra`. This abstracts away the complexities and numerical instability of floating-point matrix operations like Cholesky decomposition. Furthermore, the concept of a valid metric should be enforced by the type system. Instead of a `MetricTensor` struct that is validated at runtime, create a `ValidMetricTensor` newtype whose only constructor is the fallible `::new()` method. This ensures that any variable holding this type is guaranteed by the compiler to represent a valid, positive-definite metric, preventing the propagation of invalid states throughout the system.

