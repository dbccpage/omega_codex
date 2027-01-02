//! --- yaml
//! title: sbe
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/sbe/mod.rs
//! lambda: L097
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Symmetry Breaking Engine
//! substrate: Rust
//! version: 1
//! ---
//!
//! # SBE — Symmetry Breaking Engine
//!
//! Decomposed into proper mathematical layers:
//!
//! ```text
//! Data ->{F} DensityMatrix(rho) ->{eta} Observables ->{d} Metrics ->{Phi} Diagnostics
//! ```
//!
//! ## Modules
//!
//! | Module | Category | Contents |
//! |--------|----------|----------|
//! | `complex` | Algebra | C64 complex arithmetic |
//! | `eigensolver` | Algebra | HermitianEigenSolver trait, Jacobi + nalgebra hybrid |
//! | `density_matrix` | Hilbert | rho in D(H), constructors, observables, subsystem ops |
//! | `packed_hermitian` | Hilbert | Memory-efficient Hermitian storage |
//! | `encoders` | Functors | Data -> rho (text, embeddings, graph) |
//! | `observables` | NatTrans | Observable trait, SBEObservables, classify_symmetry |
//! | `metrics` | Geometry | QuantumMetric trait, trace/Bures/relative entropy distances |
//! | `trajectory` | Dynamics | ReasoningTrajectory, curvature, collapse detection |
//! | `cohomology` | Topology | Cech cohomology, Betti numbers, Euler characteristic |
//! | `crf_tensor` | Dynamics | Continuity Recursion Field tensor |

pub mod cohomology;
pub mod complex;
pub mod crf_tensor;
pub mod density_matrix;
pub mod eigensolver;
pub mod encoders;
pub mod hermitian_mul;
pub mod kernel;
pub mod lanczos;
pub mod metrics;
pub mod observables;
pub mod packed_hermitian;
pub mod spectral;
pub mod trajectory;

// Re-export all public items for backward compatibility
pub use cohomology::{CechCohomology, DirectedCycleAnalysis, GraphHomology, ReasoningTopology};
pub use complex::C64;
pub use crf_tensor::{compute_crf_tensor, CRFTensor};
pub use density_matrix::DensityMatrix;
pub use eigensolver::{hybrid_eigen_full, hybrid_eigenvalues};
pub use eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};
pub use eigensolver::{HermitianEigenSolver, JacobiSolver, NalgebraSolver};
pub use encoders::*;
pub use hermitian_mul::{
    hermitian_conjugation, hermitian_square, mul_yielding_hermitian, mul_yielding_hermitian_blocked,
};
pub use kernel::{nystrom_density_matrix, BigramFeatureMap, FeatureMap};
pub use lanczos::{
    effective_rank, entropy_approx, heat_kernel_lanczos, lanczos, largest_eigenvalue,
    power_iteration, quantum_walk_lanczos, smallest_eigenvalue, spectral_diffusion_lanczos,
    spectral_gap_lanczos, top_k_eigenvalues, LanczosResult,
};
pub use metrics::*;
pub use observables::*;
pub use packed_hermitian::PackedHermitian;
pub use spectral::{
    dirichlet_energy, heat_kernel, quantum_walk_step, spectral_diffusion, spectral_evolve,
};
pub use spectral::{GraphLaplacian, SpectralEvolutionParams};
pub use trajectory::{
    bures_angle, qfi_statistical_speed, quantum_fisher_information, ReasoningTrajectory,
    TrajectoryAnalysis,
};
