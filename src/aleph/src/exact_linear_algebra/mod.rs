//! Exact Linear Algebra and Topological Physics Verification Package.
//!
//! AuthorityEffect: None.

pub mod gaussian_rational;
pub mod quadratic_extension;
pub mod regge_exact;
pub mod scalars;

pub use gaussian_rational::{verify_bianchi_closure, GaussianRational, Simplex4DFrame};
pub use quadratic_extension::{
    audit_fibonacci_f_matrix_square, Matrix2x2Quadratic, QuadraticExtension,
};
pub use regge_exact::{cayley_menger, signed_volume_4, Bivector4, CayleyMengerResult, So4};
pub use scalars::{CheckedExactField, ExactRing, Field, Ring, Semiring};
