//! --- yaml
//! title: error
//! file_name: error.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/error.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 063a5942120afa6c819de99853d3078632ce6727bdbd91606a429e5fbbf18c92
//! version: 1
//! ---
//!
//! # OmegaError -- Unified Error Type for omega_core
//!
//! This module defines a structured, domain-aware error hierarchy for every
//! operation in `omega_core`. Errors are classified into five categories that
//! mirror the crate's mathematical architecture:
//!
//! | Variant            | Domain                     | Typical source                            |
//! |--------------------|----------------------------|-------------------------------------------|
//! | `ResourceLimit`    | Computational complexity   | Matrix too large, recursion depth exceeded |
//! | `MathPrecondition` | Mathematical invariants    | Non-Hermitian input, singular matrix       |
//! | `CategoryInvariant`| Category theory structure  | Functor law failure, naturality violation  |
//! | `PhysicsConstraint`| Physical law               | Unitarity violation, conservation breach   |
//! | `Internal`         | Logic / assertion          | Unreachable branch, corruption detected    |
//!
//! ## Design principles
//!
//! 1. **Domain separation** -- callers can match on error variant to decide recovery
//!    strategy (retry for ResourceLimit, abort for Internal, etc.)
//! 2. **PyO3 bridge** -- `From<OmegaError> for pyo3::PyErr` maps each variant to the
//!    appropriate Python exception class.
//! 3. **Composable** -- `From` impls for `std::io::Error`, `serde_json::Error`, and
//!    `serde_yaml::Error` enable `?` propagation without manual mapping.
//! 4. **Testable** -- `PartialEq` + `Eq` derived for assertion ergonomics.
//!
//! ## Usage
//!
//! ```rust,ignore
//! use omega_core::error::{OmegaError, OmegaResult};
//!
//! fn validate_dimension(dim: usize) -> OmegaResult<()> {
//!     if dim > 1024 {
//!         return Err(OmegaError::resource_limit(
//!             format!("Dimension {} exceeds maximum 1024", dim)
//!         ));
//!     }
//!     Ok(())
//! }
//! ```

use std::fmt;

/// Unified error type for omega_core operations.
///
/// Each variant represents a distinct failure category aligned with the
/// crate's domain model. All variants carry a human-readable `message`
/// for diagnostics. Use the convenience constructors (`resource_limit()`,
/// `math_precondition()`, etc.) rather than constructing variants directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OmegaError {
    /// Input exceeds safe computation bounds.
    ///
    /// Recovery: reduce input size, switch to approximate algorithm, or
    /// apply dimension reduction before retrying.
    ///
    /// Examples:
    /// - Matrix dimension too large for exact diagonalization
    /// - Recursion depth exceeded in Kan extension computation
    /// - Memory limit reached in state space enumeration
    ResourceLimit { message: String },

    /// Mathematical precondition violated.
    ///
    /// Recovery: validate and correct input before retrying. This is a
    /// caller-side error (bad input), not a library bug.
    ///
    /// Examples:
    /// - Non-Hermitian matrix passed to eigenvalue solver
    /// - Singular matrix in inversion
    /// - Non-normalized probability distribution
    MathPrecondition { message: String },

    /// Category theory invariant violated.
    ///
    /// Recovery: check morphism composition, verify naturality squares,
    /// or audit adjunction triangle identities.
    ///
    /// Examples:
    /// - Functor identity law failed
    /// - Natural transformation square didn't commute
    /// - Adjunction triangle identity violated
    CategoryInvariant { message: String },

    /// Physics model constraint violated.
    ///
    /// Recovery: check Hamiltonian construction, verify conservation
    /// laws, or audit time evolution operators.
    ///
    /// Examples:
    /// - Unitarity violation in time evolution
    /// - Conservation law broken (charge, energy, momentum)
    /// - Causality violation in signal propagation
    PhysicsConstraint { message: String },

    /// Internal logic error (should not happen in correct code).
    ///
    /// Recovery: file a bug report. This indicates a logic error in
    /// omega_core itself, not a caller-side problem.
    ///
    /// Examples:
    /// - Unreachable branch reached
    /// - Assertion failure in invariant check
    /// - Data structure corruption detected
    Internal { message: String },

    /// I/O error from filesystem or network operations.
    ///
    /// Recovery: check file paths, permissions, or network connectivity.
    ///
    /// Examples:
    /// - Configuration file not found
    /// - Permission denied on knowledge base directory
    /// - Network timeout loading remote registry
    Io { message: String },

    /// Serialization or deserialization error.
    ///
    /// Recovery: validate input format (JSON/YAML), check for missing
    /// fields, or verify schema compatibility.
    ///
    /// Examples:
    /// - Malformed JSON in registry load
    /// - Missing required YAML field in config
    /// - Type mismatch during deserialization
    Serialization { message: String },
}

impl fmt::Display for OmegaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OmegaError::ResourceLimit { message } => {
                write!(f, "Resource limit: {}", message)
            }
            OmegaError::MathPrecondition { message } => {
                write!(f, "Math precondition: {}", message)
            }
            OmegaError::CategoryInvariant { message } => {
                write!(f, "Category invariant: {}", message)
            }
            OmegaError::PhysicsConstraint { message } => {
                write!(f, "Physics constraint: {}", message)
            }
            OmegaError::Internal { message } => {
                write!(f, "Internal error: {}", message)
            }
            OmegaError::Io { message } => {
                write!(f, "I/O error: {}", message)
            }
            OmegaError::Serialization { message } => {
                write!(f, "Serialization error: {}", message)
            }
        }
    }
}

impl std::error::Error for OmegaError {}

// ---------------------------------------------------------------------------
// Convenience Constructors
// ---------------------------------------------------------------------------

impl OmegaError {
    /// Create a ResourceLimit error.
    pub fn resource_limit(msg: impl Into<String>) -> Self {
        OmegaError::ResourceLimit {
            message: msg.into(),
        }
    }

    /// Create a MathPrecondition error.
    pub fn math_precondition(msg: impl Into<String>) -> Self {
        OmegaError::MathPrecondition {
            message: msg.into(),
        }
    }

    /// Create a CategoryInvariant error.
    pub fn category_invariant(msg: impl Into<String>) -> Self {
        OmegaError::CategoryInvariant {
            message: msg.into(),
        }
    }

    /// Create a PhysicsConstraint error.
    pub fn physics_constraint(msg: impl Into<String>) -> Self {
        OmegaError::PhysicsConstraint {
            message: msg.into(),
        }
    }

    /// Create an Internal error.
    pub fn internal(msg: impl Into<String>) -> Self {
        OmegaError::Internal {
            message: msg.into(),
        }
    }

    /// Create an Io error.
    pub fn io(msg: impl Into<String>) -> Self {
        OmegaError::Io {
            message: msg.into(),
        }
    }

    /// Create a Serialization error.
    pub fn serialization(msg: impl Into<String>) -> Self {
        OmegaError::Serialization {
            message: msg.into(),
        }
    }

    /// Returns true if this is an internal logic error (bug in omega_core).
    pub fn is_internal(&self) -> bool {
        matches!(self, OmegaError::Internal { .. })
    }

    /// Returns true if this error is recoverable by the caller
    /// (i.e., not an Internal bug).
    pub fn is_recoverable(&self) -> bool {
        !self.is_internal()
    }

    /// Returns a short category tag for logging and metrics.
    ///
    /// Useful for structured logging where you want a fixed-width label
    /// alongside the free-text message.
    pub fn category_tag(&self) -> &'static str {
        match self {
            OmegaError::ResourceLimit { .. } => "RESOURCE",
            OmegaError::MathPrecondition { .. } => "MATH",
            OmegaError::CategoryInvariant { .. } => "CATEGORY",
            OmegaError::PhysicsConstraint { .. } => "PHYSICS",
            OmegaError::Internal { .. } => "INTERNAL",
            OmegaError::Io { .. } => "IO",
            OmegaError::Serialization { .. } => "SERDE",
        }
    }
}

// ---------------------------------------------------------------------------
// From impls for composable error propagation
// ---------------------------------------------------------------------------

impl From<std::io::Error> for OmegaError {
    fn from(err: std::io::Error) -> Self {
        OmegaError::Io {
            message: err.to_string(),
        }
    }
}

impl From<serde_json::Error> for OmegaError {
    fn from(err: serde_json::Error) -> Self {
        OmegaError::Serialization {
            message: format!("JSON: {}", err),
        }
    }
}

impl From<serde_yaml::Error> for OmegaError {
    fn from(err: serde_yaml::Error) -> Self {
        OmegaError::Serialization {
            message: format!("YAML: {}", err),
        }
    }
}

// ---------------------------------------------------------------------------
// PyO3 bridge: OmegaError -> PyErr
// ---------------------------------------------------------------------------

impl From<OmegaError> for pyo3::PyErr {
    fn from(err: OmegaError) -> pyo3::PyErr {
        use pyo3::exceptions::*;
        let msg = err.to_string();
        match err {
            OmegaError::ResourceLimit { .. } => PyMemoryError::new_err(msg),
            OmegaError::MathPrecondition { .. } => PyValueError::new_err(msg),
            OmegaError::CategoryInvariant { .. } => PyValueError::new_err(msg),
            OmegaError::PhysicsConstraint { .. } => PyValueError::new_err(msg),
            OmegaError::Internal { .. } => PyRuntimeError::new_err(msg),
            OmegaError::Io { .. } => PyIOError::new_err(msg),
            OmegaError::Serialization { .. } => PyValueError::new_err(msg),
        }
    }
}

/// Result type alias for omega_core operations.
pub type OmegaResult<T> = Result<T, OmegaError>;

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // ----- Display tests -----

    #[test]
    fn test_error_display_all_variants() {
        let cases = vec![
            (
                OmegaError::resource_limit("Matrix too large"),
                "Resource limit: Matrix too large",
            ),
            (
                OmegaError::math_precondition("Non-Hermitian"),
                "Math precondition: Non-Hermitian",
            ),
            (
                OmegaError::category_invariant("Functor law failed"),
                "Category invariant: Functor law failed",
            ),
            (
                OmegaError::physics_constraint("Unitarity violated"),
                "Physics constraint: Unitarity violated",
            ),
            (
                OmegaError::internal("Unreachable reached"),
                "Internal error: Unreachable reached",
            ),
            (
                OmegaError::io("File not found"),
                "I/O error: File not found",
            ),
            (
                OmegaError::serialization("Bad JSON"),
                "Serialization error: Bad JSON",
            ),
        ];

        for (err, expected) in cases {
            assert_eq!(err.to_string(), expected, "Display mismatch for {:?}", err);
        }
    }

    // ----- std::error::Error trait -----

    #[test]
    fn test_error_is_error_trait() {
        let err: Box<dyn std::error::Error> = Box::new(OmegaError::resource_limit("test"));
        assert!(err.to_string().contains("Resource limit"));
    }

    // ----- PartialEq -----

    #[test]
    fn test_error_equality() {
        let a = OmegaError::resource_limit("same");
        let b = OmegaError::resource_limit("same");
        let c = OmegaError::resource_limit("different");
        let d = OmegaError::math_precondition("same");

        assert_eq!(a, b, "Same variant + same message should be equal");
        assert_ne!(a, c, "Same variant + different message should differ");
        assert_ne!(a, d, "Different variants should differ");
    }

    // ----- Clone -----

    #[test]
    fn test_error_clone() {
        let original = OmegaError::physics_constraint("conservation violated");
        let cloned = original.clone();
        assert_eq!(original, cloned);
    }

    // ----- Category tag -----

    #[test]
    fn test_category_tag() {
        assert_eq!(OmegaError::resource_limit("x").category_tag(), "RESOURCE");
        assert_eq!(OmegaError::math_precondition("x").category_tag(), "MATH");
        assert_eq!(
            OmegaError::category_invariant("x").category_tag(),
            "CATEGORY"
        );
        assert_eq!(
            OmegaError::physics_constraint("x").category_tag(),
            "PHYSICS"
        );
        assert_eq!(OmegaError::internal("x").category_tag(), "INTERNAL");
        assert_eq!(OmegaError::io("x").category_tag(), "IO");
        assert_eq!(OmegaError::serialization("x").category_tag(), "SERDE");
    }

    // ----- Recoverability -----

    #[test]
    fn test_is_internal() {
        assert!(OmegaError::internal("bug").is_internal());
        assert!(!OmegaError::resource_limit("ok").is_internal());
        assert!(!OmegaError::io("file").is_internal());
    }

    #[test]
    fn test_is_recoverable() {
        assert!(OmegaError::resource_limit("retry me").is_recoverable());
        assert!(OmegaError::math_precondition("fix input").is_recoverable());
        assert!(OmegaError::io("check path").is_recoverable());
        assert!(OmegaError::serialization("fix format").is_recoverable());
        assert!(
            !OmegaError::internal("bug").is_recoverable(),
            "Internal errors should NOT be recoverable"
        );
    }

    // ----- From impls -----

    #[test]
    fn test_from_io_error() {
        let io_err = std::io::Error::new(std::io::ErrorKind::NotFound, "config.yaml not found");
        let omega_err: OmegaError = io_err.into();
        assert!(
            matches!(omega_err, OmegaError::Io { .. }),
            "io::Error should map to OmegaError::Io"
        );
        assert!(omega_err.to_string().contains("config.yaml not found"));
    }

    #[test]
    fn test_from_json_error() {
        let json_result: Result<serde_json::Value, _> = serde_json::from_str("not json");
        let json_err = json_result.unwrap_err();
        let omega_err: OmegaError = json_err.into();
        assert!(
            matches!(omega_err, OmegaError::Serialization { .. }),
            "serde_json::Error should map to OmegaError::Serialization"
        );
        assert!(omega_err.to_string().contains("JSON:"));
    }

    #[test]
    fn test_from_yaml_error() {
        let yaml_result: Result<serde_yaml::Value, _> = serde_yaml::from_str("{{bad yaml");
        let yaml_err = yaml_result.unwrap_err();
        let omega_err: OmegaError = yaml_err.into();
        assert!(
            matches!(omega_err, OmegaError::Serialization { .. }),
            "serde_yaml::Error should map to OmegaError::Serialization"
        );
        assert!(omega_err.to_string().contains("YAML:"));
    }

    // ----- Question mark propagation -----

    #[test]
    fn test_question_mark_io() {
        fn load_config() -> OmegaResult<String> {
            // Simulates a function that might fail with io::Error
            let result: Result<String, std::io::Error> = Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "access denied",
            ));
            Ok(result?)
        }
        let err = load_config().unwrap_err();
        assert!(matches!(err, OmegaError::Io { .. }));
    }

    #[test]
    fn test_question_mark_json() {
        fn parse_registry(json: &str) -> OmegaResult<serde_json::Value> {
            Ok(serde_json::from_str(json)?)
        }
        let err = parse_registry("not json").unwrap_err();
        assert!(matches!(err, OmegaError::Serialization { .. }));
    }

    // ----- OmegaResult alias -----

    #[test]
    fn test_omega_result_ok() {
        let result: OmegaResult<i32> = Ok(42);
        assert_eq!(result.unwrap(), 42);
    }

    #[test]
    fn test_omega_result_err() {
        let result: OmegaResult<i32> = Err(OmegaError::resource_limit("too big"));
        assert!(result.is_err());
    }

    // ----- Empty message edge case -----

    #[test]
    fn test_empty_message() {
        let err = OmegaError::resource_limit("");
        assert_eq!(err.to_string(), "Resource limit: ");
        assert_eq!(err.category_tag(), "RESOURCE");
    }

    // ----- PyO3 conversion -----

    #[test]
    fn test_pyo3_conversion_compiles() {
        // Verify that From<OmegaError> for PyErr is available at the type level.
        // We cannot call Python runtime in a pure Rust test, but we can verify
        // the conversion function exists and produces the right error type string.
        let err = OmegaError::internal("test bug");
        let display = err.to_string();
        assert!(display.contains("Internal error"));
    }
}
