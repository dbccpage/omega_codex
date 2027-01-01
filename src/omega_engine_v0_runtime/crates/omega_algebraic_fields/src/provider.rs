//! Checked matrix transport and error translation at the TFQM/provider boundary.
use crate::linear_algebra::scalars::{Operation, ScalarError, Semiring};
use crate::linear_algebra::{BasicMatrix, ExactFieldError as LocalError};
use ::linear_algebra::backend::basic_matrix::BasicMatrix as ProviderMatrix;
use ::linear_algebra::exact_field::ExactFieldError;

/// Explicit conversions for callers transporting coefficients across the provider boundary.
pub trait ProviderTransport<T>: Sized {
    fn try_from_provider(matrix: &ProviderMatrix<T>) -> Result<Self, LocalError>;
    fn into_provider(self) -> Result<ProviderMatrix<T>, LocalError>;
}

impl<T: Semiring> ProviderTransport<T> for BasicMatrix<T> {
    fn try_from_provider(matrix: &ProviderMatrix<T>) -> Result<Self, LocalError> {
        BasicMatrix::try_from_provider(matrix)
    }

    fn into_provider(self) -> Result<ProviderMatrix<T>, LocalError> {
        BasicMatrix::into_provider(self)
    }
}

fn scalar_refusal(error: ScalarError) -> ExactFieldError {
    let (operation, violation) = match error {
        ScalarError::ZeroDenominator => ("coefficient admission", "zero rational denominator"),
        ScalarError::NegativeDenominator => {
            ("coefficient admission", "negative rational denominator")
        }
        ScalarError::NonReduced => ("coefficient admission", "non-reduced rational"),
        ScalarError::DivisionByZero => ("scalar division", "division by zero"),
        ScalarError::InvalidDomain { domain, reason } => (domain, reason),
        ScalarError::InversionRefused { domain } => (
            domain,
            "provider refused inverse of an admitted nonzero value",
        ),
        ScalarError::OutOfRange { operation } => (
            operation_name(operation),
            "exact result is not representable in the bounded scalar",
        ),
    };
    // The receiving API has ScalarContract rather than the newer Scalar variant.
    // Keep explicit operation/refusal classifications; no refusal becomes success.
    ExactFieldError::ScalarContract {
        operation,
        violation,
    }
}
fn operation_name(operation: Operation) -> &'static str {
    match operation {
        Operation::Add => "checked addition",
        Operation::Subtract => "checked subtraction",
        Operation::Multiply => "checked multiplication",
        Operation::Negate => "checked negation",
        Operation::Invert => "checked inversion",
        Operation::Divide => "checked division",
    }
}
fn provider_domain_error(error: LocalError) -> ExactFieldError {
    match error {
        LocalError::Singular { rank, size } => ExactFieldError::Singular { rank, size },
        LocalError::NotSymmetric { row, col } => ExactFieldError::NotSymmetric { row, col },
        LocalError::NotHermitian { row, col } => ExactFieldError::NotHermitian { row, col },
        LocalError::CharacteristicTwo { operation } => {
            ExactFieldError::CharacteristicTwo { operation }
        }
        LocalError::NotRepresentable { row, col } => ExactFieldError::NotRepresentable { row, col },
        LocalError::ScalarContract {
            operation,
            violation,
        } => ExactFieldError::ScalarContract {
            operation,
            violation,
        },
        LocalError::ReplayFailed { operation } => ExactFieldError::ReplayFailed { operation },
        LocalError::CertificateRejected { reason } => {
            ExactFieldError::CertificateRejected { reason }
        }
        LocalError::LawViolated { law } => ExactFieldError::LawViolated { law },
        _ => ExactFieldError::LawViolated {
            law: "unexpected local error variant",
        },
    }
}
/// Preserve the diagnostic when returning to the provider API.
pub fn provider_error(error: LocalError) -> ExactFieldError {
    match error {
        LocalError::Scalar(error) => scalar_refusal(error),
        LocalError::Matrix(value) => ExactFieldError::Matrix(value),
        LocalError::ShapeMismatch {
            operation,
            left,
            right,
        } => ExactFieldError::ShapeMismatch {
            operation,
            left,
            right,
        },
        LocalError::NotSquare {
            operation,
            rows,
            cols,
        } => ExactFieldError::NotSquare {
            operation,
            rows,
            cols,
        },
        LocalError::RaggedRows { row, len, expected } => {
            ExactFieldError::RaggedRows { row, len, expected }
        }
        LocalError::VectorLength {
            operation,
            expected,
            got,
        } => ExactFieldError::VectorLength {
            operation,
            expected,
            got,
        },
        other => provider_domain_error(other),
    }
}
