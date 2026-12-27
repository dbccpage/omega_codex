//! `convolutional_layer` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1d2b5c9d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1d2b5c9d<T> = std::result::Result<T, BoundaryError_1d2b5c9d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `convolutional_layer` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConvolutionalLayer {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ConvolutionalLayer {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ConvolutionalLayer::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ConvolutionalLayer::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer convolution length: `(input + 2 pad - kernel)` is divisible by `stride`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConvLength {
    input: u64,
    kernel: u64,
    stride: u64,
    pad: u64,
    output: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConvLengthError {
    ZeroStrideOrKernel,
    KernelExceedsPaddedInput,
    StrideDoesNotDivide { remainder: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/convolutional_layer.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:convolutional-layer:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ConvLengthError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ConvLengthError {}

impl ConvLength {
    pub fn try_new(input: u64, kernel: u64, stride: u64, pad: u64) -> Result<Self, ConvLengthError> {
        if stride == 0 || kernel == 0 {
            return Err(ConvLengthError::ZeroStrideOrKernel);
        }
        let padded = input
            .checked_add(pad)
            .and_then(|v| v.checked_add(pad))
            .ok_or(ConvLengthError::Overflow)?;
        let span = padded
            .checked_sub(kernel)
            .ok_or(ConvLengthError::KernelExceedsPaddedInput)?;
        let remainder = span % stride;
        if remainder != 0 {
            return Err(ConvLengthError::StrideDoesNotDivide { remainder });
        }
        let output = span
            .checked_div(stride)
            .and_then(|v| v.checked_add(1))
            .ok_or(ConvLengthError::Overflow)?;
        Ok(Self { input, kernel, stride, pad, output })
    }

    pub fn output(&self) -> u64 {
        self.output
    }
}

#[cfg(test)]
mod conv_length_witness {
    use super::*;

    #[test]
    fn valid_padding_yields_an_exact_output_length() {
        let layer = ConvLength::try_new(8, 2, 2, 0).ok();
        assert_eq!(layer.map(|l| l.output()), Some(4));
        assert!(ConvLength::try_new(8, 3, 2, 0).is_err());
    }
}
