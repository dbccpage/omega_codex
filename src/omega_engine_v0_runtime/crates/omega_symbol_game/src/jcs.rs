//! The bounded JSON byte screen shared with omega_woland and omega_policy.
//! The context seam admits request bodies through `admit` (ticket EC-09a).
//! AuthorityEffect: None.

include!("../../../../../omega_engine/crates_rs/jcs_subset.rs");

/// Limits for a computation-context request body. A verify request carries a
/// full certificate: at the reference caps that is 2^12 fixed rows and 2^10
/// adaptive rows, each a small object, so the node cap sits above 24,576.
pub(crate) const CONTEXT_LIMITS: Limits = Limits {
    max_bytes: 1_048_576,
    max_depth: 8,
    max_nodes: 32_768,
};

/// Verification also carries the generated certificate. With twelve 256-bit
/// rational prices, each subset sum has at most 3,076 numerator bits and
/// 3,072 denominator bits (under 1,856 text bytes). Allowing 2 KiB per row for
/// all 5,120 fixed/adaptive rows plus the 1 MiB solve input stays below 16 MiB.
/// Keep solve admission at 1 MiB: increasing both limits together would let a
/// larger solve input consume the space reserved for its certificate.
pub(crate) const CONTEXT_VERIFY_LIMITS: Limits = Limits {
    max_bytes: 16 * 1024 * 1024,
    ..CONTEXT_LIMITS
};
