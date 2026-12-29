//! Genuinely-new exact-arithmetic layer (no equivalent in our crates), ported
//! from the upstream Apache-2.0 Python `math/` and `python/` modules.
#[path = "exact_algebraic_field.rs"]
pub mod algebraic_field;
#[path = "exact_cyclotomic.rs"]
pub mod cyclotomic;
#[path = "exact_f4.rs"]
pub mod f4;
#[path = "exact_interval.rs"]
pub mod interval;
#[path = "exact_real_algebraic_number.rs"]
pub mod real_algebraic_number;
