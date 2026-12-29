//! Port of the Python tests that exercise `po` and `gauge_selection`
//! (code/python/tests/{unit,integration,e2e,mutation}). Float and bool
//! injection tests have no Rust counterpart: those inputs do not type-check.

#[path = "po/e2e.rs"]
mod e2e;
#[path = "po/finite_signature.rs"]
mod finite_signature;
#[path = "po/integration.rs"]
mod integration;
#[path = "po/mutation.rs"]
mod mutation;
#[path = "po/projection_fibers.rs"]
mod projection_fibers;
#[path = "po/two_mark_receipt.rs"]
mod two_mark_receipt;
#[path = "po/unit.rs"]
mod unit;
