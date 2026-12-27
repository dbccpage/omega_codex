//! Full modular NF-IR subsystem (`NF-16`, `NF-34`).
//!
//! Organizes the four-layer NF-IR pipeline and its supporting exact value and
//! pure-integer PRNG modules:
//! - [`value`]: Python-compatible JSON value equality and rendering (zero floats).
//! - [`prng`]: Pure-integer MT19937 matching CPython `random.Random(int)`.
//! - [`kernel`]: WDP/OBNF witness micro-kernel + `decode_from_finite` (`NF-16`).
//! - [`subsumption`]: 13-arrow poset, law checker, and dead-check elimination.
//! - [`wiring`]: 7-level terminal severity semilattice, DAG evaluation, and
//!   pure-`std` SHA-256 Merkle loss-chain custody.
//! - [`lowering`]: Fail-closed guard lowering, SQLite trigger DDL compilation,
//!   seeded counterexample fixture synthesis, and strict scalar lowering.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

pub mod kernel;
pub mod lowering;
pub mod prng;
pub mod subsumption;
pub mod value;
pub mod wiring;

pub use kernel::{
    decode_from_finite, evaluate_fds_via_kernel, evaluate_kernel, evaluate_nf_kernel,
    evaluate_nf_kernel_with, lower_coda_mur_to_kernel_spec, lower_fd_to_kernel_spec,
    ordered_union, CollapsedImage, ConstructiveWitnessPair, KernelEvaluationReceipt, KernelSpec,
    LawMode, NFKernelSpec, Row,
};
pub use lowering::{
    compile_to_python_decorator, compile_to_sqlite_triggers, lower_kernel_to_python_guard,
    lower_kernel_to_sqlite_trigger, lower_scalar, lower_to_python_guard, lower_to_sqlite_trigger,
    parse_int_scalar, sanitize_ident, synthesize_counterexample_fixtures, LoweredDecoratorReceipt,
    LoweredGuard, ScalarTerm, SpecOrNode, SqliteLoweredBundle, SynthesizedCounterexampleFixture,
    DEFAULT_LOWERED_PRODUCER_IDENTITY, DEFAULT_TABLE_NAME,
};
pub use prng::SeededMt19937;
pub use subsumption::{
    canonical_subsumption_arrows, run_kernel_pipeline_with_dce, subsumes_contract,
    subsumes_kernel_spec, verify_subsumption_poset_laws, ElidedCheckRecord, SubsumptionArrow,
    SubsumptionLattice, SubsumptionOptimizationReceipt,
};
pub use value::{str_list_repr, str_repr, str_tuple_repr, truthy, tuple_repr, val_eq, val_repr, val_str};
pub use wiring::{
    evaluate_wiring_dag, evaluate_wiring_sequence, guard_pass, is_admitted_terminal,
    is_admitted_terminal_name, join_canonical_terminal_names, join_canonical_terminals, leaf_pass,
    par_passes, seq_passes, terminal_severity_rank, terminal_severity_rank_name,
    verify_merkle_loss_chain, MerkleLossChainEntry, NFWiringNode, WiringEvaluationReceipt,
    WiringNode, DEFAULT_PRODUCER_IDENTITY, TERMINAL_SEVERITY_NAMES, TERMINAL_SEVERITY_ORDER,
};
