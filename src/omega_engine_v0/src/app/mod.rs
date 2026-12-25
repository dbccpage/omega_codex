//! Layer 2 (Application): outbound ports and the White Barn pipeline in
//! house order (`barn` host admission -> Hella intake/`entryway` ->
//! `forge` Begemot/Koroviev/Woland -> `sieve` -> gardens/immune).
//! The 22 employees and their model assignments live in
//! `crate::domain::retinue`; every run's conversation is custody-bound
//! into the trace and rendered to `narrative.md`/`Novella.md`.
//!
//! Depends only on `crate::domain`, `crate::symbol_wire`, `crate::white_barn`,
//! and `crate::signed`. Zero external crates, zero network/disk I/O.
//! AuthorityEffect is always None.
//!
//! Ownership inventory (R17). Canonical in this crate: domain gate/status/
//! budget/state/stage_graph/roster, verification checkers, opposition,
//! PromptGeometryV2, app stages 1-4. Temporary duplicates, retirement owed
//! in shell-thinning slices (not deleted before behavior is accounted):
//! Python `experiments/nvidia/omega_engine/` (state/controller/verifiers/
//! roster/gate.py) remains authoritative for the Python shell; the Rust
//! gate crate under `experiments/nvidia/omega_engine/gate/` duplicates
//! `domain::gate`; interim bounded `Rat` duplicates canonical
//! `src/omega_engine/number_theory/rational.rs` (`Rational = BigRational`, external
//! deps bar it from this zero-dependency crate; `code/rust/math` copy
//! unreconciled); legacy `white_barn` pipeline coexists with app stages.
//! The `measure` duplicated-constructions count is scoped to this crate's
//! reconstruction accounting; it is not an estate-wide zero-duplication
//! proof.

pub mod barn;
pub mod controller;
pub mod entryway;
pub mod fake;
pub mod forge;
pub mod gardens;
pub mod immune;
pub mod narrative;
pub mod ports;
pub mod sieve;

pub const AUTHORITY_EFFECT: Option<&'static str> = None;
