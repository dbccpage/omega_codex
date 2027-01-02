//! The Alpha Engine: a Rust implementation of the Paper 6 harness.
//!
//! `AuthorityEffect: None.` The harness, its paper and its Python reference live
//! in `omega_engine_ppo/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/`
//! (called "the harness" below). This crate separates the three phases,
//! **proposal**, **evaluation** and **authorization**, and makes every refusal
//! visible at the phase boundary, using only the sealed derivation's own events,
//! observations, candidate grammar and refusal discipline.
//!
//! It has no kernel of its own. Events, regime, admission, replay,
//! certification, separability, isomorphism and the candidate items are the
//! shared kernel's, `omega_wdp::primitives` (2026-11-12; before that this crate
//! carried a private copy in `kernel.rs` and `observe.rs`). What lives here is
//! the harness: the narrow two-item grammar, the three phases, the claim gate,
//! the proposal pipeline and the receipt.
//!
//! It is cross-checked against the committed Python receipt, carried here as
//! `src/receipts/alpha_engine_receipt.json` (a byte twin of the harness's
//! `evidence/alpha_engine_receipt.json`). It is not a proved equivalent of
//! 19L57G1 `code/derivation/` or of the harness's `alpha_engine` package. A
//! green build is a local receipt, not a proof of an unverified mathematical
//! payload.
//!
//! # Day one
//!
//! From `omega_engine/crates_rs`:
//!
//! ```text
//! cargo test -p alpha_engine            # unit tests + the byte cross-check (tests/alpha_engine/crosscheck.rs)
//! cargo run -p alpha_engine -- run      # emit the demonstration receipt
//! cargo run -p alpha_engine -- verify   # assert the Rust receipt equals the Python one (LF-normalized)
//! cargo run -p alpha_engine -- propose "does the seed prove the theory of everything?"
//! ```
//!
//! The core depends only on `omega_wdp` for its kernel. The web view and the
//! real language-model backend are opt-in features.
//!
//! # The proposal pipeline
//!
//! `alpha propose [--reading L|F] [--proposer mock|api] [--license NAME] TEXT`
//! drives one proposal through propose, evaluate, (license), refuse and replay,
//! and prints a machine-readable transcript:
//!
//! | Proposal | Outcome |
//! | --- | --- |
//! | a cosmic claim ("theory of everything") | **REFUSED** by the claim gate; regime inert |
//! | a plain unary mark, **no** `--license` | evaluated, **not applied**; authorization is a separate phase |
//! | a plain unary mark, `--license operator` | **applied**, requirement separated, replay verified |
//! | "just pick the best class" | **REFUSED**; every tied class is retained; a pick is a view |
//! | "use a ternary form" (arity 3) | **REFUSED**; outside the declared grammar |
//!
//! The proposer, mock or a real model, sits only in the proposal slot. It never
//! evaluates, licenses or mutates a regime. A real model's output is untrusted
//! text, graded or refused exactly like the mock's.
//!
//! # Features
//!
//! ```text
//! cargo run -p alpha_engine --features web -- serve 127.0.0.1:8787
//! cargo run -p alpha_engine --features real_api -- propose --proposer api "does this seed prove all of physics?"
//! ```
//!
//! `real_api` calls an OpenRouter chat model through `omega_woland` and reads
//! `OPENROUTER_API_KEY` from the environment or from `.env` beside this crate's
//! `Cargo.toml` (covered by the repository `.gitignore`); the key is never
//! printed. `ALPHA_MODEL` (default `openai/gpt-4o-mini`) is optional. A real
//! call leaves the machine and costs money; ask before running one. Replay and
//! determinism cover the evaluation only; the model call lives at the untrusted
//! boundary, logged, outside the replay.
//!
//! # What it will not do
//!
//! Change a regime on a proposal, invent an object-language demand, auto-apply a
//! unique minimum, break a tie, or treat a model ranking as a cost measure.
//! Those lines stop here as they stop in the harness's `paper.md` (section 6).

pub mod branch;
pub mod candidates;
pub mod claim_gate;
pub mod engine;
pub mod grades;
pub mod iso;
pub mod jsonfmt;
pub mod pipeline;
pub mod proposer;
pub mod receipt;

#[cfg(feature = "web")]
pub mod web;

/// The committed Python receipt, embedded for the byte-for-byte cross-check.
pub const PYTHON_RECEIPT: &str = include_str!("receipts/alpha_engine_receipt.json");
