//! Exact engine for the classical-action wave residuals. Source: Lohmiller and Slotine,
//! "On computing quantum waves exactly from classical action", Proc. R. Soc. A 482: 20250413
//! (2026), doi:10.1098/rspa.2025.0413, Lemma 3.1 and Theorem 3.2. Version read: the published
//! article as recorded in dag/derivations/evidence/classical_action_wave.
//!
//! It reproduces the flags of 12 of the 27 Python checks (the 12 listed in
//! dag/derivations/evidence/least_action/classical_action_wave_engine) from hand-derived derivative tables:
//! generators, a derivation table and rewrite relations over exact rationals. It is not a
//! general simplifier. Admission E-PRES: a presentation stands for a real function; that it
//! is realized by the intended function is supplied, not proved. Admission E-NOTPORTED is a
//! scope exclusion (layer null, OPEN): the checks below are not reproduced here. See
//! dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.
//!
//! Layers: `laurent` (bounded exact arithmetic, rewriting, derivations), `wave` (presentation
//! drafts, validation, the validated type, residuals), `cases` (the 12 cases and the runner),
//! the mutation campaign recorded in mutation_receipt.json is the test tests/mutation_campaign.rs.
//!
//! Python checks not ported, with reasons:
//! * identity_1d, identity_3d: arbitrary functions a, phi, V; already proved in
//!   fm/lean/Math/Analysis/ClassicalActionWave.lean (the engine tests the same identity on each case).
//! * gaussian_density_is_path_integral_2_6, constant_start_density_is_path_integral_2_6:
//!   definite integrals along paths and an exponential of an integral.
//! * composed_time_chain_rule: arbitrary functions R and T.
//! * spreading_gaussian_solves_schrodinger, spreading_gaussian_peak_decays: complex
//!   square roots of a complex quantity and an absolute value.
//! * step_printed_system_has_no_solution, step_corrected_flux_still_no_solution,
//!   step_textbook_coefficients, step_evanescent_real_amplitudes_fail: sp.solve of linear
//!   systems with symbolic coefficients (a polynomial elimination, not a zero test).
//! * the two Example 3.7 reflection-branch checks: trigonometric sum-to-product identities
//!   beyond s^2 + c^2 = 1.
//! * quaternion_exp_closed_form, quaternion_chain_rule_fails: quaternion arithmetic and the
//!   exponential of a quaternion.

pub mod cases;
pub mod laurent;
pub mod wave;

pub use cases::{all_reports, run_case, CaseDraft, CaseReport, CaseSpec, Kind};
pub use laurent::{Derivations, EvalError, Mono, Poly, PresentationError, Rewrites, Rule, Verdict};
pub use wave::{residuals, Assignment, Presentation, Residuals, ValidatedPresentation};
