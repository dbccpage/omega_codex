//! Exact finite quantum-mechanics checks over `Q` and `Q(i)`: state discrimination,
//! trace-norm inequalities, partial-transpose witnesses, rational unitaries, and the
//! Trotter response matrix. AuthorityEffect: None.
//!
//! Port of `code/python/src/wdp/quantum_supplements/` (2026-11-12), plus
//! `scripts/trotter_characteristic_polynomials.py`, which the stray shim
//! `code/trotter_characteristic_polynomials.py` forwards to; it is ported into
//! [`trotter_poly`]. Each module's doc comment names its Python source, what changed,
//! and any legacy Rust it adapts. Python's float and bool rejection is enforced by the
//! types: all scalars are `BigRational` or Gaussian pairs of them.
//!
//! Python module to Rust module:
//! - `linalg_utils` -> [`linalg_utils`] (plus [`core`] for the scalar and refusal types)
//! - `trace_norm_inequalities` -> [`trace_norm_inequalities`]
//! - `spectral_projectors` -> [`spectral_projectors`]
//! - `born_rule_bounds` -> [`born_rule_bounds`]
//! - `state_discrimination` -> [`state_discrimination`]
//! - `entanglement_witness` -> [`entanglement_witness`]
//! - `capacity_bounds` -> [`capacity_bounds`]
//! - `unitary_dynamics`, `unitary_reach` -> [`unitary_dynamics`]
//! - `amplitude_bridge` -> [`amplitude_bridge`]
//! - `toric_syndrome` -> [`toric_syndrome`]
//! - `trotter_poly` -> [`trotter_poly`]
//! - `car_response`, `frame_rigidity`, `hermitianization`, `interference`,
//!   `phase_boundary`, `state_effect`, `trotter_filter` -> [`small_checks`]
//!
//! Most spectral computations are limited to diagonal matrices and 2x2 matrices with a
//! rational discriminant, as in the Python; other inputs are refused, not approximated.

pub mod amplitude_bridge;
pub mod born_rule_bounds;
pub mod capacity_bounds;
pub mod core;
pub mod entanglement_witness;
pub mod linalg_utils;
pub mod small_checks;
pub mod spectral_projectors;
pub mod state_discrimination;
pub mod toric_syndrome;
pub mod trace_norm_inequalities;
pub mod trotter_poly;
pub mod unitary_dynamics;

pub use self::core::{q, qi, GMatrix, Gq, Outcome, Refusal, RefusalCode, Q};
pub use amplitude_bridge::{
    half_exponent_obstruction, holonomy_gauge_invariant, quad_readout, quartic_readout,
    unit_phase, unit_square_root, verify_exponentiation_obstruction, HalfExponentObstruction,
};
pub use born_rule_bounds::{
    evaluate_born_difference, verify_readout_nonselection, BornDifferenceReport,
    NonselectionWitness,
};
pub use capacity_bounds::{
    holevo_difference_bounds, phase_pigeonhole_conflict, HolevoBoundReport, PigeonholeConflict,
};
pub use entanglement_witness::{
    construct_entanglement_witness, partial_transpose_b, verify_entanglement_witness,
    EntanglementWitness, EntanglementWitnessCertificate,
};
pub use linalg_utils::{
    gmat_add, gmat_dagger, gmat_eye, gmat_frobenius_sq, gmat_is_density_matrix,
    gmat_is_hermitian, gmat_is_psd, gmat_mul, gmat_scale, gmat_sub, gmat_trace, gmat_zeros,
};
pub use small_checks::{
    evaluate_sorkin_i3, sorkin_i3_from_amplitudes, verify_frame_rigidity,
    verify_orthogonal_basis, verify_phase_boundary_telescoping, verify_sesquilinear_symmetry,
    verify_state_effect_readout, verify_trotter_pair_normalization,
};
pub use spectral_projectors::{
    spectral_projector_difference, verify_davis_kahan_bound, ProjectorDifferenceReport,
};
pub use state_discrimination::{
    compute_helstrom_bound, verify_helstrom_certificate, HelstromCertificate,
};
pub use toric_syndrome::{compute_toric_syndrome_dimension, ToricCodeCount};
pub use trace_norm_inequalities::{
    apply_cptp_channel, schatten_1_norm_hermitian, schatten_2_norm_sq,
    verify_cptp_contractivity, verify_orthogonal_additivity, ContractivityReport,
    TraceNormAdditivityReport,
};
pub use trotter_poly::{
    compute_exact_response_matrix, evaluate_trotter_m1_dimension, TrotterResponse,
};
pub use unitary_dynamics::{
    check_ray_reachability, discrete_unitary_orbit, pythagorean_unitary_2x2,
    verify_two_squares_reachability, ReachabilityCertificate,
};
