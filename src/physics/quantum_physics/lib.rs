#![allow(
    clippy::needless_range_loop,
    clippy::should_implement_trait,
    clippy::assign_op_pattern,
    clippy::too_many_arguments,
    clippy::manual_is_multiple_of,
    clippy::doc_overindented_list_items,
    clippy::erasing_op,
    clippy::identity_op,
    clippy::duplicate_mod,
    clippy::chunks_exact_to_as_chunks,
    clippy::same_item_push,
    clippy::type_complexity,
    clippy::useless_vec
)]

// Lets a module name this crate as `engine_quantum_physics::...` from inside the
// library as well as from a test target that includes the same source file.
extern crate self as engine_quantum_physics;

// --- Finite-QM derivation targets (see module doc above) ---
#[path = "foundations/reconstruction/composition_tomography.rs"]
pub mod composition_tomography;
#[path = "verification/derivation_dag_witnesses.rs"]
pub mod derivation_dag_witnesses;

#[path = "measurement/instruments.rs"]
pub mod instruments;
#[path = "gravity/quantum_regge_bridge.rs"]
pub mod quantum_regge_bridge;
#[path = "gravity/regge_walk.rs"]
pub mod regge_walk;
#[path = "foundations/reconstruction/separating_predictions.rs"]
pub mod separating_predictions;

// --- Quantum-foundations source papers, implemented exactly (see
// omega_engine_atlas/coda_atlas/F004_papers/006_finite_qm/finite_quantum_mechanics.md, section 11) ---
#[path = "states/bipartite_operator.rs"]
pub mod bipartite_operator;
#[path = "histories/chain_histories.rs"]
pub mod chain_histories;
#[path = "error_correction/cochain_repair_code.rs"]
pub mod cochain_repair_code;
#[path = "dynamics/coherent_interference.rs"]
pub mod coherent_interference;
#[path = "foundations/reconstruction/complex_structure_selector.rs"]
pub mod complex_structure_selector;
#[path = "channels/difference_transport_channel.rs"]
pub mod difference_transport_channel;
#[path = "foundations/bell/finite_chsh_correlations.rs"]
pub mod finite_chsh_correlations;
#[path = "dynamics/finite_report_dynamics.rs"]
pub mod finite_report_dynamics;
#[path = "dynamics/finite_schrodinger_step.rs"]
pub mod finite_schrodinger_step;
#[path = "foundations/born_rule/frame_function_polytope.rs"]
pub mod frame_function_polytope;
#[path = "obstructions/gauge_cochain_complex.rs"]
pub mod gauge_cochain_complex;
#[path = "foundations/born_rule/gaussian_frame_readout.rs"]
pub mod gaussian_frame_readout;
#[path = "dynamics/graded_path_sum.rs"]
pub mod graded_path_sum;
#[path = "dynamics/heisenberg_picture.rs"]
pub mod heisenberg_picture;
#[path = "dynamics/holonomy_interference.rs"]
pub mod holonomy_interference;
pub use engine_majorana::majorana_fock_algebra;
#[path = "dynamics/mass_phase_embedding.rs"]
pub mod mass_phase_embedding;
#[path = "field_models/meron_source_field.rs"]
pub mod meron_source_field;
#[path = "field_models/meron_time_refinement.rs"]
pub mod meron_time_refinement;
#[path = "matter/pair_exchange_characters.rs"]
pub mod pair_exchange_characters;
#[path = "foundations/reconstruction/pairing_audit.rs"]
pub mod pairing_audit;
#[path = "foundations/contextuality/parity_context_packet.rs"]
pub mod parity_context_packet;
#[path = "foundations/contextuality/pauli_context_table.rs"]
pub mod pauli_context_table;
#[path = "dynamics/phase_averaged_shadow.rs"]
pub mod phase_averaged_shadow;
#[path = "foundations/reconstruction/phase_blind_quotient.rs"]
pub mod phase_blind_quotient;
#[path = "dynamics/population_shadow.rs"]
pub mod population_shadow;
#[path = "foundations/born_rule/power_rule_outcomes.rs"]
pub mod power_rule_outcomes;
#[path = "geometry/quaternion_gauge_shadow.rs"]
pub mod quaternion_gauge_shadow;
#[path = "states/qubit_bloch_map.rs"]
pub mod qubit_bloch_map;
#[path = "histories/relative_state_branching.rs"]
pub mod relative_state_branching;
#[path = "error_correction/repair_capacity.rs"]
pub mod repair_capacity;
#[path = "obstructions/residual_density_calculus.rs"]
pub mod residual_density_calculus;
#[path = "states/sector_conditioning.rs"]
pub mod sector_conditioning;
#[path = "gravity/spin_area_spectrum.rs"]
pub mod spin_area_spectrum;
#[path = "gravity/spin_structure_obstruction.rs"]
pub mod spin_structure_obstruction;
#[path = "foundations/reconstruction/stochastic_unitary_boundary.rs"]
pub mod stochastic_unitary_boundary;
#[path = "error_correction/threshold_repair_certificate.rs"]
pub mod threshold_repair_certificate;
#[path = "dynamics/time_sliced_action_shadow.rs"]
pub mod time_sliced_action_shadow;
#[path = "obstructions/trace_distance_quotient.rs"]
pub mod trace_distance_quotient;
#[path = "geometry/transport_isometry_orbits.rs"]
pub mod transport_isometry_orbits;
#[path = "geometry/u1_gauge_triviality.rs"]
pub mod u1_gauge_triviality;
#[path = "geometry/u1_graph_connection.rs"]
pub mod u1_graph_connection;

// --- Checked conversion to diagnostic scalar values ---
#[path = "entrypoints/engine_bridge.rs"]
pub mod engine_bridge;

// --- Domain face / scaffold modules ---
#[path = "field_models/algebraic_qft.rs"]
pub mod algebraic_qft;
#[path = "matter/anyon.rs"]
pub mod anyon;
#[path = "matter/anyon_model.rs"]
pub mod anyon_model;
#[path = "states/bell_state.rs"]
pub mod bell_state;
#[path = "channels/classical_storage.rs"]
pub mod classical_storage;
#[path = "foundations/reconstruction/carrier_tests.rs"]
pub mod carrier_tests;
#[path = "measurement/classical_structure.rs"]
pub mod classical_structure;
#[path = "channels/completely_positive_map.rs"]
pub mod completely_positive_map;

#[path = "histories/decoherence_functional.rs"]
pub mod decoherence_functional;
#[path = "states/density_matrix.rs"]
pub mod density_matrix;
#[path = "information/entanglement.rs"]
pub mod entanglement;
#[path = "information/entropy.rs"]
pub mod entropy;
#[path = "information/fidelity.rs"]
pub mod fidelity;

#[path = "states/ghz_state.rs"]
pub mod ghz_state;
#[path = "states/hilbert_space.rs"]
pub mod hilbert_space;
#[path = "channels/kraus_operators.rs"]
pub mod kraus_operators;
#[path = "observables/local_operator_algebra.rs"]
pub mod local_operator_algebra;
#[path = "measurement/measurement.rs"]
pub mod measurement;
#[path = "measurement/measurement_update.rs"]
pub mod measurement_update;
#[path = "matter/modular_tensor_category.rs"]
pub mod modular_tensor_category;
#[path = "information/no_cloning.rs"]
pub mod no_cloning;
#[path = "observables/observable.rs"]
pub mod observable;
#[path = "observables/packed_hermitian.rs"]
pub mod packed_hermitian;
#[path = "dynamics/path_integral.rs"]
pub mod path_integral;
#[path = "dynamics/perturbation_theory.rs"]
pub mod perturbation_theory;
#[path = "information/process_matrix.rs"]
pub mod process_matrix;
#[path = "states/purification.rs"]
pub mod purification;
#[path = "channels/quantum_channel.rs"]
pub mod quantum_channel;
#[path = "information/quantum_entropy_cone.rs"]
pub mod quantum_entropy_cone;
#[path = "dynamics/quantum_hamiltonian.rs"]
pub mod quantum_hamiltonian;
#[path = "information/quantum_mutual_information.rs"]
pub mod quantum_mutual_information;
#[path = "information/quantum_relative_entropy.rs"]
pub mod quantum_relative_entropy;
#[path = "states/quantum_state.rs"]
pub mod quantum_state;
#[path = "matter/r_matrix.rs"]
pub mod r_matrix;
#[path = "scattering/s_matrix.rs"]
pub mod s_matrix;
#[path = "scattering/scattering_amplitude.rs"]
pub mod scattering_amplitude;
#[path = "channels/stinespring_dilation.rs"]
pub mod stinespring_dilation;
#[path = "states/superselection_sector.rs"]
pub mod superselection_sector;
#[path = "computing/teleportation.rs"]
pub mod teleportation;
#[path = "computing/topological_quantum_computing.rs"]
pub mod topological_quantum_computing;
#[path = "error_correction/toric_code.rs"]
pub mod toric_code;
#[path = "dynamics/unitary_operator.rs"]
pub mod unitary_operator;
#[path = "states/w_state.rs"]
pub mod w_state;


// Exact finite quantum mechanics uses the same canonical crate interface.
#[path = "histories/branch_finegraining.rs"]
pub mod branch_finegraining;
#[path = "foundations/born_rule/busch_effects.rs"]
pub mod busch_effects;
#[path = "dynamics/cancellation_certificates.rs"]
pub mod cancellation_certificates;
#[path = "foundations/reconstruction/commutator.rs"]
pub mod commutator;
#[path = "observables/commuting_observables.rs"]
pub mod commuting_observables;
#[path = "states/composition_tensor_mub.rs"]
pub mod composition_tensor_mub;
#[path = "foundations/contextuality/contextuality_obstruction.rs"]
pub mod contextuality_obstruction;
#[path = "dynamics/continuous_time_locality_limit.rs"]
pub mod continuous_time_locality_limit;

#[path = "channels/cptp_channels_stinespring.rs"]
pub mod cptp_channels_stinespring;
#[path = "dynamics/dynamics.rs"]
pub mod dynamics;
#[path = "foundations/reconstruction/dynamics_dichotomy.rs"]
pub mod dynamics_dichotomy;
#[path = "geometry/embedding_relativity.rs"]
pub mod embedding_relativity;
#[path = "histories/everett.rs"]
pub mod everett;
#[path = "channels/exact_channel.rs"]
pub mod exact_channel;


#[path = "entrypoints/exact_token.rs"]
pub mod exact_token;
#[path = "obstructions/qddc.rs"]
pub mod qddc;
#[path = "computing/grover.rs"]
pub mod grover;
#[path = "refinement/growth_refinement.rs"]
pub mod growth_refinement;
#[path = "foundations/reconstruction/heisenberg_representation_uniqueness.rs"]
pub mod heisenberg_representation_uniqueness;
#[path = "representations/higher_dim.rs"]
pub mod higher_dim;
#[path = "many_body/lattice_gauge_manybody_benchmark.rs"]
pub mod lattice_gauge_manybody_benchmark;
#[path = "representations/mub.rs"]
pub mod mub;
#[path = "foundations/bell/no_signalling.rs"]
pub mod no_signalling;
#[path = "observables/pauli.rs"]
pub mod pauli;
#[path = "computing/phase_estimation.rs"]
pub mod phase_estimation;
#[path = "error_correction/product_defect_bound.rs"]
pub mod product_defect_bound;
#[path = "foundations/bell/quantum_correlation.rs"]
pub mod quantum_correlation;
#[path = "dynamics/quantum_walk.rs"]
pub mod quantum_walk;
#[path = "refinement/refinement_subsystem_tower.rs"]
pub mod refinement_subsystem_tower;
#[path = "dynamics/richardson.rs"]
pub mod richardson;
#[path = "computing/shor.rs"]
pub mod shor;
#[path = "error_correction/stabilizer_code_distance.rs"]
pub mod stabilizer_code_distance;
#[path = "measurement/tomography.rs"]
pub mod tomography;

#[path = "refinement/tower_topological_completion.rs"]
pub mod tower_topological_completion;
#[path = "verification/tower_walk_validator.rs"]
pub mod tower_walk_validator;

#[path = "representations/wigner.rs"]
pub mod wigner;

// Re-export core types and algorithms
pub use branch_finegraining::*;
pub use busch_effects::*;
pub use cancellation_certificates::*;
pub use commutator::{
    audit_commutator_obstruction_d3, discrete_momentum_d3, discrete_position_d3,
    verify_trace_cyclicity_d3, CommutatorObstructionReport,
};
pub use composition_tensor_mub::*;
pub use cptp_channels_stinespring::*;
pub use density_matrix::ExactDensityMatrix;
pub use dynamics_dichotomy::*;
pub use fidelity::*;
pub use growth_refinement::*;
pub use mub::MubSystem;
pub use process_matrix::*;
pub use tomography::{
    state_bell_d4, state_cyclotomic_coherence_d3, state_ground_d2, state_ground_d3,
    state_ground_d4, state_magic_d3, state_maximally_mixed_d3, state_mixed_d4,
    state_mixed_rational_d3, state_superposition_d2, state_superposition_d3,
    state_superposition_d4, ExactStateTomographerSystem, MubTomographyProbabilities,
    MubTomographyProbabilitiesD4,
};
pub use engine_functional::operator_theory::trace_norm_certificate::sign_certificate_from_spectrum;
pub use engine_functional::operator_theory::trace_norm_certificate::sign_from_spectrum;
pub use engine_functional::operator_theory::trace_norm_certificate::trace_distance;
pub use engine_functional::operator_theory::trace_norm_certificate::SignCertificate;
pub use engine_functional::operator_theory::trace_norm_certificate::TraceNormCertificate;
pub use engine_functional::operator_theory::trace_norm_certificate::TraceNormError;
pub use wigner::{state_ground_d5, state_magic_d5, DiscreteWignerSystemD5};

#[path = "many_body/adaptive_integrator.rs"]
pub mod adaptive_integrator;
#[path = "geometry/complex_realification.rs"]
pub mod complex_realification;
#[path = "foundations/bell/composition_quantum_bound.rs"]
pub mod composition_quantum_bound;
#[path = "measurement/exact_instrument.rs"]
pub mod exact_instrument;

#[path = "measurement/instrument_repeatability.rs"]
pub mod instrument_repeatability;
#[path = "foundations/born_rule/phase_readout.rs"]
pub mod phase_readout;
#[path = "foundations/reconstruction/projective_preservers.rs"]
pub mod projective_preservers;
#[path = "many_body/signed_sampling.rs"]
pub mod signed_sampling;
#[path = "obstructions/trace_observer_certificate.rs"]
pub mod trace_observer_certificate;

#[path = "states/ancilla_capacity.rs"]
pub mod ancilla_capacity;


#[path = "foundations/contextuality/kochen_specker.rs"]
pub mod kochen_specker;



#[path = "information/norm_approximation_frontier.rs"]
pub mod norm_approximation_frontier;

#[path = "foundations/reconstruction/operational_axiom_selection.rs"]
pub mod operational_axiom_selection;

#[path = "field_models/meron_spatial_source.rs"]
pub mod meron_spatial_source;
#[path = "foundations/bell/tensor_commuting_correlation_frontier.rs"]
pub mod tensor_commuting_correlation_frontier;

#[path = "foundations/bell/finite_bell_extension.rs"]
pub mod finite_bell_extension;
#[path = "foundations/bell/finite_bell_preparation.rs"]
pub mod finite_bell_preparation;
#[path = "matter/pauli_spin_statistics_graph.rs"]
pub mod pauli_spin_statistics_graph;
#[path = "verification/quantum_import_finite_maps.rs"]
pub mod quantum_import_finite_maps;
#[path = "gravity/regge_gravity_ghz_chern_finite_maps.rs"]
pub mod regge_gravity_ghz_chern_finite_maps;
#[path = "channels/cptp_trajectory_verifier.rs"]
pub mod cptp_trajectory_verifier;
#[path = "gravity/finite_spinfoam.rs"]
pub mod finite_spinfoam;
#[path = "gravity/simplicial_entropy_schedule.rs"]
pub mod simplicial_entropy_schedule;

// --- Consolidated finite-QM suite, campaigns, domain, and entrypoints ---
#[path = "api.rs"]
pub mod api;
#[path = "foundations/born_rule/born_effect_valuation.rs"]
pub mod born_effect_valuation;
#[path = "foundations/born_rule/born_hermitian_valuation.rs"]
pub mod born_hermitian_valuation;
#[path = "entrypoints/bridge.rs"]
mod bridge;
#[path = "verification/campaigns/mod.rs"]
pub mod campaigns;
#[path = "verification/causal_prices.rs"]
pub mod causal_prices;
#[path = "entrypoints/cli.rs"]
pub mod cli;
#[path = "dynamics/discrete_time_stone.rs"]
pub mod discrete_time_stone;
#[path = "verification/domain_checks.rs"]
pub mod domain;
#[path = "information/entropy_bounds.rs"]
pub mod entropy_bounds;
#[path = "information/entropy_solver.rs"]
pub mod entropy_solver;
#[path = "entrypoints/mod.rs"]
pub mod entrypoints;
#[path = "verification/evidence_routes.rs"]
pub mod evidence_routes;
#[path = "gravity/finite_spinfoam_suite.rs"]
pub mod finite_spinfoam_suite;
#[path = "representations/finite_wigner.rs"]
pub mod finite_wigner;
#[path = "verification/finite_witness.rs"]
pub mod finite_witness;

#[path = "foundations/reconstruction/hilbert_lift_completion.rs"]
pub mod hilbert_lift_completion;
#[path = "foundations/reconstruction/inner_product_uniqueness.rs"]
pub mod inner_product_uniqueness;
#[path = "verification/legacy_suites.rs"]
pub mod legacy_suites;
#[path = "verification/observer_functor.rs"]
pub mod observer_functor;
#[path = "verification/obstruction_calc.rs"]
pub mod obstruction_calc;
#[path = "verification/packet_protocol.rs"]
pub mod packet_protocol;
#[path = "verification/qm_suite.rs"]
pub mod qm_suite;
#[path = "verification/quantum_packet.rs"]
pub mod quantum_packet;
#[path = "verification/report_fiber.rs"]
pub mod report_fiber;
#[path = "gravity/simplicial_grav.rs"]
pub mod simplicial_grav;
#[path = "verification/suites.rs"]
pub mod suites;
#[path = "verification/textbook_problems.rs"]
pub mod textbook_problems;
#[path = "verification/tower_walk.rs"]
pub mod tower_walk;


pub use engine_functional::group_parameter as group_parameter;
pub use qm_suite::{
    run_finite_qm_verification_suite, DensityOperator, FiniteQmSuiteReport, QmError,
};

pub mod qm {
    pub use crate::api;
    pub use crate::born_effect_valuation;
    pub use crate::born_hermitian_valuation;
    pub(crate) use crate::bridge;
    pub use crate::campaigns;
    pub use crate::causal_prices;
    pub use crate::cli;
    pub use crate::discrete_time_stone;
    pub use crate::domain;
    pub use crate::entropy_bounds;
    pub use crate::entropy_solver;
    pub use crate::entrypoints;
    pub use crate::evidence_routes;
    pub use crate::exact_token;
    pub use crate::finite_spinfoam_suite as finite_spinfoam;
    pub use crate::finite_wigner;
    pub use crate::finite_witness;
    pub use engine_functional::group_parameter as group_param;
    pub use crate::hilbert_lift_completion;
    pub use crate::inner_product_uniqueness;
    pub use crate::legacy_suites;
    pub use crate::observer_functor;
    pub use crate::obstruction_calc;
    pub use crate::packet_protocol;
    pub use crate::qm_suite::{
        run_finite_qm_verification_suite, DensityOperator, FiniteQmSuiteReport, QmError,
    };
    pub use crate::quantum_packet;
    pub use crate::report_fiber;
    pub use crate::simplicial_grav;
    pub use crate::suites;
    pub use crate::textbook_problems;
    pub use crate::tower_walk;
    pub use algebraic_fields::u1_phase_completion;
}


// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteHilbertPower { qubits: u32, dimension: u64 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HilbertPowerError { Empty, Overflow }

// Origin: code/rust/src/engine/engine_quantum_physics/src/lib.rs
// Claim: urn:omega:crates_rs:omega-quantum-physics:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HilbertPowerError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HilbertPowerError {}

impl FiniteHilbertPower {
    /// Dimension of `(C^2) tensor n` is `2^n`.
    pub fn try_new(qubits: u32) -> Result<Self, HilbertPowerError> {
        if qubits == 0 || qubits >= 64 {
            return Err(if qubits == 0 { HilbertPowerError::Empty } else { HilbertPowerError::Overflow });
        }
        let dimension = 1u64.checked_shl(qubits).ok_or(HilbertPowerError::Overflow)?;
        Ok(Self { qubits, dimension })
    }

    pub fn dimension(&self) -> u64 { self.dimension }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod hilbert_power_checks {
    use super::*;

    #[test]
    fn two_qubits_have_dimension_four() {
        let space = FiniteHilbertPower::try_new(2);
        assert!(matches!(space, Ok(s) if s.dimension() == 4));
    }

    #[test]
    fn zero_qubits_are_refused() {
        assert!(matches!(FiniteHilbertPower::try_new(0), Err(HilbertPowerError::Empty)));
    }
}

#[path = "information/state_trace_distance.rs"]
pub mod state_trace_distance;
#[path = "information/spectrum_entropy_comparison.rs"]
mod spectrum_entropy_comparison;
