//! Rung 3. Succession. One submodule per DAG node or node group; each names its
//! DAG id, the Lean module it mirrors, and the legacy source it was ported from.

// DER-16202 reads these sibling modules. The test target imports the same paths.
// DER-16206 reads the existing excess table and shift sum.
use super::certificate_verifier;
use super::information::change_cost;
use super::own_language;

pub mod regime4_no_return;
pub mod relational_retention;
pub mod naturals;
pub mod additive_reach_containment;
pub mod additive_tensor_completion;
pub mod succession_paths;
pub mod semiring_lumpability;
pub mod finite_carrier_core;
pub mod rejection_reuse;
pub mod relation_laws;
pub mod retention_choices;
pub mod finite_distinction;
pub mod pair_quotient;
pub mod demand_closure;
pub mod history_compression;
pub mod certified_progress;
pub mod finite_process_composition;
pub mod cancellation;
pub mod prefix_endpoint;
pub mod prefix_threads;
pub mod generator_trace;
pub mod primitive_passage;
pub mod sink_totalised;
pub mod simulation_cycle;
pub mod rung_counts;
pub mod two_ness_floor;
pub mod carrying_map;
pub mod path_action;
pub mod path_sum;
pub mod quadratic_path_sum;
pub mod relabel_noether;
pub mod binary_window_cost;
pub mod anonymous_witness_step;
pub mod symmetric_repair_memory;
pub mod finite_host_principles;
pub mod stake_menu_transport;
pub mod trace_and_gluing;
pub mod marked_graph_bounds;
pub mod local_tableau;
pub mod engine_prefix_simulation;
pub mod erasing_reach;
pub mod contract_correspondence;
pub mod forest_cut_potential;
pub mod fibre_radius;
pub mod shift_minimum_bounds;
pub mod box_subdivision;
pub mod modular_digons;
pub mod bloch_decay;
pub mod sat_graph_gadgets;
pub mod binary_tm_clock;
pub mod disjoint_matrix;
pub mod peel_candidate_bounds;
pub mod orbit_calibration;
pub mod dyadic_tower;
pub mod sign_matrix_classification;
pub mod terminal_track;
pub mod cyclotomic_charts;
pub mod refined_mark_pairs;
pub mod tm_projection;
pub mod tm_class_correspondence;
pub mod orbit_edit_clock;
pub mod kleene_deciders;
pub mod kleene_arithmetic;
pub mod canonical_start_word;

/// Checked LGGR C06-C10 correspondence through DER-208.
pub mod lggr_history;
