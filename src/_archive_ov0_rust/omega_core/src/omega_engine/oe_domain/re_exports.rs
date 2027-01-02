//! Consolidated re-exports for oe_domain layer.
//!
//! Groups tower lambda shims by source: L029 (Homological Algebra),
//! L084 (Internal Logic), L096 (Type Systems), L161 (Structured Categories).

// --- L029: Homological Algebra ---

pub mod omega_engine_k1_invariant {
    pub use crate::ascent::algebra::lambdas::l028::invariant::*;
}
pub mod omega_engine_mcts {
    pub use crate::ascent::engine::reasoning::mcts::*;
}
pub mod omega_engine_proof_mcts {
    pub use crate::ascent::engine::reasoning::proof_mcts::*;
}
pub mod proof_state {
    pub use crate::ascent::engine::reasoning::proof_state::*;
}
pub mod propagator {
    pub use crate::ascent::lambdas::l028::propagator::*;
}
pub mod reasoning_category {
    /// Formally describes the category structure of reasoning:
    /// objects = reasoning states, morphisms = inference steps.
    /// This is Ontology, not an Engine — it defines what the reasoning IS,
    /// not the search strategy used to compose it.
    pub use crate::ascent::theory::ontology::reasoning_category::*;
}
pub mod reasoning_graph {
    pub use crate::ascent::engine::reasoning::reasoning_graph::*;
}
pub mod omega_engine_toc {
    pub use crate::omega_engine::oe_infrastructure::toc_engine::*;
}
pub mod topological_reasoning_map {
    pub use crate::ascent::engine::reasoning::topological_reasoning_map::*;
}
pub mod omega_engine_lefschetz_thimble {
    pub use crate::ascent::lambdas::l023::lefschetz_thimble::*;
}
pub mod omega_engine_coboundary {
    pub use crate::ascent::lambdas::l028::coboundary::*;
}

// --- L084: Type Verification (relocated by audit) ---
// Engine files → engine/pipeline/
pub mod omega_engine_curator {
    pub use crate::ascent::engine::pipeline::acceptance_gate::*;
}
pub mod constructor_verdict {
    pub use crate::ascent::theory::metas::meta_18::constructor_verdict::*;
}
pub mod derived_verdict {
    pub use crate::ascent::theory::metas::meta_32::derived_verdict::*;
}
pub mod omega_engine_domain_rules {
    pub use crate::ascent::theory::metas::meta_09::domain_rules::*;
}
pub mod omega_engine_sieve {
    pub use crate::ascent::engine::pipeline::epistemic_sieve::*;
}
pub mod omega_engine_thermodynamic_gate {
    pub use crate::ascent::engine::pipeline::thermodynamic_gate::*;
}

// --- L096: Type Systems ---

pub mod omega_engine_physics {
    pub use crate::ascent::lambdas::l096::physics_domain::*;
}

// --- L161: Structured Categories ---

pub mod agent_functor {
    pub use crate::ascent::lambdas::l161::agent_functor::*;
}
pub mod agent_parser {
    pub use crate::ascent::lambdas::l161::agent_parser::*;
}
pub mod dsl_gen {
    pub use crate::ascent::lambdas::l161::dsl_gen::*;
}
pub mod family_category {
    pub use crate::ascent::lambdas::l161::family_category::*;
}
pub mod family_parser {
    pub use crate::ascent::lambdas::l161::family_parser::*;
}
pub mod omega_engine_fitness {
    pub use crate::ascent::lambdas::l161::fitness::*;
}
pub mod omega_engine_forge {
    pub use crate::ascent::lambdas::l161::forge::*;
}
pub mod omega_engine_genealogy {
    pub use crate::ascent::lambdas::l161::genealogy::*;
}
pub mod iterative_drop {
    pub use crate::ascent::lambdas::l161::iterative_drop::*;
}
pub mod registry {
    pub use crate::ascent::lambdas::l161::lambda_registry::*;
}
pub mod lean4_bridge {
    pub use crate::ascent::lambdas::l161::lean4_bridge::*;
}
pub mod manifest {
    pub use crate::ascent::lambdas::l161::manifest::*;
}
pub mod meta_skill_nat_trans {
    pub use crate::ascent::lambdas::l161::meta_skill_nat_trans::*;
}
pub mod morphism_dsl {
    pub use crate::ascent::lambdas::l161::morphism_dsl::*;
}
pub mod morphism_registry {
    pub use crate::ascent::lambdas::l161::morphism_registry::*;
}
pub mod omega_engine_morphism {
    pub use crate::ascent::lambdas::l161::prompt_morphism::*;
}
pub mod session {
    pub use crate::ascent::lambdas::l161::session::*;
}
pub mod skill_representation {
    pub use crate::ascent::lambdas::l161::skill_representation::*;
}
pub mod omega_engine_solve_router {
    pub use crate::ascent::lambdas::l161::solve_router::*;
}
pub mod unified_registry {
    pub use crate::ascent::lambdas::l161::unified_registry::*;
}
