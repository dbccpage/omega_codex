//! # Reasoning Engine — Adaptive Proof Search
//!
//! Search and proof infrastructure that selects and composes lambdas
//! adaptively at runtime. Not math operators, not meta-reasoning about
//! the tower — execution infrastructure for finding proofs.
//!
//! `reasoning_category` was moved to `ascent/theory/ontology/` — it describes
//! the category structure of reasoning (ontology), not an engine that runs searches.

pub mod mcts;
pub mod mcts_scheduler;
pub mod proof_mcts;
pub mod proof_state;

pub mod everett_amplifier;
pub mod everett_mcts_bridge;
pub mod reasoning_graph;
pub mod rg_metrics;
pub mod topological_reasoning_map;
pub mod tower_projection;

// Relocated from oe_application/autopoietic/ (Phase 2 Procedural Repair)
pub mod motif_miner;
