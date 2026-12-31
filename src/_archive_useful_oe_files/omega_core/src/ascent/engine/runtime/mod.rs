//! # Runtime — The Reasoning Engine
//!
//! 9 system services implementing the categorical operating system.
//! Pipeline: input → domain → route → colimit → limit → reason → verify → output

pub mod domain_registry;
pub mod input_manager;
pub mod orchestrator;
pub mod output_engine;
pub mod reasoning_trace;
pub mod router;
pub mod verifier;

// Runtime-specific types (describe execution concepts)
pub mod meta_routing;
pub mod registry_wiring;
pub mod routing_meta;
pub mod verification_consistency;

// Services (relocated from lambdas by audit 2026-03-16)
pub mod embedding;

// Relocated from oe_application/autopoietic/ (Phase 2 Procedural Repair)
pub mod genesis;
pub mod intern;
pub mod narrative_service;
