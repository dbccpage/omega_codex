// ── ENC Analyzers (Epistemic Natural Coding dimensions) ──
pub mod enc1_structural;
pub mod enc2_complexity;
pub mod enc2_representational;
pub mod enc3_transformational;
pub mod enc4_dynamical;
pub mod enc6_pedagogical;
pub mod enc7_linguistic;

// ── CODEX Analyzers (Analyst / Cartographer role tools) ──
pub mod codex1_hypergraph;
pub mod codex3_higher_arity;
pub mod codex4_information_flow;
pub mod codex5_creativity;
pub mod codex6_scaffolding;
pub mod codex7_modality;

// ── Substrate Analysis ──
pub mod expressibility;
// L300 (Silence Operator) is classified as ontology — it implements the
// Tarski/Gödel expressibility boundary (classifies/analyzes, does not compute).
// Source remains at ascent/algebra/lambdas/l300/ ; see lambdas.yaml for metadata.

// ── Infrastructure & Governance ──
pub mod core_types;
pub mod dependency_graph;
pub mod lambda_health_guard;
pub mod lambda_hunter;
pub mod sovereign_rules;
pub mod topological_constraints;

// ── Reasoning Structure (Ontology of the reasoning category) ──
pub mod reasoning_category;

// ── Tower Diagnostic Structure (relocated from l079 by audit) ──
pub mod tier_presheaf;
pub mod violation_presheaf;

// ── Self-Audit Presheaf (relocated from oe_application/autopoietic/ by Phase 1 Location Repair) ──
pub mod self_audit_presheaf;

// ── Quantum Execution Guard (L090 ontological types) ──
pub mod quantum_execution_guard;

// ── Chain Complex Types (consolidated from l028, l031) ──
pub mod chain_complex_types;

// ── Born Deviation Types (consolidated from l028 bell_tsirelson, falsification) ──
pub mod born_deviation_types;

// ── Simplicial Complex Types (consolidated from l023_3, l028) ──
pub mod simplicial_complex_types;

// ── Game Theory Types (consolidated from l033, l040, l250) ──
pub mod game_theory_types;

// ── Double Slit Types (consolidated from l028, l058) ──
pub mod double_slit_types;
