//! --- yaml
//! title: ir
//! file_name: ir.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/ir.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Basic intermediate representation types for AST ground structure.

pub enum LiteralKind {
    Integer,
    String,
    Boolean,
    Float,
}

pub enum Node {
    Module { body: Vec<Node> },
    Literal { kind: LiteralKind },
}

pub struct IR {
    pub file_path: String,
    pub root: Node,
}
