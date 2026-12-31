//! Pure domain logic for AlephIR (zero SQLite, filesystem, or process I/O).
//!
//! AuthorityEffect: None.

pub mod accounting;
pub mod acquisition;
pub mod audit;
pub mod axiom_census;
pub mod component_boundary;
pub mod compress;
pub mod conditions;
pub mod detect;
pub mod export_record;
pub mod expr;
pub mod families;
pub mod generalize;
pub mod import_header;
pub mod inventory;
pub mod ir_keys;
pub mod normalize;
pub mod schema_codec;
pub mod schema_mine;
pub mod shared_expr;
pub mod egraph;
