//! --- yaml
//! title: category
//! file_name: category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/category.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Purely passive category manifold.
//! This file is strictly declarative; it contains ZERO execution logic.

use std::collections::{BTreeMap, BTreeSet};

/// A passive object within a topological category.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub u128);

/// A passive morphism mapping between two objects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub uuid: u128,
    pub src: Obj,
    pub tgt: Obj,
}

/// A purely structural description of a finite category.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    /// We keep composition as a passive dictionary descriptor here.
    pub compose: BTreeMap<(u128, u128), u128>,
    pub id_of: BTreeMap<u128, u128>,
}
