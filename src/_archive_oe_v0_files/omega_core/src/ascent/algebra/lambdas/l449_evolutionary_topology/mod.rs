//! --- yaml
//! title: l449_evolutionary_topology
//! lambda: L449
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Evolutionary Topology & Fitness Landscapes
//! substrate: Rust
//! ---
//!
//! # L449 -- Evolutionary Topology & Fitness Landscapes
//!
//! ## Domain
//!
//! This lambda encodes evolutionary biology through the lens of algebraic topology:
//!
//! - **Fitness landscapes** as topological spaces with Morse-theoretic structure
//! - **Phylogenetic trees** as directed graphs with coalescent dynamics
//! - **Population genetics** as dynamical systems on allele frequency simplices
//!
//! ## Mathematical Framework
//!
//! | Concept | Categorical Object |
//! |---------|-------------------|
//! | Genotype space | Hypercube {0,1}^N with Hamming metric |
//! | Fitness function | Morse function W: {0,1}^N -> R |
//! | Adaptive walk | Path in Morse complex increasing fitness |
//! | Phylogenetic tree | DAG with branch length metric |
//! | Coalescent | Backward-time stochastic functor |
//! | Allele frequency | Point in (n-1)-simplex |
//! | Wright-Fisher | Markov kernel on frequency simplex |
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: genotype-phenotype map as sheaf)
//! down -> L336 (Persistent Homology: landscape topology via filtration)
//! down -> L070 (Computational Complexity: search on fitness landscape is NP)
//! peer -> L459 (Waddington: phenotype from gene expression landscape)
//! peer -> L461 (Biological Cobordisms: cell biology of evolving organisms)
//! up   -> L450 (Metabolic Networks: biochemistry underlying phenotype)
//! ```
//!
//! ## Goo Register
//!
//! None. All functions are categorical (map/fold/filter).

pub mod fitness_landscape;
pub mod phylogenetic_tree;
pub mod population_genetics;
