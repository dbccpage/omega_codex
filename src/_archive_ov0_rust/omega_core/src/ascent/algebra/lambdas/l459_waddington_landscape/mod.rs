//! --- yaml
//! title: l459_waddington_landscape
//! lambda: L459
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Waddington Epigenetic Landscapes
//! substrate: Rust
//! ---
//!
//! # L459 — Waddington Epigenetic Landscape Dynamics
//!
//! ## Overview
//!
//! Conrad Waddington's epigenetic landscape is the foundational metaphor for
//! developmental biology: a ball rolling down a landscape of valleys and ridges,
//! where each valley represents a stable cell fate (attractor) and the ridges
//! are epigenetic barriers between fates.
//!
//! This module formalizes the landscape as a **quasi-potential surface** over
//! gene expression state space, with attractors as minima, saddle points as
//! transition states, and bifurcations as cell fate decisions.
//!
//! ## Mathematical Framework
//!
//! The quasi-potential Phi(x) is defined via:
//!   dx/dt = F(x)  (gene regulatory network ODE)
//!   Phi(x) = -integral F dot dx  (path integral of force field)
//!
//! **Note:** This is NOT a true energy landscape unless the system is gradient
//! (curl F = 0). For general GRNs, the quasi-potential captures the "landscape"
//! structure even when F has rotational components.
//!
//! ## Modules
//!
//! - `landscape_topology`: Quasi-potential surface, attractors, saddle points
//! - `cell_fate`: Bifurcations, stochastic switching, reprogramming
//! - `gene_regulatory_network`: GRN topology, toggle switches, Hill kinetics
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: gene expression as sections)
//! down -> L039 (Dynamical Systems: attractors, bifurcations)
//! down -> L336 (Persistent Homology: landscape topology)
//! peer -> L461 (Biological Cobordisms: cell division triggers fate)
//! peer -> L113 (Neuroscience: neural differentiation)
//! up   -> L449 (Evolutionary Topology: fitness from phenotype)
//! ```
//!
//! ## Key References
//!
//! - Waddington, C.H. (1957). The Strategy of the Genes
//! - Huang, S. (2012). The molecular and mathematical basis of Waddington's
//!   epigenetic landscape. BioEssays 34(2):149-157
//! - Wang, J. et al. (2011). Quantifying the Waddington landscape. PNAS

pub mod cell_fate;
pub mod gene_regulatory_network;
pub mod landscape_topology;
