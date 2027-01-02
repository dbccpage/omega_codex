//! # L055_3 -- Impedance Network Functor
//!
//! ```yaml
//! status: Coal
//! invariance_level: Tier 5
//! ```
//!
//! Two-port networks as 2x2 matrix functors with cascade composition.
//! This module provides ABCD, Z, Y, and S-parameter representations.
//!
//! ## Tower bridges
//! - down -> L013 (Linear Algebra: 2x2 matrix ops)
//! - peer -> L055 (EM U(1): wave propagation)
//! - up -> L010_1 (Transfer Function: ABCD -> H(s))

pub mod impedance_network;
pub mod rlc_circuits;
pub mod two_port_networks;
