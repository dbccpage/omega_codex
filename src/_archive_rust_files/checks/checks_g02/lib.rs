//! Repository checks, group 02.
//!
//! * [`lean_checker`]: build one scoped Lean module and census the axiom dependencies of
//!   each of its theorems; compare the result with a reviewed receipt.
//! * [`trotter`]: exact rational response matrices of the L=4 staggered Trotter cochain.
//! * [`pyjson`]: a JSON writer with insertion-ordered keys, for receipts.
//! * [`tempdir`]: a temporary directory removed on drop.

pub mod lean_checker;
pub mod comparator;
pub mod box_regge_action;
pub mod corner_holonomy;
pub mod rational_boost_group;
pub mod cone_dilation;
pub mod scalar_walk_no_mixing;
pub mod shift_sum_phi_one;
pub mod six_j;
pub mod ruler_transport;
pub mod unordered_pointing;
pub mod one_way_reading;
pub mod rebuild_oneway;
pub mod label_exchange;
pub mod link_census;
pub mod tagged_carrier;
pub mod pyjson;
pub mod tempdir;
pub mod trotter;
