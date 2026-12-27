//! 5-way exhaustive BQNF sign-packet routing (`NF-13`).
//!
//! Mirrors `fm/lean/NormalForms/BqnfSignPacket.lean`.
//!
//! AuthorityEffect: None.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignPacketRoute {
    ExactRepair,
    ClosedResidual,
    OpenSignObstruction,
    SplitBrainRefusal,
    ClosureFailure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignPacketMetrics {
    pub is_valid_complex: bool,
    pub disjoint_supports: bool,
    pub closure_defect: u64,
    pub residual_mass: u64,
    pub has_involution_witness: bool,
}

pub fn route_sign_packet(m: SignPacketMetrics) -> SignPacketRoute {
    if !m.is_valid_complex {
        SignPacketRoute::ClosureFailure
    } else if m.disjoint_supports {
        SignPacketRoute::SplitBrainRefusal
    } else if m.closure_defect > 0 {
        SignPacketRoute::OpenSignObstruction
    } else if m.residual_mass == 0 || m.has_involution_witness {
        SignPacketRoute::ExactRepair
    } else {
        SignPacketRoute::ClosedResidual
    }
}

