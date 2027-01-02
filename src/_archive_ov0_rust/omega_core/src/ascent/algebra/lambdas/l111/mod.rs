pub mod formal_proof;
pub mod proof_generator;
pub mod proof_skeleton;

pub use formal_proof::{
    solve_integral_x_cos_x, syllogism_proof_russian, syllogism_proof_socrates, CalcBackwardChain,
    ProofNode as NatDeductionNode, ProofSkeletonGenerator, Proposition,
};
