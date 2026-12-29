//! Faithful typed port of the published LGGR I reference engine (P3).
//! Source semantics and host-language adaptations are inventoried in the P3 derivation.
//! Finite samples and observed warnings are not evaluator-adequacy certificates.
mod data;
mod kernel;
mod metrics;
pub use crate::activation_density::{
    activation_density_curve, find_optimal_activation_density, Parameters,
};
pub use crate::expert_aggregation::{
    mixture_of_experts_pass, product_of_experts_pass, AggregationError, VerdictInput,
};
pub use crate::product_of_experts::{normalized_product_of_experts, PoeError};
pub use data::*;
pub use kernel::*;
pub use metrics::*;
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EpkError {
    Value(&'static str),
    Type(&'static str),
    Identity(&'static str),
    Arguments,
    BoundaryMismatch,
    ZeroDenominator,
}
pub fn binary(v: VerdictInput, name: &'static str) -> Result<bool, EpkError> {
    match v {
        VerdictInput::Bool(b) => Ok(b),
        VerdictInput::Integer(0) => Ok(false),
        VerdictInput::Integer(1) => Ok(true),
        VerdictInput::Integer(_) => Err(EpkError::Value(name)),
        _ => Err(EpkError::Type(name)),
    }
}
/// Explicit names replace Python's overload/keyword syntax; its five argument slots remain representable.
#[derive(Clone, Copy, Debug)]
pub enum FirstArgument {
    Verdict(VerdictInput),
    Triple(EvaluatorVerdictTriple),
}
#[derive(Default, Clone, Copy, Debug)]
pub struct DefectArguments {
    pub gamma1: Option<FirstArgument>,
    pub gamma2: Option<VerdictInput>,
    pub e1: Option<VerdictInput>,
    pub e2: Option<VerdictInput>,
    pub eg: Option<VerdictInput>,
}
pub fn calculate_evaluator_defect(a: DefectArguments) -> Result<i8, EpkError> {
    if let Some(FirstArgument::Triple(t)) = a.gamma1 {
        if a.gamma2.is_some() || a.e1.is_some() || a.e2.is_some() || a.eg.is_some() {
            return Err(EpkError::Arguments);
        }
        return Ok(t.delta_eval());
    }
    let g1 = match a.gamma1 {
        Some(FirstArgument::Verdict(v)) => Some(v),
        _ => None,
    };
    let raw = match (g1, a.gamma2, a.e1, a.e2, a.eg) {
        (Some(x), Some(y), Some(z), None, None) => (x, y, z),
        (_, _, Some(x), Some(y), Some(z)) => (x, y, z),
        (Some(x), Some(y), None, None, Some(z)) => (x, y, z),
        _ => return Err(EpkError::Arguments),
    };
    Ok(EvaluatorVerdictTriple::new(raw.0, raw.1, raw.2)?.delta_eval())
}
pub fn activation_density_foc(d: f64, c_prime: f64, d_prime: f64, c: f64, tol: f64) -> bool {
    (c_prime * (1. - d) - c * d_prime).abs() < tol
}
pub struct ReliabilityModels;
impl ReliabilityModels {
    pub fn product_of_experts_pass(v: &[VerdictInput]) -> Result<bool, AggregationError> {
        product_of_experts_pass(v)
    }
    pub fn mixture_of_experts_pass(
        v: &[VerdictInput],
        w: &[f64],
        t: f64,
    ) -> Result<bool, AggregationError> {
        mixture_of_experts_pass(v, w, t)
    }
    pub fn normalized_product_of_experts(v: &[Vec<f64>]) -> Result<Vec<f64>, PoeError> {
        normalized_product_of_experts(v)
    }
    pub fn activation_density_foc(d: f64, cp: f64, dp: f64, c: f64, t: f64) -> bool {
        activation_density_foc(d, cp, dp, c, t)
    }
    pub fn activation_density_curve(a: &[f64], p: Parameters) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
        activation_density_curve(a, p)
    }
    pub fn find_optimal_activation_density(p: Parameters) -> (f64, f64) {
        find_optimal_activation_density(p)
    }
}

/// Callable type alias; Rust names the argument type instead of Python Any.
pub type EvaluatorFn<T> = Box<dyn FnMut(&T) -> VerdictInput>;
