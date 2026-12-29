use super::{
    binary, ComposedTrajectory, EpkError, EvaluatorVerdictTriple, TrajectorySegment, VerdictInput,
};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelMode {
    Action,
    ProposalCostRisk,
    Hybrid,
}
impl TryFrom<&str> for KernelMode {
    type Error = EpkError;
    fn try_from(s: &str) -> Result<Self, Self::Error> {
        match s {
            "action" => Ok(Self::Action),
            "proposal_cost_risk" => Ok(Self::ProposalCostRisk),
            "hybrid" => Ok(Self::Hybrid),
            _ => Err(EpkError::Value("mode")),
        }
    }
}
pub const VALID_KERNEL_MODES: [&str; 3] = ["action", "proposal_cost_risk", "hybrid"];
#[derive(Clone, Copy, Debug)]
pub struct KernelOptions {
    pub beta: f64,
    pub lam: f64,
    pub mu: f64,
    pub mode: KernelMode,
}
impl Default for KernelOptions {
    fn default() -> Self {
        Self {
            beta: 1.,
            lam: 0.,
            mu: 0.,
            mode: KernelMode::Hybrid,
        }
    }
}
impl KernelOptions {
    pub fn residual_defaults() -> Self {
        Self {
            mode: KernelMode::Action,
            ..Self::default()
        }
    }
    pub fn parse(mode: &str, beta: f64, lam: f64, mu: f64) -> Result<Self, EpkError> {
        let r = Self {
            mode: KernelMode::try_from(mode)?,
            beta,
            lam,
            mu,
        };
        r.validate()?;
        Ok(r)
    }
    pub fn validate(self) -> Result<(), EpkError> {
        if ![self.beta, self.lam, self.mu].iter().all(|x| x.is_finite()) {
            return Err(EpkError::Value("nonfinite coefficients"));
        }
        if self.beta < 0. || self.lam < 0. || self.mu < 0. {
            return Err(EpkError::Value("negative coefficients"));
        }
        Ok(())
    }
}
fn term(coefficient: f64, total: f64) -> f64 {
    if coefficient == 0. {
        0.
    } else {
        coefficient * total
    }
}
fn weight(o: KernelOptions, a: f64, c: f64, r: f64, p: f64) -> f64 {
    match o.mode {
        KernelMode::Action => (-term(o.beta, a)).exp(),
        KernelMode::ProposalCostRisk => {
            let cost = term(o.lam, c) + term(o.mu, r);
            p * (-cost).exp()
        }
        KernelMode::Hybrid => {
            let cost = term(o.lam, c) + term(o.mu, r);
            let action = term(o.beta, a) + cost;
            p * (-action).exp()
        }
    }
}
pub struct EvaluatorSet<F1, F2, FG> {
    pub eval_1: F1,
    pub eval_2: F2,
    pub eval_g: FG,
}
pub type Evaluator<F1, F2, FG> = EvaluatorSet<F1, F2, FG>;
pub fn compute_kernel<M, F: FnMut(&TrajectorySegment<M>) -> VerdictInput>(
    ts: &[TrajectorySegment<M>],
    eval: F,
) -> Result<f64, EpkError> {
    compute_kernel_with_options(ts, eval, KernelOptions::default())
}
pub fn compute_kernel_with_options<M, F: FnMut(&TrajectorySegment<M>) -> VerdictInput>(
    ts: &[TrajectorySegment<M>],
    mut eval: F,
    o: KernelOptions,
) -> Result<f64, EpkError> {
    o.validate()?;
    let mut total = 0.;
    for t in ts {
        let accept = binary(eval(t), "evaluator_output")?;
        if accept {
            total += weight(o, t.raw_action(), t.cost(), t.risk(), t.proposal_prob())
        }
    }
    Ok(total)
}
pub fn compute_action_kernel<M, F: FnMut(&TrajectorySegment<M>) -> VerdictInput>(
    ts: &[TrajectorySegment<M>],
    eval: F,
    beta: f64,
) -> Result<f64, EpkError> {
    compute_kernel_with_options(
        ts,
        eval,
        KernelOptions {
            beta,
            lam: 0.,
            mu: 0.,
            mode: KernelMode::Action,
        },
    )
}
pub fn compute_proposal_cost_risk_kernel<M, F: FnMut(&TrajectorySegment<M>) -> VerdictInput>(
    ts: &[TrajectorySegment<M>],
    eval: F,
    lam: f64,
    mu: f64,
) -> Result<f64, EpkError> {
    compute_kernel_with_options(
        ts,
        eval,
        KernelOptions {
            beta: 0.,
            lam,
            mu,
            mode: KernelMode::ProposalCostRisk,
        },
    )
}
pub fn compute_hybrid_kernel<M, F: FnMut(&TrajectorySegment<M>) -> VerdictInput>(
    ts: &[TrajectorySegment<M>],
    eval: F,
    beta: f64,
    lam: f64,
    mu: f64,
) -> Result<f64, EpkError> {
    compute_kernel_with_options(
        ts,
        eval,
        KernelOptions {
            beta,
            lam,
            mu,
            mode: KernelMode::Hybrid,
        },
    )
}
pub fn compute_evaluator_residual<M, F1, F2, FG>(
    ts: &[ComposedTrajectory<M>],
    eval: &mut EvaluatorSet<F1, F2, FG>,
) -> Result<f64, EpkError>
where
    F1: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    F2: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    FG: FnMut(&ComposedTrajectory<M>) -> VerdictInput,
{
    compute_evaluator_residual_with_options(ts, eval, KernelOptions::residual_defaults())
}
pub fn compute_evaluator_residual_with_options<M, F1, F2, FG>(
    ts: &[ComposedTrajectory<M>],
    eval: &mut EvaluatorSet<F1, F2, FG>,
    o: KernelOptions,
) -> Result<f64, EpkError>
where
    F1: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    F2: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    FG: FnMut(&ComposedTrajectory<M>) -> VerdictInput,
{
    o.validate()?;
    let mut total = 0.;
    for t in ts {
        // All three callbacks run before binary validation, as in the original.
        let e1 = (eval.eval_1)(t.segment_1());
        let e2 = (eval.eval_2)(t.segment_2());
        let eg = (eval.eval_g)(t);
        let delta = EvaluatorVerdictTriple::new(e1, e2, eg)?.delta_eval();
        total += delta as f64
            * weight(
                o,
                t.total_raw_action(),
                t.total_cost(),
                t.total_risk(),
                t.proposal_product(),
            );
    }
    Ok(total)
}
pub fn compute_action_evaluator_residual<M, F1, F2, FG>(
    ts: &[ComposedTrajectory<M>],
    e: &mut EvaluatorSet<F1, F2, FG>,
    beta: f64,
) -> Result<f64, EpkError>
where
    F1: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    F2: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    FG: FnMut(&ComposedTrajectory<M>) -> VerdictInput,
{
    compute_evaluator_residual_with_options(
        ts,
        e,
        KernelOptions {
            beta,
            lam: 0.,
            mu: 0.,
            mode: KernelMode::Action,
        },
    )
}
pub fn compute_proposal_cost_risk_evaluator_residual<M, F1, F2, FG>(
    ts: &[ComposedTrajectory<M>],
    e: &mut EvaluatorSet<F1, F2, FG>,
    lam: f64,
    mu: f64,
) -> Result<f64, EpkError>
where
    F1: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    F2: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    FG: FnMut(&ComposedTrajectory<M>) -> VerdictInput,
{
    compute_evaluator_residual_with_options(
        ts,
        e,
        KernelOptions {
            beta: 0.,
            lam,
            mu,
            mode: KernelMode::ProposalCostRisk,
        },
    )
}
pub fn compute_hybrid_evaluator_residual<M, F1, F2, FG>(
    ts: &[ComposedTrajectory<M>],
    e: &mut EvaluatorSet<F1, F2, FG>,
    beta: f64,
    lam: f64,
    mu: f64,
) -> Result<f64, EpkError>
where
    F1: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    F2: FnMut(&TrajectorySegment<M>) -> VerdictInput,
    FG: FnMut(&ComposedTrajectory<M>) -> VerdictInput,
{
    compute_evaluator_residual_with_options(
        ts,
        e,
        KernelOptions {
            beta,
            lam,
            mu,
            mode: KernelMode::Hybrid,
        },
    )
}
pub fn four_term_contribution(
    e1: VerdictInput,
    e2: VerdictInput,
    w1: f64,
    w2: f64,
    delta_e: f64,
    delta_w: f64,
) -> Result<f64, EpkError> {
    let a = binary(e1, "e1")?;
    let b = binary(e2, "e2")?;
    if ![-1., 0., 1.].contains(&delta_e) {
        return Err(EpkError::Value("delta_e"));
    }
    if ![w1, w2, delta_w].iter().all(|v| v.is_finite()) {
        return Err(EpkError::Value("nonfinite weight"));
    }
    let local = u8::from(a && b) as f64;
    Ok(local * w1 * w2 + delta_e * w1 * w2 + local * delta_w + delta_e * delta_w)
}
pub fn evaluate_composition(z_direct: f64, z_composed: f64) -> Result<(f64, f64), EpkError> {
    evaluate_composition_with_epsilon(z_direct, z_composed, 1e-12)
}
/// The source does not restrict signed/nonfinite masses or epsilon. Preserve that boundary.
pub fn evaluate_composition_with_epsilon(
    z_direct: f64,
    z_composed: f64,
    eps: f64,
) -> Result<(f64, f64), EpkError> {
    let r = (z_direct - z_composed).abs();
    let denominator = z_direct + eps;
    if denominator == 0. {
        return Err(EpkError::ZeroDenominator);
    }
    Ok((r, r / denominator))
}
pub use compute_action_evaluator_residual as calculate_action_evaluator_residual;
pub use compute_action_kernel as calculate_action_epk;
pub use compute_evaluator_residual as calculate_evaluator_residual;
pub use compute_hybrid_evaluator_residual as calculate_hybrid_evaluator_residual;
pub use compute_kernel as calculate_epk;
pub use compute_kernel as calculate_proposal_weighted_epk;
pub use compute_proposal_cost_risk_evaluator_residual as calculate_proposal_cost_risk_evaluator_residual;
pub use compute_proposal_cost_risk_kernel as calculate_proposal_cost_risk_epk;
/// Rust namespace equivalent: all public kernel methods are also free functions.
pub mod evaluated_path_kernel {
    pub use super::{
        compute_action_evaluator_residual, compute_action_kernel, compute_evaluator_residual,
        compute_evaluator_residual_with_options, compute_hybrid_evaluator_residual,
        compute_hybrid_kernel, compute_kernel, compute_kernel_with_options,
        compute_proposal_cost_risk_evaluator_residual, compute_proposal_cost_risk_kernel,
        evaluate_composition, evaluate_composition_with_epsilon, four_term_contribution,
    };
}
#[allow(non_snake_case)]
pub use evaluated_path_kernel as EvaluatedPathKernel;
