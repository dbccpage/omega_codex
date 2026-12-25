//! Outbound Clean Architecture ports (traits) and controlled provider wrappers.
//!
//! `ControlledModel` enforces identical validation on offline (`Synthetic`) and
//! live (`Live`) providers (R12). `call_with_retry` reserves host budget before
//! every attempt including retries and failures (§07).

use std::fmt;

use crate::domain::budget::{BudgetAccountant, BudgetRefusal};
use crate::domain::state::MAX_FIELD_BYTES;
use crate::domain::status::ExecutionOrigin;
use crate::domain::verification::{
    AlgebraicChecker, HostChecker, IdentitySyntheticChecker, RationalClaimChecker,
    RationalIdentityChecker, SignedGraphChecker, VerificationRequest, VerificationResult,
};

/// An employee's seat for one run: who is speaking, the configured primary
/// model key, and the explicit alternative keys (in order) that may answer
/// if the primary fails at the provider boundary. Alternatives are part of
/// the admitted configuration, never invented at call time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seat {
    pub name: String,
    pub model_id: String,
    pub alternative_model_ids: Vec<String>,
}

impl Seat {
    pub fn new(name: impl Into<String>, model_id: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            model_id: model_id.into(),
            alternative_model_ids: Vec::new(),
        }
    }

    pub fn with_alternatives(mut self, alternatives: Vec<String>) -> Self {
        self.alternative_model_ids = alternatives;
        self
    }

    /// The seat as attempted on a specific configured route.
    pub fn on_route(&self, model_id: &str) -> Seat {
        Seat {
            name: self.name.clone(),
            model_id: model_id.to_string(),
            alternative_model_ids: Vec::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelReply {
    pub text: String,
    /// Roster key of the route that actually answered.
    pub model_id: String,
    /// Provider that actually answered (e.g. "local", "openrouter").
    pub provider: String,
    /// Model slug the provider was actually asked for.
    pub model_slug: String,
    pub token_units: u64,
    pub finish_reason: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProviderErrorKind {
    RateLimit,
    EmptyContent,
    ProviderError,
    PaidRefused,
    UnknownModel,
    InvalidInput,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderFailure {
    pub kind: ProviderErrorKind,
    pub message: String,
}

impl ProviderFailure {
    pub fn new(kind: ProviderErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for ProviderFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PROVIDER_{:?}: {}", self.kind, self.message)
    }
}

/// Outbound port for any LLM provider (offline fake or thin Python bridge).
pub trait ModelPort {
    fn execution_origin(&self) -> ExecutionOrigin;
    fn call(&mut self, seat: &Seat, prompt: &str) -> Result<ModelReply, ProviderFailure>;
}

/// Shared host-controlled adapter validating seat, prompt, and reply identically
/// on offline synthetic and live provider paths (R12).
pub struct ControlledModel<M: ModelPort> {
    inner: M,
    calls: Vec<(String, ExecutionOrigin)>,
}

impl<M: ModelPort> ControlledModel<M> {
    pub fn new(inner: M) -> Self {
        Self {
            inner,
            calls: Vec::new(),
        }
    }

    pub fn recorded_calls(&self) -> &[(String, ExecutionOrigin)] {
        &self.calls
    }

    pub fn inner(&self) -> &M {
        &self.inner
    }

    pub fn inner_mut(&mut self) -> &mut M {
        &mut self.inner
    }
}

impl<M: ModelPort> ModelPort for ControlledModel<M> {
    fn execution_origin(&self) -> ExecutionOrigin {
        self.inner.execution_origin()
    }

    fn call(&mut self, seat: &Seat, prompt: &str) -> Result<ModelReply, ProviderFailure> {
        if seat.name.trim().is_empty() || seat.model_id.trim().is_empty() {
            return Err(ProviderFailure::new(
                ProviderErrorKind::InvalidInput,
                "seat requires non-empty name and model_id",
            ));
        }
        if prompt.trim().is_empty() {
            return Err(ProviderFailure::new(
                ProviderErrorKind::InvalidInput,
                "prompt must be non-empty",
            ));
        }
        if prompt.len() > MAX_FIELD_BYTES {
            return Err(ProviderFailure::new(
                ProviderErrorKind::InvalidInput,
                "prompt exceeds size cap",
            ));
        }
        let origin = self.inner.execution_origin();
        self.calls.push((seat.name.clone(), origin));
        let reply = self.inner.call(seat, prompt)?;
        if reply.text.trim().is_empty() {
            return Err(ProviderFailure::new(
                ProviderErrorKind::EmptyContent,
                format!("empty content from seat {}", seat.name),
            ));
        }
        Ok(reply)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallError {
    BadRetryLimit,
    Budget(BudgetRefusal),
    Provider(ProviderFailure),
}

impl fmt::Display for CallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CallError::BadRetryLimit => write!(f, "RETRY_LIMIT: retry_limit must be >= 1"),
            CallError::Budget(b) => write!(f, "{b}"),
            CallError::Provider(p) => write!(f, "{p}"),
        }
    }
}

/// Reserve host budget before EVERY attempt (retries and failures included),
/// and reconcile actual provider-reported `token_units` after each reply.
pub fn call_with_retry<M: ModelPort>(
    model: &mut ControlledModel<M>,
    seat: &Seat,
    prompt: &str,
    retry_limit: u32,
    accountant: &mut BudgetAccountant,
    cost_units: u64,
) -> Result<(ModelReply, u32), CallError> {
    if retry_limit == 0 {
        return Err(CallError::BadRetryLimit);
    }
    let mut last_err = None;
    for attempt in 1..=retry_limit {
        accountant
            .reserve(1, cost_units, 0, format!("retry:{}:{attempt}", seat.name))
            .map_err(CallError::Budget)?;
        match model.call(seat, prompt) {
            Ok(reply) => {
                accountant.reconcile_last_tokens(reply.token_units);
                return Ok((reply, attempt));
            }
            Err(err) => {
                if matches!(
                    err.kind,
                    ProviderErrorKind::PaidRefused | ProviderErrorKind::InvalidInput
                ) {
                    return Err(CallError::Provider(err));
                }
                last_err = Some(err);
            }
        }
    }
    Err(CallError::Provider(last_err.expect("at least one attempt")))
}

/// Try an ordered fallback chain of admitted seats, reserving each candidate's
/// own `cost_units` before calling and reconciling reported `token_units`.
pub fn call_with_fallback<M: ModelPort, F>(
    model: &mut ControlledModel<M>,
    seats: &[Seat],
    prompt: &str,
    accountant: &mut BudgetAccountant,
    cost_for_seat: F,
) -> Result<(ModelReply, Seat, Vec<ProviderFailure>), CallError>
where
    F: Fn(&Seat) -> u64,
{
    if seats.is_empty() {
        return Err(CallError::Provider(ProviderFailure::new(
            ProviderErrorKind::InvalidInput,
            "fallback seat list is empty",
        )));
    }
    let mut failures = Vec::new();
    for seat in seats {
        let cost = cost_for_seat(seat);
        accountant
            .reserve(
                1,
                cost,
                0,
                format!("fallback:{}:{}", seat.name, seat.model_id),
            )
            .map_err(CallError::Budget)?;
        match model.call(seat, prompt) {
            Ok(reply) => {
                accountant.reconcile_last_tokens(reply.token_units);
                return Ok((reply, seat.clone(), failures));
            }
            Err(err) => {
                let stop = matches!(
                    err.kind,
                    ProviderErrorKind::PaidRefused | ProviderErrorKind::InvalidInput
                );
                failures.push(err.clone());
                if stop {
                    return Err(CallError::Provider(err));
                }
            }
        }
    }
    let last = failures.last().cloned().expect("at least one attempt");
    Err(CallError::Provider(last))
}

/// Outcome of calling one employee on their configured routes.
#[derive(Clone, Debug)]
pub struct EmployeeCall {
    pub reply: ModelReply,
    pub attempts: u32,
    /// True when an explicit configured alternative answered instead of
    /// the primary. Recorded in the conversation turn; never silent.
    pub fallback_used: bool,
    pub failures: Vec<ProviderFailure>,
}

/// Call an employee: primary route first (with retries), then each
/// explicit alternative in order, only on provider-boundary failure.
/// `PaidRefused`/`InvalidInput` stop immediately: a refusal is a decision,
/// not a failure to route around. Budget is reserved before every attempt.
pub fn call_employee<M: ModelPort>(
    model: &mut ControlledModel<M>,
    seat: &Seat,
    prompt: &str,
    retry_limit: u32,
    accountant: &mut BudgetAccountant,
    cost_units: u64,
) -> Result<EmployeeCall, CallError> {
    let mut routes = vec![seat.model_id.clone()];
    routes.extend(seat.alternative_model_ids.iter().cloned());
    let mut failures = Vec::new();
    let mut total_attempts = 0u32;
    for (idx, route) in routes.iter().enumerate() {
        let attempt_seat = seat.on_route(route);
        match call_with_retry(
            model,
            &attempt_seat,
            prompt,
            retry_limit,
            accountant,
            cost_units,
        ) {
            Ok((reply, attempts)) => {
                total_attempts += attempts;
                return Ok(EmployeeCall {
                    reply,
                    attempts: total_attempts,
                    fallback_used: idx > 0,
                    failures,
                });
            }
            Err(CallError::Provider(f))
                if !matches!(
                    f.kind,
                    ProviderErrorKind::PaidRefused | ProviderErrorKind::InvalidInput
                ) && idx + 1 < routes.len() =>
            {
                total_attempts += retry_limit.max(1);
                failures.push(f);
            }
            Err(e) => return Err(e),
        }
    }
    unreachable!("routes is non-empty and the last route returns")
}

/// Outbound port for host verification checkers.
pub trait HostCheckerPort {
    fn check_request(&self, req: &VerificationRequest) -> VerificationResult;
}

/// Pure-Rust in-process router covering the 5 built-in checkers.
#[derive(Default)]
pub struct BuiltinCheckerRouter;

impl HostCheckerPort for BuiltinCheckerRouter {
    fn check_request(&self, req: &VerificationRequest) -> VerificationResult {
        match req.checker_name.as_str() {
            "rational_identity" => RationalIdentityChecker.check(req),
            "rational_claim" => RationalClaimChecker.check(req),
            "algebraic" => AlgebraicChecker.check(req),
            "signed_graph" => SignedGraphChecker.check(req),
            "identity_synthetic" => IdentitySyntheticChecker.check(req),
            other => {
                let mut res = RationalIdentityChecker.check(req);
                res.verdict = crate::domain::gate::HarnessVerdict::Inconclusive;
                res.evidence_class = "unknown_checker";
                res.detail = format!("unknown host checker {other:?}");
                res
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::app::fake::FakeModelPort;

    #[test]
    fn budget_reservation_blocks_before_any_model_call() {
        let mut model = ControlledModel::new(FakeModelPort::new("1. Keep."));
        let seat = Seat::new("constructor", "fake-model");
        let mut acc = BudgetAccountant::new(0, 0, 0);
        let err = call_with_retry(&mut model, &seat, "prompt", 3, &mut acc, 0).unwrap_err();
        assert!(matches!(err, CallError::Budget(_)));
        // Pre-call reservation: the provider was never invoked.
        assert!(model.inner().calls().is_empty());
        assert!(model.recorded_calls().is_empty());
        assert_eq!(acc.spent_calls(), 0);
    }
}
