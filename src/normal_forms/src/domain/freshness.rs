//! Observer-relative freshness evaluation and poset preorder (`NF-17`).
//!
//! Mirrors `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4371`).
//!
//! AuthorityEffect: None.

/// Terminal route matching `NormalForms.FreshnessTerminalRoute`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FreshnessTerminalRoute {
    Refuse,
    ConservativeInvalidate,
    RefreshRequired,
    AuthorizedFresh,
}

/// Read packet carrying optional replica lag evidence and access scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreshnessPacket {
    pub replica_lag_seconds: Option<u64>,
    pub packet_scope: String,
}

/// Observer specification declaring SLA lag budget and authorized scopes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObserverSpec {
    pub observer_id: String,
    pub max_lag_seconds: u64,
    pub authorized_scopes: Vec<String>,
}

/// Evaluates freshness with scope firewall precedence:
/// 1. Unauthorized scope -> `Refuse` (regardless of lag).
/// 2. Missing lag evidence -> `ConservativeInvalidate`.
/// 3. `lag <= max_lag_seconds` -> `AuthorizedFresh`; else `RefreshRequired`.
pub fn evaluate_observer_freshness(
    obs: &ObserverSpec,
    pkt: &FreshnessPacket,
) -> FreshnessTerminalRoute {
    if !obs.authorized_scopes.iter().any(|s| s == &pkt.packet_scope) {
        return FreshnessTerminalRoute::Refuse;
    }
    match pkt.replica_lag_seconds {
        None => FreshnessTerminalRoute::ConservativeInvalidate,
        Some(lag) if lag <= obs.max_lag_seconds => FreshnessTerminalRoute::AuthorizedFresh,
        Some(_) => FreshnessTerminalRoute::RefreshRequired,
    }
}

/// Binary freshness authorization predicate.
pub const fn is_freshness_authorized(route: FreshnessTerminalRoute) -> bool {
    matches!(route, FreshnessTerminalRoute::AuthorizedFresh)
}

/// Observer preorder `a ⊑ b`: `a.max_lag <= b.max_lag` and `a.scopes ⊆ b.scopes`.
pub fn observer_leq(a: &ObserverSpec, b: &ObserverSpec) -> bool {
    a.max_lag_seconds <= b.max_lag_seconds
        && a.authorized_scopes
            .iter()
            .all(|s| b.authorized_scopes.iter().any(|t| t == s))
}

