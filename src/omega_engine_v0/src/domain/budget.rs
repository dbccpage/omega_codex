//! Host-owned pre-call budget accounting.
//!
//! Ported from `experiments/nvidia/omega_engine/controller.py::BudgetAccountant`;
//! the Python class remains the owner for the Python shell during
//! migration, this module for `_v0` consumers. Retirement of the
//! duplicate is owed when the shell thins; no single-owner claim is made.
//! `cost_units` are exact integer accounting units, never currency;
//! `token_units` are tracked on a separate axis. Every attempt—including
//! retries, fallbacks, and failures—reserves upfront before invoking any
//! provider. A reservation is an attempt, so it must request at least
//! one call; zero-call reservations are refused typed.
//!
//! Exhaustion semantics, stated precisely:
//! - `can_admit(calls, cost, tokens)` is the admissibility predicate
//!   `reserve` uses: checked sums must not exceed any axis limit. A zero
//!   limit on an axis is a hard limit for positive amounts on that axis;
//!   zero amounts on that axis remain admissible.
//! - `exhausted()` means the minimal next attempt `(1, 0, 0)` is
//!   inadmissible — equivalently the call axis is full. In particular a
//!   zero `max_calls` is exhausted from the start, and reaching a cost
//!   or token limit does *not* by itself exhaust the accountant, because
//!   a zero-cost/zero-token call may still be admissible.
//! - `any_limit_reached()` / `limits_reached()` report per-axis limit
//!   contact, which is a different fact from exhaustion.
//!
//! Panic safety: `reserve` validates admissibility before converting
//! the caller's label, builds the ledger entry and reserves ledger
//! capacity before mutating any counter, and only then pushes the entry
//! and updates counters. A panic in the caller's `Into<String>` label
//! conversion therefore leaves counters and ledger exactly as they were.

use std::fmt;

pub const COST_UNIT_KIND: &str = "accounting_units_not_currency";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BudgetRefusal {
    /// A reservation must represent at least one attempt.
    ZeroCallReservation {
        requested_cost_units: u64,
        requested_token_units: u64,
    },
    BudgetInsufficient {
        requested_calls: u64,
        requested_cost_units: u64,
        requested_token_units: u64,
        spent_calls: u64,
        spent_cost_units: u64,
        spent_token_units: u64,
        max_calls: u64,
        max_cost_units: u64,
        max_token_units: u64,
    },
}

impl BudgetRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            BudgetRefusal::ZeroCallReservation { .. } => "ZERO_CALL_RESERVATION",
            BudgetRefusal::BudgetInsufficient { .. } => "BUDGET_INSUFFICIENT",
        }
    }
}

impl fmt::Display for BudgetRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BudgetRefusal::ZeroCallReservation {
                requested_cost_units,
                requested_token_units,
            } => write!(
                f,
                "ZERO_CALL_RESERVATION: a reservation is an attempt and must request \
                 at least one call (cost_units={requested_cost_units} \
                 token_units={requested_token_units}); no call made"
            ),
            BudgetRefusal::BudgetInsufficient {
                requested_calls,
                requested_cost_units,
                requested_token_units,
                spent_calls,
                spent_cost_units,
                spent_token_units,
                max_calls,
                max_cost_units,
                max_token_units,
            } => write!(
                f,
                "BUDGET_INSUFFICIENT: reserve calls={requested_calls} cost_units={requested_cost_units} \
                 token_units={requested_token_units} exceeds host budget \
                 spent=({spent_calls},{spent_cost_units},{spent_token_units}) \
                 max=({max_calls},{max_cost_units},{max_token_units}); no call made"
            ),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetLedgerEntry {
    pub label: String,
    pub calls: u64,
    pub cost_units: u64,
    pub token_units: u64,
    pub cost_unit_kind: &'static str,
    pub authority_effect: Option<()>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BudgetSnapshot {
    pub spent_calls: u64,
    pub spent_cost_units: u64,
    pub spent_token_units: u64,
    pub max_calls: u64,
    pub max_cost_units: u64,
    pub max_token_units: u64,
    pub cost_unit_kind: &'static str,
    pub authority_effect: Option<()>,
}

/// Per-axis limit contact. Distinct from exhaustion: a cost axis at its
/// limit still admits zero-cost calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitsReached {
    pub calls: bool,
    pub cost_units: bool,
    pub token_units: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetAccountant {
    max_calls: u64,
    max_cost_units: u64,
    max_token_units: u64,
    spent_calls: u64,
    spent_cost_units: u64,
    spent_token_units: u64,
    ledger: Vec<BudgetLedgerEntry>,
}

impl BudgetAccountant {
    pub fn new(max_calls: u64, max_cost_units: u64, max_token_units: u64) -> Self {
        Self {
            max_calls,
            max_cost_units,
            max_token_units,
            spent_calls: 0,
            spent_cost_units: 0,
            spent_token_units: 0,
            ledger: Vec::new(),
        }
    }

    /// Admissibility predicate used by `reserve`: checked sums against
    /// every axis limit. Zero amounts are admissible on a zero-limit
    /// axis; positive amounts are not. Overflow is inadmissible.
    /// Note this predicate alone does not enforce the at-least-one-call
    /// attempt rule; `reserve` refuses zero calls separately.
    pub fn can_admit(&self, calls: u64, cost_units: u64, token_units: u64) -> bool {
        match (
            self.spent_calls.checked_add(calls),
            self.spent_cost_units.checked_add(cost_units),
            self.spent_token_units.checked_add(token_units),
        ) {
            (Some(nc), Some(nk), Some(nt)) => {
                nc <= self.max_calls && nk <= self.max_cost_units && nt <= self.max_token_units
            }
            _ => false,
        }
    }

    pub fn reserve(
        &mut self,
        calls: u64,
        cost_units: u64,
        token_units: u64,
        label: impl Into<String>,
    ) -> Result<&BudgetLedgerEntry, BudgetRefusal> {
        if calls == 0 {
            return Err(BudgetRefusal::ZeroCallReservation {
                requested_cost_units: cost_units,
                requested_token_units: token_units,
            });
        }
        if !self.can_admit(calls, cost_units, token_units) {
            return Err(BudgetRefusal::BudgetInsufficient {
                requested_calls: calls,
                requested_cost_units: cost_units,
                requested_token_units: token_units,
                spent_calls: self.spent_calls,
                spent_cost_units: self.spent_cost_units,
                spent_token_units: self.spent_token_units,
                max_calls: self.max_calls,
                max_cost_units: self.max_cost_units,
                max_token_units: self.max_token_units,
            });
        }
        // Convert caller label and build the entry before mutating any
        // counter, so a panic in `Into<String>` cannot desync counters
        // from the ledger. Capacity is reserved before mutation too;
        // the push after that cannot reallocate.
        let entry = BudgetLedgerEntry {
            label: label.into(),
            calls,
            cost_units,
            token_units,
            cost_unit_kind: COST_UNIT_KIND,
            authority_effect: None,
        };
        self.ledger.reserve(1);
        self.spent_calls += calls;
        self.spent_cost_units += cost_units;
        self.spent_token_units += token_units;
        self.ledger.push(entry);
        Ok(self.ledger.last().expect("just pushed"))
    }

    /// True iff the minimal next attempt `(1, 0, 0)` is inadmissible,
    /// i.e. the call axis is full. Cost/token limit contact alone does
    /// not exhaust; see `limits_reached`.
    pub fn exhausted(&self) -> bool {
        !self.can_admit(1, 0, 0)
    }

    pub fn limits_reached(&self) -> LimitsReached {
        LimitsReached {
            calls: self.spent_calls >= self.max_calls,
            cost_units: self.spent_cost_units >= self.max_cost_units,
            token_units: self.spent_token_units >= self.max_token_units,
        }
    }

    pub fn any_limit_reached(&self) -> bool {
        let l = self.limits_reached();
        l.calls || l.cost_units || l.token_units
    }

    pub fn spent_calls(&self) -> u64 {
        self.spent_calls
    }

    pub fn spent_cost_units(&self) -> u64 {
        self.spent_cost_units
    }

    pub fn spent_token_units(&self) -> u64 {
        self.spent_token_units
    }

    pub fn ledger(&self) -> &[BudgetLedgerEntry] {
        &self.ledger
    }

    pub fn snapshot(&self) -> BudgetSnapshot {
        BudgetSnapshot {
            spent_calls: self.spent_calls,
            spent_cost_units: self.spent_cost_units,
            spent_token_units: self.spent_token_units,
            max_calls: self.max_calls,
            max_cost_units: self.max_cost_units,
            max_token_units: self.max_token_units,
            cost_unit_kind: COST_UNIT_KIND,
            authority_effect: None,
        }
    }

    /// Reconcile actual reported token units for the most recent reserved
    /// attempt. Uses saturating arithmetic so a huge provider report marks
    /// the token axis at/above its limit without wrapping or panicking.
    /// Does not mint budget; subsequent calls check the updated spend.
    pub fn reconcile_last_tokens(&mut self, actual_token_units: u64) {
        if let Some(last) = self.ledger.last_mut() {
            let prev = last.token_units;
            if actual_token_units > prev {
                let delta = actual_token_units - prev;
                last.token_units = actual_token_units;
                self.spent_token_units = self.spent_token_units.saturating_add(delta);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pre_call_reservation_blocks_overflow_without_mutating_state() {
        let mut acc = BudgetAccountant::new(2, 1, 100);
        acc.reserve(1, 0, 40, "attempt1").unwrap();
        assert!(!acc.exhausted());
        let err = acc.reserve(2, 0, 10, "too_many").unwrap_err();
        assert_eq!(err.code(), "BUDGET_INSUFFICIENT");
        assert_eq!(acc.spent_calls(), 1);
        assert_eq!(acc.ledger().len(), 1);
        acc.reserve(1, 1, 60, "attempt2").unwrap();
        assert!(acc.exhausted());
        assert_eq!(acc.snapshot().cost_unit_kind, COST_UNIT_KIND);
        assert_eq!(acc.snapshot().authority_effect, None);
    }

    #[test]
    fn arithmetic_overflow_is_refused() {
        let mut acc = BudgetAccountant::new(u64::MAX, 0, 0);
        acc.reserve(1, 0, 0, "seed").unwrap();
        let err = acc.reserve(u64::MAX, 0, 0, "wrap").unwrap_err();
        assert_eq!(err.code(), "BUDGET_INSUFFICIENT");
        assert_eq!(acc.spent_calls(), 1);
        assert!(!acc.can_admit(u64::MAX, 0, 0));
    }

    #[test]
    fn zero_call_reservation_is_refused_typed_and_records_nothing() {
        let mut acc = BudgetAccountant::new(10, 10, 10);
        let err = acc.reserve(0, 0, 0, "zero").unwrap_err();
        assert_eq!(err.code(), "ZERO_CALL_RESERVATION");
        let err = acc.reserve(0, 5, 5, "zero-with-amounts").unwrap_err();
        assert_eq!(err.code(), "ZERO_CALL_RESERVATION");
        assert_eq!(acc.spent_calls(), 0);
        assert_eq!(acc.spent_cost_units(), 0);
        assert!(acc.ledger().is_empty());
    }

    #[test]
    fn exhaustion_means_minimal_next_attempt_inadmissible() {
        // Zero max_calls: exhausted from the start.
        let acc = BudgetAccountant::new(0, 100, 100);
        assert!(acc.exhausted());
        assert!(acc.limits_reached().calls);
        assert!(!acc.can_admit(1, 0, 0));

        // Cost at limit, calls remaining: not exhausted; a zero-cost
        // call is still admissible, a positive-cost call is not.
        let mut acc = BudgetAccountant::new(10, 5, 0);
        acc.reserve(1, 5, 0, "spend-all-cost").unwrap();
        assert!(acc.limits_reached().cost_units);
        assert!(acc.any_limit_reached());
        assert!(!acc.exhausted());
        assert!(acc.can_admit(1, 0, 0));
        assert!(!acc.can_admit(1, 1, 0));
        acc.reserve(1, 0, 0, "free-call").unwrap();
        assert_eq!(acc.spent_calls(), 2);

        // Token axis symmetric.
        let mut acc = BudgetAccountant::new(10, 0, 7);
        acc.reserve(1, 0, 7, "spend-all-tokens").unwrap();
        assert!(acc.limits_reached().token_units);
        assert!(!acc.exhausted());
        assert!(!acc.can_admit(1, 0, 1));

        // Exact call limit exhausts.
        let mut acc = BudgetAccountant::new(2, 0, 0);
        acc.reserve(2, 0, 0, "both").unwrap();
        assert!(acc.exhausted());
        assert!(acc.limits_reached().calls);
    }

    #[test]
    fn zero_limits_are_hard_for_positive_amounts_only() {
        let mut acc = BudgetAccountant::new(3, 0, 0);
        assert!(!acc.exhausted());
        assert!(acc.can_admit(1, 0, 0));
        assert!(!acc.can_admit(1, 1, 0));
        assert!(!acc.can_admit(1, 0, 1));
        assert_eq!(
            acc.reserve(1, 1, 0, "costly").unwrap_err().code(),
            "BUDGET_INSUFFICIENT"
        );
        acc.reserve(1, 0, 0, "free").unwrap();
        assert_eq!(acc.spent_calls(), 1);
    }

    #[test]
    fn label_conversion_panic_leaves_counters_and_ledger_unchanged() {
        struct PanicLabel;
        impl From<PanicLabel> for String {
            fn from(_: PanicLabel) -> String {
                panic!("label conversion panic (test)");
            }
        }
        let mut acc = BudgetAccountant::new(10, 10, 10);
        acc.reserve(1, 2, 3, "seed").unwrap();
        let before = acc.snapshot();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = acc.reserve(1, 1, 1, PanicLabel);
        }));
        assert!(result.is_err());
        assert_eq!(acc.snapshot(), before);
        assert_eq!(acc.ledger().len(), 1);
        // Accountant remains usable and consistent after the panic.
        acc.reserve(1, 1, 1, "after").unwrap();
        assert_eq!(acc.spent_calls(), 2);
        assert_eq!(acc.ledger().len(), 2);
    }
}
