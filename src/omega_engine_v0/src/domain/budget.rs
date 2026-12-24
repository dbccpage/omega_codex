//! Host-owned pre-call budget accounting.
//!
//! Ported from `experiments/nvidia/omega_engine/controller.py::BudgetAccountant`.
//! `cost_units` are exact integer accounting units, never currency;
//! `token_units` are tracked on a separate axis. Every attempt—including retries,
//! fallbacks, and failures—reserves upfront before invoking any provider.

use std::fmt;

pub const COST_UNIT_KIND: &str = "accounting_units_not_currency";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BudgetRefusal {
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
            BudgetRefusal::BudgetInsufficient { .. } => "BUDGET_INSUFFICIENT",
        }
    }
}

impl fmt::Display for BudgetRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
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

    pub fn reserve(
        &mut self,
        calls: u64,
        cost_units: u64,
        token_units: u64,
        label: impl Into<String>,
    ) -> Result<&BudgetLedgerEntry, BudgetRefusal> {
        let next_calls = self.spent_calls.checked_add(calls);
        let next_cost = self.spent_cost_units.checked_add(cost_units);
        let next_tokens = self.spent_token_units.checked_add(token_units);

        let over = match (next_calls, next_cost, next_tokens) {
            (Some(nc), Some(nk), Some(nt)) => {
                nc > self.max_calls || nk > self.max_cost_units || nt > self.max_token_units
            }
            _ => true,
        };
        if over {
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

        self.spent_calls = next_calls.expect("checked");
        self.spent_cost_units = next_cost.expect("checked");
        self.spent_token_units = next_tokens.expect("checked");
        self.ledger.push(BudgetLedgerEntry {
            label: label.into(),
            calls,
            cost_units,
            token_units,
            cost_unit_kind: COST_UNIT_KIND,
            authority_effect: None,
        });
        Ok(self.ledger.last().expect("just pushed"))
    }

    pub fn exhausted(&self) -> bool {
        self.spent_calls >= self.max_calls
            || (self.max_cost_units > 0 && self.spent_cost_units >= self.max_cost_units)
            || (self.max_token_units > 0 && self.spent_token_units >= self.max_token_units)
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
    }
}
