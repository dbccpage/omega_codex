//! Wall clock adapter for domain time budgets (ALEPHIR_REFACTOR_006).
//!
//! AuthorityEffect: None.

use crate::domain::expr::ElapsedClock;
use std::time::Instant;

impl ElapsedClock for Instant {
    fn elapsed_ms(&self) -> u64 {
        u64::try_from(self.elapsed().as_millis()).unwrap_or(u64::MAX)
    }
}
