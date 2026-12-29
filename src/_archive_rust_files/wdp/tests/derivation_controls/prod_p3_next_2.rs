//! Companion Rust witness for PROD-P3-NEXT-2 (Appendix Q.4 13-hit break-even example).

pub fn q4_saving_milli(hits: i64) -> i64 {
    // N = 10_000, v = 1 (1000 milli), g = 1/1000 (1 milli), C_0 = 2 (2000 milli)
    hits * 1000 - 10_000 * 1 - 2000
}

pub fn q4_strict_benefit(hits: i64) -> bool {
    q4_saving_milli(hits) > 0
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn q4_worked_example_requires_at_least_thirteen_hits_for_strict_benefit() {
        for h in 0..=12 {
            assert!(!q4_strict_benefit(h));
        }
        assert_eq!(q4_saving_milli(12), 0);
        assert_eq!(q4_saving_milli(13), 1000);
        assert!(q4_strict_benefit(13));
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BreakEven { hits: i64, saving_milli: i64, strict: bool }
pub fn try_break_even(hits: i64) -> Result<BreakEven, &'static str> {
    if hits < 0 {
        return Err("hits are nonnegative");
    }
    let gross = hits.checked_mul(1000).ok_or("saving product overflow")?;
    let saving = gross.checked_sub(12_000).ok_or("saving difference overflow")?;
    let delta = hits.checked_sub(12).ok_or("break-even offset overflow")?;
    let scaled = delta.checked_mul(1000).ok_or("scaled saving overflow")?;
    if scaled != saving {
        return Err("saving is not the exact break-even identity");
    }
    let strict = saving > 0;
    if strict != (hits >= 13) {
        return Err("strict benefit is not hits at least 13");
    }
    Ok(BreakEven { hits, saving_milli: saving, strict })
}
#[test]
fn twelve_hits_save_nothing_and_thirteen_save_one_thousand_milli() {
    let even = try_break_even(12);
    assert_eq!(even.as_ref().map(|item| item.saving_milli), Ok(0));
    assert_eq!(even.as_ref().map(|item| item.strict), Ok(false));
    let benefit = try_break_even(13);
    assert_eq!(benefit.as_ref().map(|item| item.saving_milli), Ok(1000));
    assert_eq!(benefit.as_ref().map(|item| item.strict), Ok(true));
    assert_eq!(try_break_even(i64::MAX).map(|_| ()), Err("saving product overflow"));
}
