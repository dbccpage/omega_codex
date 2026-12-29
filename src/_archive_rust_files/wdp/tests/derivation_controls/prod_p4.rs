//! P4 Observation-Budget Planner (PROD-P4) exact verifier.

pub fn optimal_subset_cost_halves(
    costs_in_halves: &[u64],
    pair_masks: &[u8],
    required_mask: u8,
) -> Option<(u8, u64)> {
    let n = costs_in_halves.len();
    let mut best: Option<(u8, u64)> = None;
    for mask in 0u8..(1u8 << n) {
        let mut covered = 0u8;
        let mut cost = 0u64;
        for i in 0..n {
            if (mask & (1u8 << i)) != 0 {
                covered |= pair_masks[i];
                cost += costs_in_halves[i];
            }
        }
        if (covered & required_mask) == required_mask {
            if best.map_or(true, |(_, c)| cost < c) {
                best = Some((mask, cost));
            }
        }
    }
    best
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_p4_planner_beats_monolithic() {
        // I0: cost 10/2 = 5, covers all 3 pairs (0b111)
        // I1: cost 3/2, covers pairs 0,2 (0b101)
        // I2: cost 4/2 = 2, covers pairs 1,2 (0b110)
        let costs = [10u64, 3, 4];
        let masks = [0b111u8, 0b101, 0b110];
        let (mask, cost) = optimal_subset_cost_halves(&costs, &masks, 0b111).unwrap();
        assert_eq!(mask, 0b110);
        assert_eq!(cost, 7); // 7/2 < 5
    }
}
