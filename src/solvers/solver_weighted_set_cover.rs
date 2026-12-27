//! Exact positive-integer weighted set cover over a bounded bit universe.

/// The subset table contains at most `2^20` states.
pub const MAX_UNIVERSE_BITS: usize = 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoverError {
    UniverseTooLarge,
    Arity,
    NonpositivePrice,
    MaskOutOfBounds,
    PriceOverflow,
    Uncoverable,
}

impl std::fmt::Display for CoverError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for CoverError {}

/// Return the least total price and sorted distinct input indices covering all bits.
///
/// Each mask must fit `universe_bits` and have one strictly positive price. The
/// universe is capped at 20 bits. For a nonempty universe the sum of all prices
/// plus one must fit `u64`, reserving an unreachable-state sentinel. An empty
/// universe returns zero and no indices after shape/mask/price validation,
/// without summing prices. Equal costs keep the first witness reached by
/// ascending state and then input index; this is not global lexicographic order.
/// Time is `O(2^universe_bits * masks.len())`, space `O(2^universe_bits)`.
pub fn minimum_cost_cover(
    universe_bits: usize,
    masks: &[usize],
    prices: &[u64],
) -> Result<(u64, Vec<usize>), CoverError> {
    if universe_bits > MAX_UNIVERSE_BITS {
        return Err(CoverError::UniverseTooLarge);
    }
    if masks.len() != prices.len() {
        return Err(CoverError::Arity);
    }
    if prices.contains(&0) {
        return Err(CoverError::NonpositivePrice);
    }
    let full = (1usize << universe_bits) - 1;
    if masks.iter().any(|&mask| mask & !full != 0) {
        return Err(CoverError::MaskOutOfBounds);
    }
    if universe_bits == 0 {
        return Ok((0, Vec::new()));
    }
    let total = prices
        .iter()
        .try_fold(0u64, |acc, p| acc.checked_add(*p))
        .ok_or(CoverError::PriceOverflow)?;
    let inf = total.checked_add(1).ok_or(CoverError::PriceOverflow)?;
    let mut best = vec![inf; full + 1];
    let mut choice: Vec<Option<(usize, usize)>> = vec![None; full + 1];
    best[0] = 0;
    for state in 0..=full {
        if best[state] >= inf {
            continue;
        }
        for (t, &mask) in masks.iter().enumerate() {
            let next = state | mask;
            if next == state {
                continue;
            }
            // A progressing path cannot select a mask twice. Its cost is thus
            // a subset of the already checked positive suite-price sum.
            let cost = best[state]
                .checked_add(prices[t])
                .ok_or(CoverError::PriceOverflow)?;
            if cost < best[next] {
                best[next] = cost;
                choice[next] = Some((state, t));
            }
        }
    }
    let mut witness = Vec::new();
    let mut state = full;
    while state != 0 {
        let (prev, t) = choice[state].ok_or(CoverError::Uncoverable)?;
        witness.push(t);
        state = prev;
    }
    witness.sort_unstable();
    witness.dedup();
    Ok((best[full], witness))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Enumerate input subsets rather than replaying the production state DP.
    fn subset_oracle(bits: usize, masks: &[usize], prices: &[u64]) -> Option<u64> {
        let full = (1usize << bits) - 1;
        (0..1usize << masks.len())
            .filter_map(|subset| {
                let mut covered = 0;
                let mut cost = 0;
                for i in 0..masks.len() {
                    if subset & (1 << i) != 0 {
                        covered |= masks[i];
                        cost += prices[i];
                    }
                }
                (covered == full).then_some(cost)
            })
            .min()
    }

    #[test]
    fn bounded_costs_match_independent_subset_enumeration() {
        for bits in 0..=3 {
            let radix = 1usize << bits;
            for mut encoded in 0..radix.pow(4) {
                let masks: Vec<_> = (0..4)
                    .map(|_| {
                        let mask = encoded % radix;
                        encoded /= radix;
                        mask
                    })
                    .collect();
                for prices in [[1, 2, 3, 4], [3, 3, 3, 3], [9, 2, 4, 1]] {
                    let expected = subset_oracle(bits, &masks, &prices);
                    let actual = minimum_cost_cover(bits, &masks, &prices);
                    match expected {
                        None => assert_eq!(actual, Err(CoverError::Uncoverable)),
                        Some(cost) => {
                            let (got, witness) = actual.unwrap();
                            assert_eq!(got, cost, "{bits} {masks:?} {prices:?}");
                            assert!(witness.windows(2).all(|w| w[0] < w[1]));
                            assert_eq!(witness.iter().map(|&i| prices[i]).sum::<u64>(), cost);
                            assert_eq!(witness.iter().fold(0, |m, &i| m | masks[i]), radix - 1);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn literal_ties_keep_first_reached_and_sorted_witnesses() {
        assert_eq!(
            minimum_cost_cover(2, &[1, 2, 3], &[1, 1, 2]),
            Ok((2, vec![2]))
        );
        assert_eq!(minimum_cost_cover(2, &[3, 3], &[2, 2]), Ok((2, vec![0])));
        assert_eq!(
            minimum_cost_cover(3, &[3, 6, 5], &[1, 1, 1]),
            Ok((2, vec![0, 1]))
        );
        assert_eq!(
            minimum_cost_cover(2, &[3, 1, 2], &[10, 1, 1]),
            Ok((2, vec![1, 2]))
        );
    }

    #[test]
    fn full_width_prices_skip_redundant_transitions() {
        assert_eq!(
            minimum_cost_cover(1, &[1], &[u64::MAX - 1]),
            Ok((u64::MAX - 1, vec![0]))
        );
        assert_eq!(
            minimum_cost_cover(2, &[1, 2], &[u64::MAX - 3, 1]),
            Ok((u64::MAX - 2, vec![0, 1]))
        );
        assert_eq!(
            minimum_cost_cover(1, &[1], &[u64::MAX]),
            Err(CoverError::PriceOverflow)
        );
        assert_eq!(
            minimum_cost_cover(1, &[1, 0], &[u64::MAX, 1]),
            Err(CoverError::PriceOverflow)
        );
    }

    #[test]
    fn empty_universe_keeps_zero_cost_before_price_sum() {
        assert_eq!(minimum_cost_cover(0, &[], &[]), Ok((0, vec![])));
        assert_eq!(
            minimum_cost_cover(0, &[0, 0], &[u64::MAX, u64::MAX]),
            Ok((0, vec![]))
        );
        assert_eq!(
            minimum_cost_cover(1, &[], &[]),
            Err(CoverError::Uncoverable)
        );
        assert_eq!(
            minimum_cost_cover(2, &[1, 0], &[1, 1]),
            Err(CoverError::Uncoverable)
        );
    }

    #[test]
    fn malformed_inputs_have_typed_refusals() {
        assert_eq!(
            minimum_cost_cover(21, &[], &[]),
            Err(CoverError::UniverseTooLarge)
        );
        assert_eq!(minimum_cost_cover(1, &[1], &[]), Err(CoverError::Arity));
        assert_eq!(
            minimum_cost_cover(1, &[1], &[0]),
            Err(CoverError::NonpositivePrice)
        );
        assert_eq!(
            minimum_cost_cover(1, &[2], &[1]),
            Err(CoverError::MaskOutOfBounds)
        );
        assert_eq!(
            minimum_cost_cover(0, &[1], &[1]),
            Err(CoverError::MaskOutOfBounds)
        );
    }

    #[test]
    fn twenty_point_boundary_is_supported() {
        assert_eq!(
            minimum_cost_cover(20, &[(1 << 20) - 1], &[7]),
            Ok((7, vec![0]))
        );
    }
}
