fn cost(claims: &[i64], prices: &[i64], potentials: &[i64]) -> i64 {
    claims
        .iter()
        .zip(prices)
        .enumerate()
        .map(|(i, (&claim, &price))| {
            price * (claim - (potentials[(i + 1) % claims.len()] - potentials[i])).abs()
        })
        .sum()
}

fn two_edge_minimum(claims: [i64; 2], prices: [i64; 2]) -> i64 {
    (-4..=4)
        .map(|p| cost(&claims, &prices, &[0, p]))
        .min()
        .unwrap()
}

fn paired_minimum(
    left_claims: [i64; 2],
    right_claims: [i64; 2],
    left_prices: [i64; 2],
    right_prices: [i64; 2],
) -> i64 {
    let claims = left_claims
        .into_iter()
        .flat_map(|x| right_claims.map(|y| x * y))
        .collect::<Vec<_>>();
    let prices = [left_prices[0].min(left_prices[1]) * right_prices[0].min(right_prices[1]); 4];
    let mut minimum = cost(&claims, &prices, &[0, 0, 0, 0]);
    for p in -4..=4 {
        for q in -4..=4 {
            for r in -4..=4 {
                minimum = minimum.min(cost(&claims, &prices, &[0, p, q, r]));
            }
        }
    }
    minimum
}

#[test]
fn paired_cycle_minimum_matches_product_of_separate_minima() {
    let inputs: Vec<_> = (-1..=1)
        .flat_map(|a| (-1..=1).map(move |b| [a, b]))
        .collect();
    let left_prices = [3, 2];
    let right_prices = [1, 4];
    for &left in &inputs {
        for &right in &inputs {
            let expected =
                two_edge_minimum(left, left_prices) * two_edge_minimum(right, right_prices);
            assert_eq!(
                paired_minimum(left, right, left_prices, right_prices),
                expected
            );
        }
    }
}

#[test]
fn permuting_the_right_sectors_changes_the_matched_minimum() {
    let sectors = [[1, 1], [1, -1]];
    let evaluate = |right: [[i64; 2]; 2]| {
        sectors
            .into_iter()
            .zip(right)
            .map(|(a, b)| paired_minimum(a, b, [1, 1], [1, 1]))
            .sum::<i64>()
    };
    assert_eq!(evaluate(sectors), 4);
    assert_eq!(evaluate([sectors[1], sectors[0]]), 0);
}
