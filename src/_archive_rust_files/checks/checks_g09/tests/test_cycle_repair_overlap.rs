fn cost(claims: &[i64], prices: &[i64], chart: &[usize], potential: &[i64]) -> i64 {
    claims
        .iter()
        .zip(prices)
        .enumerate()
        .map(|(edge, (claim, price))| {
            let next = (edge + 1) % chart.len();
            price * (claim - (potential[chart[next]] - potential[chart[edge]])).abs()
        })
        .sum()
}

fn rooted_values(claims: &[i64], light: usize) -> Vec<i64> {
    let charge: i64 = claims.iter().sum();
    let mut result = vec![0];
    for (i, &c) in claims[..claims.len() - 1].iter().enumerate() {
        let residual = if i == light { charge } else { 0 };
        result.push(result[i] + c - residual);
    }
    result
}

#[test]
fn overlap_check_agrees_with_direct_joint_cost_search() {
    let charts = [&[0, 1, 2][..], &[0, 3, 1, 4][..]];
    let prices = [&[3, 1, 2][..], &[2, 4, 5, 3][..]];
    let light = [1, 0];
    let mut agreeing = 0;
    let mut disagreeing = 0;
    for mut code in 0..3_u32.pow(7) {
        let entries: [i64; 7] = std::array::from_fn(|_| {
            let value = i64::from(code % 3) - 1;
            code /= 3;
            value
        });
        let claims = [&entries[..3], &entries[3..]];
        let minima: i64 = (0..2)
            .map(|i| prices[i][light[i]] * claims[i].iter().sum::<i64>().abs())
            .sum();
        let joint = |potential: &[i64]| {
            (0..2)
                .map(|i| cost(claims[i], prices[i], charts[i], potential))
                .sum::<i64>()
        };
        let mut assembled = [None; 5];
        let mut consistent = true;
        for i in 0..2 {
            for (&vertex, value) in charts[i].iter().zip(rooted_values(claims[i], light[i])) {
                if let Some(previous) = assembled[vertex] {
                    consistent &= previous == value;
                } else {
                    assembled[vertex] = Some(value);
                }
            }
        }
        if consistent {
            agreeing += 1;
            assert_eq!(joint(&assembled.map(|value| value.unwrap())), minima);
        } else {
            disagreeing += 1;
        }

        let mut brute = i64::MAX;
        for a in -3..=3 {
            for b in -3..=3 {
                for c in -3..=3 {
                    for d in -3..=3 {
                        brute = brute.min(joint(&[0, a, b, c, d]));
                    }
                }
            }
        }
        assert!(brute >= minima);
        assert_eq!(brute == minima, consistent);
    }
    assert_eq!(agreeing + disagreeing, 2187);
    assert!(agreeing > 0 && disagreeing > 0);
}

#[test]
fn tied_prices_allow_a_different_compatible_minimum() {
    let claims = [[0, 0], [1, 0]];
    let chart = [0, 1];
    let prices = [1, 1];
    assert_ne!(rooted_values(&claims[0], 1), rooted_values(&claims[1], 1));
    assert_eq!(
        cost(&claims[0], &prices, &chart, &[0, 0]) + cost(&claims[1], &prices, &chart, &[0, 0]),
        1,
    );
}
