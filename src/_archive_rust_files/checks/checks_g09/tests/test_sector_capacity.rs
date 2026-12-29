fn minimum_on_two_cycles(charges: [i64; 2]) -> i64 {
    let cycle_cost = |charge: i64, leaf: i64| (charge - leaf).abs() + leaf.abs();
    (-4..=4)
        .flat_map(|first| (-4..=4).map(move |second| (first, second)))
        .map(|(first, second)| cycle_cost(charges[0], first) + cycle_cost(charges[1], second))
        .min()
        .unwrap()
}

#[test]
fn shared_root_minimum_fails_the_parallelogram_after_squaring() {
    let [a, b, plus, minus] = [[1, 0], [0, 1], [1, 1], [1, -1]].map(minimum_on_two_cycles);
    assert_eq!([a, b, plus, minus], [1, 1, 2, 2]);
    assert_eq!(plus * plus + minus * minus, 8);
    assert_eq!(2 * (a * a + b * b), 4);
}

#[test]
fn calibrated_capacity_polarizes_to_weighted_dot() {
    let weights = [2, 3, 7];
    let value = |u: [i64; 3]| {
        weights
            .into_iter()
            .zip(u)
            .map(|(d, x)| d * x * x)
            .sum::<i64>()
    };
    for a in -4..=4 {
        for b in -4..=4 {
            let u = [a, b, a - b];
            let v = [b, -a, a + b];
            let plus = std::array::from_fn(|i| u[i] + v[i]);
            let minus = std::array::from_fn(|i| u[i] - v[i]);
            let dot: i64 = weights
                .into_iter()
                .zip(u)
                .zip(v)
                .map(|((d, x), y)| d * x * y)
                .sum();
            assert_eq!(value(plus) + value(minus), 2 * (value(u) + value(v)));
            assert_eq!(value(plus) - value(minus), 4 * dot);
        }
    }
}
