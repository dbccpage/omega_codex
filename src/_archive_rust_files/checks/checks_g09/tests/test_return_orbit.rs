fn for_each_permutation(values: &mut [usize], first: usize, visit: &mut impl FnMut(&[usize])) {
    if first == values.len() {
        visit(values);
        return;
    }
    for i in first..values.len() {
        values.swap(first, i);
        for_each_permutation(values, first + 1, visit);
        values.swap(first, i);
    }
}

#[test]
fn surviving_half_turn_and_two_even_arrivals_are_exactly_period_four() {
    let mut checked = 0;
    let mut periodic_four = 0;
    for size in 1..=6 {
        let mut values: Vec<_> = (0..size).collect();
        for_each_permutation(&mut values, 0, &mut |next| {
            for seed in 0..size {
                let mut arrival = vec![seed];
                loop {
                    let following = next[*arrival.last().unwrap()];
                    if following == seed {
                        break;
                    }
                    arrival.push(following);
                }
                checked += 1;
                let period = arrival.len();
                let half = arrival[2 % period];
                let retained = half != seed;
                let only_two_even = (0..period).all(|i| {
                    let value = arrival[(2 * i) % period];
                    value == seed || value == half
                });
                assert_eq!(retained && only_two_even, period == 4);
                periodic_four += usize::from(period == 4);
            }
        });
    }
    assert_eq!(checked, 5039);
    // Each of the n seeds lies on a four-cycle in (n-1)! permutations.
    assert_eq!(periodic_four, 24 + 120 + 720);
}

#[test]
fn inverse_cancellation_allows_a_six_step_return_with_alternating_parity() {
    let next = |x| (x + 1) % 6;
    let undo = |x| (x + 5) % 6;
    for x in 0..6 {
        assert_eq!(undo(next(x)), x);
        assert_eq!(next(undo(x)), x);
        assert_ne!(next(x) % 2, x % 2);
    }
    assert_ne!(next(next(0)), 0);
    assert_ne!(next(next(next(next(0)))), 0);
}
