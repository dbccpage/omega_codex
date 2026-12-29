//! Finite comparison for the exact four-step return of two fixed-point-free partners.

fn matchings(size: usize) -> Vec<Vec<usize>> {
    fn fill(partners: &mut [usize], out: &mut Vec<Vec<usize>>) {
        let unpaired = partners.len();
        let Some(first) = partners.iter().position(|&p| p == unpaired) else {
            out.push(partners.to_vec());
            return;
        };
        for second in first + 1..unpaired {
            if partners[second] == unpaired {
                partners[first] = second;
                partners[second] = first;
                fill(partners, out);
                partners[first] = unpaired;
                partners[second] = unpaired;
            }
        }
    }

    let mut out = Vec::new();
    fill(&mut vec![size; size], &mut out);
    out
}

fn composed(left: &[usize], right: &[usize]) -> Vec<usize> {
    left.iter().map(|&x| right[x]).collect()
}

fn involutive(map: &[usize]) -> bool {
    map.iter().enumerate().all(|(x, &image)| map[image] == x)
}

fn free(map: &[usize]) -> bool {
    map.iter().enumerate().all(|(x, &image)| image != x)
}

fn orbit(step: &[usize], seed: usize) -> Vec<usize> {
    let mut points = vec![seed];
    let mut next = step[seed];
    while next != seed {
        assert!(
            !points.contains(&next),
            "permutation orbit must return to its seed"
        );
        points.push(next);
        next = step[next];
    }
    points
}

#[test]
fn ordered_matchings_through_eight_positions() {
    let mut all_pairs = 0;
    let mut exact_four_pairs = 0;
    let mut exact_four_seeds = 0;
    for (size, count) in [1, 0, 1, 0, 3, 0, 15, 0, 105].into_iter().enumerate() {
        let maps = matchings(size);
        assert_eq!(maps.len(), count);
        assert!(maps.iter().all(|map| involutive(map) && free(map)));
        let mut identity_count = 0;
        let mut square_identity_count = 0;
        for left in &maps {
            for right in &maps {
                all_pairs += 1;
                let step = composed(left, right);
                let mut sorted = step.clone();
                sorted.sort_unstable();
                assert!(sorted.into_iter().eq(0..size));

                let identity = step.iter().copied().eq(0..size);
                let square_identity = involutive(&step);
                let reverse = composed(right, left);
                assert!(composed(&step, &reverse).into_iter().eq(0..size));
                assert!(composed(&reverse, &step).into_iter().eq(0..size));
                let commute = step == reverse;
                assert_eq!(identity, left == right);
                assert_eq!(square_identity, commute);
                identity_count += usize::from(identity);
                square_identity_count += usize::from(square_identity);

                let square = composed(&step, &step);
                let mut has_exact_four_seed = false;
                for seed in 0..size {
                    let first_row = orbit(&step, seed);
                    let even_arrivals = orbit(&square, seed);
                    let half_turn = square[seed];
                    let two_even_arrivals =
                        even_arrivals.iter().all(|&x| x == seed || x == half_turn);
                    assert_eq!(first_row.len() == 4, half_turn != seed && two_even_arrivals);
                    if first_row.len() == 4 {
                        has_exact_four_seed = true;
                        exact_four_seeds += 1;
                        let mut both_rows = first_row.clone();
                        both_rows.extend(first_row.iter().map(|&x| left[x]));
                        both_rows.sort_unstable();
                        both_rows.dedup();
                        assert_eq!(both_rows.len(), 8);
                        assert_eq!(size, 8);
                    }
                }
                exact_four_pairs += usize::from(has_exact_four_seed);
            }
        }
        assert_eq!(identity_count, count);
        assert_eq!(
            square_identity_count,
            [1, 0, 1, 0, 9, 0, 105, 0, 2625][size]
        );
    }
    assert_eq!(all_pairs, 11_261);
    assert_eq!(exact_four_pairs, 5_040);
    assert_eq!(exact_four_seeds, 40_320);
}

#[test]
fn exact_four_needs_the_right_premises() {
    let left = [3, 5, 4, 0, 2, 1];
    let right = [4, 3, 5, 1, 0, 2];
    assert!(involutive(&left) && involutive(&right) && free(&left) && free(&right));
    assert_eq!(orbit(&composed(&left, &right), 0), [0, 1, 2]);

    let free_partner = [1, 0, 3, 2];
    let fixed_partner = [2, 1, 0, 3];
    assert!(involutive(&free_partner) && involutive(&fixed_partner));
    assert!(free(&free_partner) && !free(&fixed_partner));
    for (left, right) in [
        (&free_partner, &fixed_partner),
        (&fixed_partner, &free_partner),
    ] {
        assert_eq!(orbit(&composed(left, right), 0).len(), 4);
    }

    let quarter_turn = [1, 2, 3, 0];
    let half_turn = [2, 3, 0, 1];
    assert!(!involutive(&quarter_turn) && involutive(&half_turn));
    assert!(free(&quarter_turn) && free(&half_turn));
    assert_eq!(orbit(&composed(&quarter_turn, &half_turn), 0), [0, 3, 2, 1]);
}
