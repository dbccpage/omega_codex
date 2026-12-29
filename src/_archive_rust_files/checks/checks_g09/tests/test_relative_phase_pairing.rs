fn norm((re, im): (i64, i64)) -> i64 {
    re * re + im * im
}

fn quarter_turn((re, im): (i64, i64)) -> (i64, i64) {
    (-im, re)
}

fn add((re, im): (i64, i64), (other_re, other_im): (i64, i64)) -> (i64, i64) {
    (re + other_re, im + other_im)
}

fn coupled(x: (i64, i64), y: (i64, i64)) -> i64 {
    norm(x) + norm(y) + norm(add(x, y))
}

#[test]
fn normalized_thirds_distinguish_common_and_relative_quarter_turns() {
    let first = [(1, 1), (1, 0)];
    let second = [(2, 1), (1, 0)];
    assert_eq!(first.into_iter().map(norm).sum::<i64>(), 3);
    assert_eq!(second.into_iter().map(norm).sum::<i64>(), 6);

    // With c=1/2 the coupled form is half the sum of three squared norms.
    // The input denominator is 3, so these numerators have denominator 18.
    let readout = |left: [(i64, i64); 2], right: [(i64, i64); 2]| {
        left.into_iter()
            .zip(right)
            .map(|(x, y)| coupled(x, y))
            .sum::<i64>()
    };
    assert_eq!(readout(first, second), 26);
    assert_eq!(
        readout(first.map(quarter_turn), second.map(quarter_turn)),
        26
    );
    assert_eq!(readout(first, second.map(quarter_turn)), 20);
}

#[test]
fn two_antipodal_comparisons_detect_independent_components() {
    for real in -12_i64..=12 {
        for imaginary in -12_i64..=12 {
            let energy = |(y_real, y_imaginary): (i64, i64)| {
                2 + 2 * norm((y_real, y_imaginary)) + 2 * (real * y_real - imaginary * y_imaginary)
            };
            let real_hidden = energy((1, 0)) == energy((-1, 0));
            let imaginary_hidden = energy((0, 1)) == energy((0, -1));
            assert_eq!(real_hidden, real == 0);
            assert_eq!(imaginary_hidden, imaginary == 0);
        }
    }
}
