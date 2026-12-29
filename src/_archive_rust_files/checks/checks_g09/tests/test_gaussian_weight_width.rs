fn numerator_mass(block: &[(i64, i64)]) -> i64 {
    block.iter().map(|&(re, im)| re * re + im * im).sum()
}

#[test]
fn bounded_single_coordinate_search_refuses_both_thirds() {
    for denominator in 1_i64..=45 {
        for re in -30_i64..=30 {
            for im in -30_i64..=30 {
                let left = 3 * (re * re + im * im);
                assert_ne!(left, denominator * denominator);
                assert_ne!(left, 2 * denominator * denominator);
            }
        }
    }
}

#[test]
fn four_coordinates_realize_the_thirds_and_allow_quarter_turns() {
    assert_eq!(numerator_mass(&[(1, 0)]), 1);
    assert_eq!(numerator_mass(&[(1, 1)]), 2);
    let blocks = [[(1, 1), (1, 0)], [(2, 1), (1, 0)]];
    let masses = blocks.map(|block| numerator_mass(&block));
    assert_eq!(masses, [3, 6]);
    assert_eq!(masses.iter().sum::<i64>(), 9);
    for block in blocks {
        let turned = block.map(|(re, im)| (-im, re));
        assert_eq!(numerator_mass(&turned), numerator_mass(&block));
        assert_eq!(
            turned.map(|(re, im)| (-im, re)),
            block.map(|(re, im)| (-re, -im))
        );
    }
}

#[test]
fn packing_pairs_preserves_exact_mass_and_rounds_width_up() {
    for length in 0..=15 {
        let real: Vec<i64> = (0..length).map(|i| i - 7).collect();
        let packed: Vec<_> = real
            .chunks(2)
            .map(|pair| (pair[0], pair.get(1).copied().unwrap_or(0)))
            .collect();
        assert_eq!(packed.len(), real.len().div_ceil(2));
        assert_eq!(numerator_mass(&packed), real.iter().map(|x| x * x).sum());
    }
}
