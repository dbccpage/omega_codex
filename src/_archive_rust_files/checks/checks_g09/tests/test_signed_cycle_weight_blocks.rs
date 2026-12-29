fn charge(claims: &[i64], lightest: i64) -> i64 {
    lightest * claims.iter().sum::<i64>()
}

fn shift<const N: usize>(claims: [i64; N], potential: [i64; N]) -> [i64; N] {
    std::array::from_fn(|i| claims[i] - (potential[(i + 1) % N] - potential[i]))
}

fn signed_blocks(charges: [i64; 2]) -> Option<(i64, [Vec<i64>; 2])> {
    let total: i64 = charges.iter().map(|x| x.abs()).sum();
    (total > 0).then(|| {
        let blocks = charges.map(|x| vec![x.signum(); (x.abs() * total) as usize]);
        (total, blocks)
    })
}

#[test]
fn cycle_sign_and_squared_mass_survive_common_gauge_changes() {
    let mut positive = 0;
    let mut zero = 0;
    for mut code in 0..3_u32.pow(7) {
        let data: [i64; 7] = std::array::from_fn(|_| {
            let x = i64::from(code % 3) - 1;
            code /= 3;
            x
        });
        let triangle = [data[0], data[1], data[2]];
        let square = [data[3], data[4], data[5], data[6]];
        let charges = [charge(&triangle, 1), charge(&square, 2)];
        let gauge = [
            charge(&shift(triangle, [4, 9, -5]), 1),
            charge(&shift(square, [4, 3, -2, 8]), 2),
        ];
        assert_eq!(signed_blocks(charges), signed_blocks(gauge));
        if let Some((total, blocks)) = signed_blocks(charges) {
            positive += 1;
            let mut all = 0;
            for (expected, block) in charges.into_iter().zip(&blocks) {
                assert_eq!(block.iter().sum::<i64>(), expected * total);
                let squares: i64 = block.iter().map(|x| x * x).sum();
                assert_eq!(squares * total, expected.abs() * total.pow(2));
                all += squares;
            }
            assert_eq!(all, total.pow(2));
            assert_eq!(
                blocks.iter().map(Vec::len).sum::<usize>(),
                total as usize * total as usize
            );
        } else {
            zero += 1;
        }
    }
    assert_eq!((positive, zero), (2054, 133));
}

#[test]
fn same_squared_inputs_give_swapped_mixed_outputs() {
    for sign in [1, -1] {
        let (total, [first, second]) = signed_blocks([1, sign]).unwrap();
        let mut output = [0_i64; 2];
        for (x, y) in first.into_iter().zip(second) {
            output[0] += (3 * x + 4 * y).pow(2);
            output[1] += (-4 * x + 3 * y).pow(2);
        }
        assert_eq!(output.iter().sum::<i64>(), (5 * total).pow(2));
        assert_eq!(output, if sign > 0 { [98, 2] } else { [2, 98] });
    }
}
