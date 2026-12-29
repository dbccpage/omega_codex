fn coordinates(weights: &[u128]) -> Option<(u128, Vec<Vec<u128>>)> {
    let total = weights.iter().sum::<u128>();
    if total == 0 {
        return None;
    }
    let blocks = weights
        .iter()
        .map(|weight| {
            let count = usize::try_from(weight * total).expect("fixture coordinate count");
            vec![1; count]
        })
        .collect();
    Some((total, blocks))
}

#[test]
fn supplied_weights_recover_exact_squared_masses() {
    let mut positive = 0;
    for a in 0..=5 {
        for b in 0..=5 {
            for c in 0..=5 {
                for d in 0..=5 {
                    let weights = [a, b, c, d];
                    let Some((total, blocks)) = coordinates(&weights) else {
                        assert_eq!(weights, [0; 4]);
                        continue;
                    };
                    positive += 1;
                    let squares = |xs: &[u128]| xs.iter().map(|x| x * x).sum::<u128>();
                    let denominator = total * total;
                    assert_eq!(
                        blocks.iter().map(|xs| squares(xs)).sum::<u128>(),
                        denominator
                    );
                    assert_eq!(
                        blocks.iter().map(|xs| xs.len() as u128).sum::<u128>(),
                        denominator
                    );
                    for (&weight, block) in weights.iter().zip(&blocks) {
                        assert_eq!(squares(block) * total, weight * denominator);
                        assert_eq!(block.is_empty(), weight == 0);
                    }
                }
            }
        }
    }
    assert_eq!(positive, 1295);
    assert!(coordinates(&[]).is_none());
}
