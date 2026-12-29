//! Finite regressions for OWE-10702. A coordinate is the bit mask of a subset.
use checks_g02::six_j::{area2, ladder};
use num_rational::Ratio;

fn flips(n: usize, vector: &[i64]) -> (Vec<i64>, Vec<i64>) {
    assert_eq!(vector.len(), 1 << n);
    let mut raised = vec![0; vector.len()];
    let mut lowered = vec![0; vector.len()];
    for (subset, &coefficient) in vector.iter().enumerate() {
        for site in 0..n {
            let bit = 1 << site;
            if subset & bit == 0 {
                raised[subset | bit] += coefficient;
            } else {
                lowered[subset ^ bit] += coefficient;
            }
        }
    }
    (raised, lowered)
}

fn casimir(n: usize, vector: &[i64]) -> Vec<i64> {
    let (raised, _) = flips(n, vector);
    let (_, lower_after_raise) = flips(n, &raised);
    lower_after_raise
        .iter()
        .enumerate()
        .map(|(subset, lr)| {
            let k = 2 * i64::from(subset.count_ones()) - n as i64;
            4 * lr + (k * k + 2 * k) * vector[subset]
        })
        .collect()
}

fn embed(layer_coordinates: &[i64]) -> Vec<i64> {
    let n = layer_coordinates.len() - 1;
    (0usize..1 << n)
        .map(|s| layer_coordinates[s.count_ones() as usize])
        .collect()
}

fn choose(n: usize, r: usize) -> i64 {
    (0..r).fold(1, |count, i| count * (n - i) as i64 / (i + 1) as i64)
}

fn dot(left: &[i64], right: &[i64]) -> i64 {
    assert_eq!(left.len(), right.len());
    left.iter().zip(right).map(|(a, b)| a * b).sum()
}

#[test]
fn every_subset_layer_through_eight_sites() {
    let mut layers_checked = 0;
    for n in 0usize..=8 {
        for r in 0..=n {
            let mut layer = vec![0; n + 1];
            layer[r] = 1;
            let vector = embed(&layer);
            let (raised, lowered) = flips(n, &vector);

            let mut expected_raise = vec![0; n + 1];
            if r < n {
                expected_raise[r + 1] = (r + 1) as i64;
            }
            let mut expected_lower = vec![0; n + 1];
            if r > 0 {
                expected_lower[r - 1] = (n - r + 1) as i64;
            }
            assert_eq!(raised, embed(&expected_raise), "raising n={n}, r={r}");
            assert_eq!(lowered, embed(&expected_lower), "lowering n={n}, r={r}");

            let norm = dot(&vector, &vector);
            let raised_norm = dot(&raised, &raised);
            assert_eq!(norm, choose(n, r));
            assert_eq!(raised_norm, ((n - r) * (r + 1)) as i64 * norm);
            let label = 2 * r as i64 - n as i64;
            assert_eq!(4 * raised_norm, ladder(n as i64, label) * norm);
            let scaled: Vec<_> = vector.iter().map(|c| area2(n as i64) * c).collect();
            assert_eq!(casimir(n, &vector), scaled, "Casimir n={n}, r={r}");
            layers_checked += 1;
        }
    }
    assert_eq!(layers_checked, 45);
}

#[test]
fn two_site_matrices_and_symmetric_sector_boundary() {
    // Columns in basis order ∅, {1}, {2}, {1,2}.
    let raising = [[0, 1, 1, 0], [0, 0, 0, 1], [0, 0, 0, 1], [0; 4]];
    let lowering = [[0; 4], [1, 0, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0]];
    for i in 0..4 {
        let mut basis = [0; 4];
        basis[i] = 1;
        let (r, l) = flips(2, &basis);
        assert_eq!(r, raising[i]);
        assert_eq!(l, lowering[i]);
    }
    let symmetric = [0, 1, 1, 0];
    let antisymmetric = [0, 1, -1, 0];
    assert_eq!(casimir(2, &symmetric), [0, 8, 8, 0]);
    assert_eq!(casimir(2, &antisymmetric), [0; 4]);

    let (raised, _) = flips(2, &symmetric);
    let top = [0, 0, 0, 1];
    let (_, lowered) = flips(2, &top);
    let weighted_dot = |a: &[i64], b: &[i64]| dot(a, b) + 3 * a[3] * b[3];
    // Only the top layer changes weight; exchanging the sites preserves it.
    assert_eq!(
        Ratio::new(dot(&raised, &raised), dot(&symmetric, &symmetric)),
        Ratio::from_integer(2)
    );
    assert_eq!(
        Ratio::new(
            weighted_dot(&raised, &raised),
            weighted_dot(&symmetric, &symmetric)
        ),
        Ratio::from_integer(8)
    );
    assert_eq!(dot(&raised, &top), dot(&symmetric, &lowered));
    assert_ne!(
        weighted_dot(&raised, &top),
        weighted_dot(&symmetric, &lowered)
    );
}

#[test]
fn compression_preserves_mixed_vectors_with_binomial_gram() {
    let n = 3;
    let x = [2, -3, 4, 1];
    let y = [-1, 5, 2, -2];
    let gx: Vec<_> = x
        .iter()
        .enumerate()
        .map(|(r, c)| choose(n, r) * c)
        .collect();
    let full_dot = dot(&embed(&x), &embed(&y));
    assert_eq!(full_dot, dot(&gx, &y));
    assert_ne!(full_dot, dot(&x, &y));
    let (raised, lowered) = flips(n, &embed(&x));
    let mut compressed_raise = [0; 4];
    let mut compressed_lower = [0; 4];
    for r in 0..n {
        compressed_raise[r + 1] = (r + 1) as i64 * x[r];
        compressed_lower[r] = (n - r) as i64 * x[r + 1];
    }
    assert_eq!(raised, embed(&compressed_raise));
    assert_eq!(lowered, embed(&compressed_lower));
}

#[test]
fn calibrated_rival_squared_readings() {
    let readings = |n| {
        let normalized_casimir = Ratio::new(area2(n), area2(1));
        (normalized_casimir, normalized_casimir * normalized_casimir)
    };
    assert_eq!(readings(0), (0.into(), 0.into()));
    assert_eq!(readings(1), (1.into(), 1.into()));
    assert_eq!(readings(2), (Ratio::new(8, 3), Ratio::new(64, 9)));
    assert_eq!(readings(3), (5.into(), 25.into()));
}

#[test]
fn finite_calibration_panels_leave_another_reading() {
    // Integer numerators for squared readings with common denominator nine.
    for panel in [vec![], vec![1], vec![3, 1, 3], vec![7, 2, 0]] {
        let cutoff = panel.iter().copied().max().unwrap_or(1).max(1);
        let reference = |n| 3 * area2(n);
        let delayed = |n| {
            let excess = (area2(n) - area2(cutoff)).max(0);
            reference(n) + excess * excess
        };
        assert_eq!(delayed(1), 9);
        assert!(panel.into_iter().all(|n| delayed(n) == reference(n)));
        assert!((0..=cutoff).all(|n| delayed(n) == reference(n)));
        assert!(delayed(cutoff + 1) > reference(cutoff + 1));
        assert!((0..=cutoff + 2).all(|n| delayed(n) < delayed(n + 1)));
    }
}

#[test]
fn realized_panels_test_sums_of_squared_readings() {
    let first = [2; 3]; // three spin-one hits
    let second = [1; 8]; // eight spin-half hits
    let totals = |panel: &[i64]| {
        panel.iter().copied().map(area2).fold(
            (0, 0, 0),
            |(signal, root, rival), k| (signal + k, root + 3 * k, rival + k * k),
        )
    };
    assert_eq!(totals(&first), (24, 72, 192));
    assert_eq!(totals(&second), (24, 72, 72));
}
