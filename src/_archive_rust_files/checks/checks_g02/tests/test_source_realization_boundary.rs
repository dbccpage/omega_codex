/// Enumerate tables independently of the Lean group argument. Fibers only
/// constrain the projection. An additive bijection must also preserve doubles.
#[test]
fn four_elements_with_equal_fiber_sizes_have_different_doubles() {
    for coarse in 0..2 {
        let cyclic: Vec<_> = (0..4).filter(|x| x % 2 == coarse).collect();
        let square: Vec<_> = (0..4).filter(|x| x / 2 == coarse).collect();
        assert_eq!((cyclic.len(), square.len()), (2, 2));
    }
    let mut bijections = 0;
    let mut additive = 0;
    for code in 0usize..256 {
        let map = [code % 4, code / 4 % 4, code / 16 % 4, code / 64];
        if !(0..4).all(|i| (0..i).all(|j| map[i] != map[j])) {
            continue;
        }
        bijections += 1;
        if (0..4).all(|x| (0..4).all(|y| map[x ^ y] == (map[x] + map[y]) % 4)) {
            additive += 1;
        }
    }
    assert_eq!((bijections, additive), (24, 0));
}

/// A stage point is a canonical residue. Cross-multiplication compares its
/// circular distance with the open radius 2^-k, using integer arithmetic.
fn inside_arc(k: u32, n: u32, residue: u64) -> bool {
    let order = 1u64 << n;
    assert!(residue < order);
    residue.min(order - residue) * (1u64 << k) < order
}

#[test]
fn dyadic_arc_isolation_depends_on_the_comparison_carrier() {
    for n in 0..=10 {
        for a in 0..(1u64 << n) {
            assert_eq!(inside_arc(n, n, a), a == 0);
            for k in 0..=10 {
                assert_eq!(inside_arc(k, n, a), inside_arc(k, n + 1, 2 * a));
            }
        }
        assert!(inside_arc(n, n + 1, 1));
        // A closed arc would incorrectly include the nearest nonzero point
        // even at the original stage (for n>0).
        if n > 0 {
            assert!(!inside_arc(n, n, 1));
        }
    }
}

#[test]
fn every_sampled_inverse_three_prefix_has_an_integer_witness() {
    let mut previous = 0;
    for n in 1..=12 {
        let modulus = 1i32 << n;
        let witness = (0..modulus)
            .find(|x| (3 * x) % modulus == 1)
            .expect("odd three is invertible modulo each power of two");
        assert_eq!(witness % (modulus / 2), previous);
        previous = witness;
    }
    // The integer supplied at the first depth fails at a later depth.
    assert_eq!(3 % 2, 1);
    assert_ne!(3 % 4, 1);
}
