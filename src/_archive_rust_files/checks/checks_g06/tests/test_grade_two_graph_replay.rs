use checks_g06::tree_dominant_chord::{admit, cycles, tight_potential, Edge, Rat};
use num_traits::Zero;

fn replay_trees(n: usize, edges: &[Edge], cochain: &[i64]) -> (usize, usize) {
    let cochain: Vec<_> = cochain
        .iter()
        .map(|&c| Rat::from_integer(c.into()))
        .collect();
    let mut trees = 0;
    let mut obstructed = 0;
    for mask in 0..(1usize << edges.len()) {
        if mask.count_ones() as usize != n - 1 {
            continue;
        }
        let tree: Vec<_> = (0..edges.len()).filter(|i| mask & (1 << i) != 0).collect();
        if admit(n, edges, &tree).is_err() {
            continue;
        }
        trees += 1;
        let potential = tight_potential(n, edges, &tree, &cochain);
        let residual: Vec<_> = edges
            .iter()
            .zip(&cochain)
            .map(|(&(u, v), claim)| claim - (&potential[v] - &potential[u]))
            .collect();
        assert!(tree.iter().all(|&i| residual[i].is_zero()));

        let (chords, cycles) = cycles(n, edges, &tree);
        assert_eq!(chords.len(), edges.len() + 1 - n);
        assert_eq!(cycles.len(), chords.len());
        for (&chord, cycle) in chords.iter().zip(cycles) {
            let pairing: Rat = cycle
                .iter()
                .zip(&cochain)
                .map(|(&sign, claim)| claim * Rat::from_integer(sign.into()))
                .sum();
            assert_eq!(residual[chord], pairing);
        }
        obstructed += usize::from(chords.iter().any(|&i| !residual[i].is_zero()));
    }
    (trees, obstructed)
}

#[test]
fn diamond_and_prism_replay_every_tree_and_chord() {
    let diamond = [(0, 1), (1, 2), (0, 2), (1, 3), (2, 3)];
    let prism = [
        (0, 1),
        (1, 2),
        (0, 2),
        (3, 4),
        (4, 5),
        (3, 5),
        (0, 3),
        (1, 4),
        (2, 5),
    ];
    assert_eq!(replay_trees(4, &diamond, &[0, 0, -1, 0, 1]), (8, 8));
    assert_eq!(
        replay_trees(6, &prism, &[0, 0, 0, 0, 0, 0, 1, -1, 0]),
        (75, 75)
    );
    assert_eq!(replay_trees(4, &diamond, &[1, 1, 2, 2, 1]), (8, 0));
    assert_eq!(replay_trees(6, &prism, &[0; 9]), (75, 0));
}
