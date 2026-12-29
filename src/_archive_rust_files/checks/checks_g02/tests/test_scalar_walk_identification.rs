//! Exact five-site controls for the restricted experiments of OWE-10601.
use checks_g02::scalar_walk_no_mixing::{apply, circulant, coined_step, is_unitary, q, G, Q};
use std::collections::BTreeSet;

const PERIOD: usize = 5;
type State = Vec<(G, G)>;

fn coin() -> [[G; 2]; 2] {
    [[G::r(3, 5), G::r(4, 5)], [G::r(-4, 5), G::r(3, 5)]]
}

fn basis(input: usize) -> State {
    let mut state = vec![(G::zero(), G::zero()); PERIOD];
    if input % 2 == 0 {
        state[input / 2].0 = G::one();
    } else {
        state[input / 2].1 = G::one();
    }
    state
}

fn site_mass(state: &[(G, G)]) -> Vec<Q> {
    state.iter().map(|(u, d)| u.norm() + d.norm()).collect()
}

fn five_site_matrix(coin: &[[G; 2]; 2]) -> Vec<Vec<G>> {
    let size = PERIOD * 2;
    let mut rows = vec![vec![G::zero(); size]; size];
    for column in 0..size {
        let state = coined_step(PERIOD, coin, &basis(column));
        for (site, (u, d)) in state.into_iter().enumerate() {
            rows[2 * site][column] = u;
            rows[2 * site + 1][column] = d;
        }
    }
    rows
}

#[test]
fn full_five_site_operator_and_selected_trajectory() {
    let c = coin();
    let m = five_site_matrix(&c);
    let size = PERIOD * 2;
    let mut adj = vec![vec![G::zero(); size]; size];
    for (out, row) in m.iter().enumerate() {
        for (input, entry) in row.iter().enumerate() {
            let shift = if out % 2 == 0 { 1 } else { PERIOD - 1 };
            let dest = (input / 2 + shift) % PERIOD;
            let expected = if out / 2 == dest { c[out % 2][input % 2].clone() } else { G::zero() };
            assert_eq!(entry, &expected, "row {out}, column {input}");
            adj[input][out] = entry.conj();
        }
    }
    assert!(is_unitary(&m));
    assert!(is_unitary(&adj));
    let one = coined_step(PERIOD, &c, &basis(0));
    assert_eq!(site_mass(&one), [q(0, 1), q(9, 25), q(0, 1), q(0, 1), q(16, 25)]);
    let scalar_right = circulant(PERIOD, &[G::one(), G::zero(), G::zero()], 1);
    let s0: Vec<_> = basis(0).into_iter().map(|(first, _)| first).collect();
    let s1 = apply(&scalar_right, &s0);
    let s2 = apply(&scalar_right, &s1);
    let mass1: Vec<_> = s1.iter().map(G::norm).collect();
    let mass2: Vec<_> = s2.iter().map(G::norm).collect();
    assert_eq!(mass1, [q(0, 1), q(1, 1), q(0, 1), q(0, 1), q(0, 1)]);
    assert_eq!(mass2, [q(0, 1), q(0, 1), q(1, 1), q(0, 1), q(0, 1)]);
    assert_ne!(mass1, site_mass(&one));
    let two = coined_step(PERIOD, &c, &one);
    assert_ne!(mass2, site_mass(&two));
    assert_eq!(two[0], (G::r(-16, 25), G::r(-12, 25)));
    assert_eq!(site_mass(&two), [q(16, 25), q(0, 1), q(81, 625), q(144, 625), q(0, 1)]);

    // This mutant agrees even on the entire first output state and its mass.
    // The other columns reveal its nonorthogonal pair of coin columns.
    let mut bad = coin();
    bad[0][1] = G::r(-4, 5);
    assert_eq!(coined_step(PERIOD, &bad, &basis(0)), one);
    assert!(!is_unitary(&five_site_matrix(&bad)));
}

#[test]
fn flipping_one_return_amplitude_preserves_current_masses_but_changes_the_next() {
    let c = coin();
    let one = coined_step(PERIOD, &c, &basis(0));
    let two = coined_step(PERIOD, &c, &one);
    let mut flipped = two.clone();
    flipped[0].0 = G::r(-1, 1).mul(&flipped[0].0);
    assert_eq!(site_mass(&flipped), site_mass(&two));
    let three = coined_step(PERIOD, &c, &two);
    let other = coined_step(PERIOD, &c, &flipped);
    assert_eq!(three[1].0, G::r(-96, 125));
    assert_eq!(other[1].0, G::zero());
    assert_eq!(site_mass(&three)[1], q(10512, 15625));
    assert_eq!(site_mass(&other)[1], q(1296, 15625));
}

#[test]
fn identifications_change_the_active_history_graph() {
    let matrix = five_site_matrix(&coin());
    let mut active = BTreeSet::from([0]);
    let mut resolved = BTreeSet::new();
    let mut sites = BTreeSet::new();
    for time in 0..2 {
        let mut following = BTreeSet::new();
        for input in active {
            for (out, row) in matrix.iter().enumerate() {
                if !row[input].is_zero() {
                    resolved.insert(((time, input), (time + 1, out)));
                    sites.insert(((time, input / 2), (time + 1, out / 2)));
                    following.insert(out);
                }
            }
        }
        active = following;
    }
    // Every vertex was reached from one root, so E−V+1 gives cycle rank.
    for (edges, expected) in [(resolved, (7, 6, 0)), (sites, (6, 6, 1))] {
        let vertices: BTreeSet<_> = edges.iter().flat_map(|&(a, b)| [a, b]).collect();
        assert_eq!((vertices.len(), edges.len(), edges.len() + 1 - vertices.len()), expected);
    }
}

#[test]
fn extreme_lag_alias_disappears_after_twice_the_span() {
    // At p=8 the two extreme correlations at lag ±4 merge. Below the
    // strict bound the very same width-four tap family can be unitary.
    let a = G::new(q(1, 2), q(1, 2));
    let c = G::new(q(1, 2), q(-1, 2));
    let taps = [a, G::zero(), G::zero(), G::zero(), c];
    assert!(is_unitary(&circulant(8, &taps, 2)));
    assert!(!is_unitary(&circulant(9, &taps, 2)));
}
