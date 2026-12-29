//! TFQ-0697 (WDP-STANDALONE-RELATION-LAWS).
//!
//! Lean module mirrored on finite instances: `fm/lean/Math/WitnessedDifference/RelationLaws.lean`
//! (`original_coordinate_retained`, `update_twice`, `decoded_original_and_current`,
//! `decoder_unique_on_nonempty_relation`, `same_current_set_need_not_decode_original`).
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Relations are boolean matrices on `0..n`; the universal statements are checked on every
//! relation of a two- or three-point carrier as named in each test. A mirror, not a proof.

/// A relation on `0..n`.
pub type Rel = Vec<Vec<bool>>;

/// `Update z step report o`: `x ~ y'` iff `∃ y, z x y ∧ step y y' ∧ report y' = o`.
pub fn update(z: &Rel, step: &Rel, report: &[usize], o: usize) -> Rel {
    let n = z.len();
    (0..n)
        .map(|x| (0..n).map(|y2| report[y2] == o && (0..n).any(|y| z[x][y] && step[y][y2])).collect())
        .collect()
}

/// `Good k z c`: every related pair has both coordinates decoding to `c`.
pub fn good(k: &[usize], z: &Rel, c: usize) -> bool {
    let n = z.len();
    (0..n).all(|x| (0..n).all(|y| !z[x][y] || (k[x] == c && k[y] == c)))
}

/// The set of current values `{y | ∃ x, z x y}`.
pub fn current_set(z: &Rel) -> Vec<bool> {
    let n = z.len();
    (0..n).map(|y| (0..n).any(|x| z[x][y])).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rel(n: usize, mask: u32) -> Rel {
        (0..n).map(|x| (0..n).map(|y| mask >> (x * n + y) & 1 == 1).collect()).collect()
    }

    #[test]
    fn original_coordinate_retained_and_update_twice_on_two_points() {
        // All relations z, s, t on two points, all reports into {0, 1}, all o, p.
        for zm in 0..16 {
            for sm in 0..16 {
                let (z, s) = (rel(2, zm), rel(2, sm));
                for r in [[0usize, 0], [0, 1], [1, 0], [1, 1]] {
                    for o in 0..2 {
                        let u = update(&z, &s, &r, o);
                        for x in 0..2 {
                            for y2 in 0..2 {
                                // original_coordinate_retained
                                assert!(!u[x][y2] || (0..2).any(|y| z[x][y]));
                            }
                        }
                        for tm in 0..16 {
                            let t = rel(2, tm);
                            for q in [[0usize, 1], [1, 1]] {
                                for p in 0..2 {
                                    let uu = update(&u, &t, &q, p);
                                    for x in 0..2 {
                                        for w in 0..2 {
                                            // update_twice
                                            let direct = (0..2).any(|a| {
                                                (0..2).any(|v| {
                                                    z[x][a] && s[a][v] && r[v] == o && t[v][w] && q[w] == p
                                                })
                                            });
                                            assert_eq!(uu[x][w], direct);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn decoder_unique_on_nonempty_relation_on_three_points() {
        for zm in 0..512 {
            let z = rel(3, zm);
            for km in 0..27usize {
                let k = [km % 3, km / 3 % 3, km / 9];
                let goods: Vec<usize> = (0..3).filter(|&c| good(&k, &z, c)).collect();
                if zm == 0 {
                    // The empty relation is Good for every c: uniqueness needs non-emptiness.
                    assert_eq!(goods, vec![0, 1, 2]);
                } else {
                    assert!(goods.len() <= 1);
                }
            }
        }
    }

    #[test]
    fn same_current_set_need_not_decode_original() {
        // Bool carrier: false = 0, true = 1. Decoder k = id.
        let retained = rel(2, 0b0001); // x = false ∧ y = false
        let overwritten = rel(2, 0b0101); // (x = false ∨ x = true) ∧ y = false
        assert_eq!(current_set(&retained), current_set(&overwritten));
        assert_eq!(current_set(&retained), vec![true, false]);
        let id = [0usize, 1];
        assert!(good(&id, &retained, 0));
        assert!(!good(&id, &overwritten, 0) && !good(&id, &overwritten, 1));
    }
}
