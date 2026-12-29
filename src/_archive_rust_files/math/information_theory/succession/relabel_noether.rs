//! DER-348. A finite Noether statement for one relabelling that keeps the step cost.
//!
//! Lean module mirrored on finite instances: `WitnessedDifference.RelabelNoether`
//! (`fm/lean/Math/WitnessedDifference/RelabelNoether.lean`): `Symmetry`, `twoStepCost`, `charge`,
//! `StationaryAt`, `action_kept`, `keep_inverse`, `odd_variation`,
//! `stationary_iff_charge_kept`, `charge_conserved`, `involution_charge_zero`,
//! `shift_symmetry`, `quad_charge`, `quad_stationary_has_equal_steps`, `needs_symmetry`.
//!
//! Configurations are integers. On the finite carriers they are the residues `0..m` with a
//! cost table of `m * m` integers and the rotation by `r` as the relabelling; on the
//! integers the cost is the quadratic one and the relabelling is the shift by one. Checked
//! `i128` arithmetic; a configuration outside the carrier, a table of the wrong length and
//! overflow return `None`. The functions on a path first admit every configuration of the
//! path (`admit_for_cost`, `admit_for_maps`), so a path with no step or no interior
//! configuration is refused as well when one of its configurations is outside the carrier.
//! A mirror on finite instances, not a proof; no phase, no amplitude, nothing about a limit
//! or a physical system.

/// A per-step cost. `None` when the step is outside the carrier or the value overflows.
pub type Cost<'a> = &'a dyn Fn(i128, i128) -> Option<i128>;

/// A relabelling of the configurations. `None` outside the carrier.
pub type Map<'a> = &'a dyn Fn(i128) -> Option<i128>;

/// The cost of the two steps `x0 -> x -> x2` (Lean `twoStepCost`).
pub fn two_step_cost(l: Cost, x0: i128, x: i128, x2: i128) -> Option<i128> {
    l(x0, x)?.checked_add(l(x, x2)?)
}

/// The count carried by the step `u -> v` (Lean `charge`): the cost with the far end moved
/// forward by `s`, minus the cost with it moved back by `t`.
pub fn charge(l: Cost, s: Map, t: Map, u: i128, v: i128) -> Option<i128> {
    l(u, s(v)?)?.checked_sub(l(u, t(v)?)?)
}

/// Lean `StationaryAt`: moving the middle configuration forward and moving it back give the
/// same two-step cost.
pub fn stationary_at(l: Cost, s: Map, t: Map, x0: i128, x: i128, x2: i128) -> Option<bool> {
    Some(two_step_cost(l, x0, s(x)?, x2)? == two_step_cost(l, x0, t(x)?, x2)?)
}

/// Admits the configurations for a cost: the cost must evaluate the step from each one to
/// itself. `None` when one is outside the carrier of the cost, or when that value overflows.
pub fn admit_for_cost(l: Cost, configs: &[i128]) -> Option<()> {
    for &x in configs {
        l(x, x)?;
    }
    Some(())
}

/// Admits the configurations for a cost and a relabelling with its inverse: `admit_for_cost`,
/// and both maps must evaluate at each one.
pub fn admit_for_maps(l: Cost, s: Map, t: Map, configs: &[i128]) -> Option<()> {
    admit_for_cost(l, configs)?;
    for &x in configs {
        s(x)?;
        t(x)?;
    }
    Some(())
}

/// The action of a path: the sum of the costs of its steps, zero for a single admitted
/// configuration. `None` for the empty list and when a configuration is not admitted.
pub fn action(l: Cost, path: &[i128]) -> Option<i128> {
    if path.is_empty() {
        return None;
    }
    admit_for_cost(l, path)?;
    let mut total = 0i128;
    for w in path.windows(2) {
        total = total.checked_add(l(w[0], w[1])?)?;
    }
    Some(total)
}

/// Lean `Symmetry`, checked on the listed configurations: `t` undoes `s`, `s` undoes `t`,
/// and `s` keeps every step cost.
pub fn is_symmetry_on(l: Cost, s: Map, t: Map, configs: &[i128]) -> Option<bool> {
    for &x in configs {
        if t(s(x)?)? != x || s(t(x)?)? != x {
            return Some(false);
        }
        for &y in configs {
            if l(s(x)?, s(y)?)? != l(x, y)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

/// The entry of an `m` by `m` cost table for the step `x -> y`.
pub fn table_cost(m: usize, table: &[i128], x: i128, y: i128) -> Option<i128> {
    if m == 0 || table.len() != m.checked_mul(m)? {
        return None;
    }
    let (x, y) = (usize::try_from(x).ok()?, usize::try_from(y).ok()?);
    if x >= m || y >= m {
        return None;
    }
    table.get(x.checked_mul(m)?.checked_add(y)?).copied()
}

/// The rotation of the residues `0..m` by `r`.
pub fn rotate(m: usize, r: i128, x: i128) -> Option<i128> {
    let m = i128::try_from(m).ok()?;
    if m == 0 || x < 0 || x >= m {
        return None;
    }
    Some(x.checked_add(r)?.rem_euclid(m))
}

/// The quadratic cost `a (y - x)^2` (Lean `quad`).
pub fn quad(a: i128, x: i128, y: i128) -> Option<i128> {
    let d = y.checked_sub(x)?;
    a.checked_mul(d.checked_mul(d)?)
}

/// Whether every step of the path carries the charge of the first step. `None` for a path
/// with fewer than two configurations and when a configuration is not admitted.
pub fn charge_is_constant(l: Cost, s: Map, t: Map, path: &[i128]) -> Option<bool> {
    if path.len() < 2 {
        return None;
    }
    admit_for_maps(l, s, t, path)?;
    let first = charge(l, s, t, path[0], path[1])?;
    for w in path.windows(2) {
        if charge(l, s, t, w[0], w[1])? != first {
            return Some(false);
        }
    }
    Some(true)
}

/// Whether every interior configuration of the path is stationary; true for two admitted
/// configurations, which have no interior. `None` for a path with fewer than two
/// configurations and when a configuration is not admitted.
pub fn interior_is_stationary(l: Cost, s: Map, t: Map, path: &[i128]) -> Option<bool> {
    if path.len() < 2 {
        return None;
    }
    admit_for_maps(l, s, t, path)?;
    for w in path.windows(3) {
        if !stationary_at(l, s, t, w[0], w[1], w[2])? {
            return Some(false);
        }
    }
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every table of `m * m` entries drawn from `values`, in odometer order.
    fn tables(m: usize, values: &[i128]) -> impl Iterator<Item = Vec<i128>> + '_ {
        let len = m * m;
        let total = values.len().pow(len as u32);
        (0..total).map(move |mut code| {
            (0..len)
                .map(|_| {
                    let v = values[code % values.len()];
                    code /= values.len();
                    v
                })
                .collect()
        })
    }

    /// Every list of `len` residues below `m`.
    fn paths(m: usize, len: usize) -> Vec<Vec<i128>> {
        let total = m.pow(len as u32);
        (0..total)
            .map(|mut code| {
                (0..len)
                    .map(|_| {
                        let v = (code % m) as i128;
                        code /= m;
                        v
                    })
                    .collect()
            })
            .collect()
    }

    /// The carriers searched: residues, entry values, rotation.
    const SEARCHES: &[(usize, &[i128], i128)] = &[
        (3, &[-1, 0, 2], 1),
        (3, &[-1, 0, 2], 2),
        (4, &[0, 1], 1),
        (4, &[0, 1], 2),
        (4, &[0, 1], 3),
    ];

    /// Runs `check` on every pair of a table and a rotation of the searches in which the
    /// rotation keeps the table, and returns how many pairs that was. A table kept by more
    /// than one rotation is counted once for each.
    fn for_each_symmetric_table(mut check: impl FnMut(usize, &[i128], i128)) -> usize {
        let mut kept = 0usize;
        for &(m, values, r) in SEARCHES {
            let configs: Vec<i128> = (0..m as i128).collect();
            for table in tables(m, values) {
                let l = |x: i128, y: i128| table_cost(m, &table, x, y);
                let s = |x: i128| rotate(m, r, x);
                let t = |x: i128| rotate(m, -r, x);
                if is_symmetry_on(&l, &s, &t, &configs).expect("bounded table must evaluate") {
                    kept += 1;
                    check(m, &table, r);
                }
            }
        }
        kept
    }

    /// `odd_variation` and `stationary_iff_charge_kept`: for every table kept by the
    /// rotation and every `x0, x, x2`, the odd part of the variation is the charge before
    /// minus the charge after, and stationarity is equality of the two charges.
    #[test]
    fn stationary_exactly_when_the_charge_is_kept() {
        let mut cases = 0u64;
        let kept = for_each_symmetric_table(|m, table, r| {
            let l = |x: i128, y: i128| table_cost(m, table, x, y);
            let s = |x: i128| rotate(m, r, x);
            let t = |x: i128| rotate(m, -r, x);
            for p in paths(m, 3) {
                let (x0, x, x2) = (p[0], p[1], p[2]);
                let odd = two_step_cost(&l, x0, s(x).unwrap(), x2).unwrap()
                    - two_step_cost(&l, x0, t(x).unwrap(), x2).unwrap();
                let before = charge(&l, &s, &t, x0, x).unwrap();
                let after = charge(&l, &s, &t, x, x2).unwrap();
                assert_eq!(odd, before - after, "m={m} r={r} table={table:?} path={p:?}");
                assert_eq!(stationary_at(&l, &s, &t, x0, x, x2).unwrap(), before == after);
                cases += 1;
            }
        });
        // Pairs of table and rotation: 27 + 27 on three residues; 16 + 256 + 16 on four.
        assert_eq!(kept, 342);
        assert!(cases > 19_000);
    }

    /// `charge_conserved`: for every table kept by the rotation and every path of five
    /// configurations, the interior is stationary exactly when every step carries the
    /// charge of the first step.
    #[test]
    fn charge_is_conserved_along_stationary_paths() {
        let mut stationary_paths = 0u64;
        for_each_symmetric_table(|m, table, r| {
            let l = |x: i128, y: i128| table_cost(m, table, x, y);
            let s = |x: i128| rotate(m, r, x);
            let t = |x: i128| rotate(m, -r, x);
            for p in paths(m, 5) {
                let stationary = interior_is_stationary(&l, &s, &t, &p).unwrap();
                let constant = charge_is_constant(&l, &s, &t, &p).unwrap();
                assert_eq!(stationary, constant, "m={m} r={r} table={table:?} path={p:?}");
                stationary_paths += u64::from(stationary);
            }
        });
        assert!(stationary_paths > 100_000);
    }

    /// `action_kept` and `keep_inverse`: a rotation that keeps the table keeps the action of
    /// every path of four configurations, and so does its inverse.
    #[test]
    fn a_symmetry_keeps_the_action_of_every_path() {
        for_each_symmetric_table(|m, table, r| {
            let l = |x: i128, y: i128| table_cost(m, table, x, y);
            for p in paths(m, 4) {
                let forward: Vec<i128> = p.iter().map(|&x| rotate(m, r, x).unwrap()).collect();
                let back: Vec<i128> = p.iter().map(|&x| rotate(m, -r, x).unwrap()).collect();
                let a = action(&l, &p).unwrap();
                assert_eq!(action(&l, &forward).unwrap(), a);
                assert_eq!(action(&l, &back).unwrap(), a);
            }
        });
    }

    /// `involution_charge_zero`: the rotation of four residues by two is its own inverse and
    /// carries no charge, for every table, kept or not.
    #[test]
    fn an_involution_carries_no_charge() {
        let half = |x: i128| rotate(4, 2, x);
        for table in tables(4, &[0, 1]).step_by(97) {
            let l = |x: i128, y: i128| table_cost(4, &table, x, y);
            for u in 0..4 {
                for v in 0..4 {
                    assert_eq!(charge(&l, &half, &half, u, v), Some(0));
                }
            }
        }
    }

    /// `needs_symmetry`, widened: among the tables the rotation does not keep there are ones
    /// with a stationary configuration across which the charge changes; and the Lean
    /// fixture, the cost `x y` with the shift of the integers at `1, 5, -1`.
    #[test]
    fn without_the_symmetry_the_charge_can_change() {
        let m = 3usize;
        let configs: Vec<i128> = (0..3).collect();
        let s = |x: i128| rotate(m, 1, x);
        let t = |x: i128| rotate(m, -1, x);
        let mut broken = 0u64;
        for table in tables(m, &[-1, 0, 2]) {
            let l = |x: i128, y: i128| table_cost(m, &table, x, y);
            if is_symmetry_on(&l, &s, &t, &configs).unwrap() {
                continue;
            }
            for p in paths(m, 3) {
                let stationary = stationary_at(&l, &s, &t, p[0], p[1], p[2]).unwrap();
                let equal = charge(&l, &s, &t, p[0], p[1]).unwrap() == charge(&l, &s, &t, p[1], p[2]).unwrap();
                broken += u64::from(stationary && !equal);
            }
        }
        assert!(broken > 0);

        let product = |x: i128, y: i128| x.checked_mul(y);
        let up = |x: i128| x.checked_add(1);
        let down = |x: i128| x.checked_sub(1);
        assert_eq!(is_symmetry_on(&product, &up, &down, &[0, 1]), Some(false));
        assert_eq!(stationary_at(&product, &up, &down, 1, 5, -1), Some(true));
        assert_eq!(charge(&product, &up, &down, 1, 5), Some(2));
        assert_eq!(charge(&product, &up, &down, 5, -1), Some(10));
    }

    /// `shift_symmetry`, `quad_charge` and `quad_stationary_has_equal_steps` on the integers
    /// `-3..=3`: the shift keeps the quadratic cost, the charge of a step is `4 a` times the
    /// step, and for `a != 0` a path of four configurations has a stationary interior
    /// exactly when its three steps are equal.
    #[test]
    fn quadratic_cost_and_the_shift() {
        let up = |x: i128| x.checked_add(1);
        let down = |x: i128| x.checked_sub(1);
        let range: Vec<i128> = (-3..=3).collect();
        for a in -3..=3i128 {
            let l = |x: i128, y: i128| quad(a, x, y);
            assert_eq!(is_symmetry_on(&l, &up, &down, &range), Some(true));
            for &u in &range {
                for &v in &range {
                    assert_eq!(charge(&l, &up, &down, u, v), Some(4 * a * (v - u)));
                }
            }
            if a == 0 {
                continue;
            }
            for &p0 in &range {
                for &p1 in &range {
                    for &p2 in &range {
                        for &p3 in &range {
                            let p = [p0, p1, p2, p3];
                            let equal_steps = p1 - p0 == p2 - p1 && p2 - p1 == p3 - p2;
                            assert_eq!(interior_is_stationary(&l, &up, &down, &p), Some(equal_steps));
                        }
                    }
                }
            }
        }
    }

    /// Paths with no step or no interior configuration: an admitted single configuration has
    /// action zero and two admitted configurations have a stationary interior and a constant
    /// charge; the same paths with a configuration outside the carrier are refused.
    #[test]
    fn short_paths_are_refused_outside_the_carrier() {
        let table = vec![0i128, 1, 2, 2, 0, 1, 1, 2, 0];
        let l = |x: i128, y: i128| table_cost(3, &table, x, y);
        let s = |x: i128| rotate(3, 1, x);
        let t = |x: i128| rotate(3, -1, x);
        assert_eq!(is_symmetry_on(&l, &s, &t, &[0, 1, 2]), Some(true));

        assert_eq!(action(&l, &[2]), Some(0));
        assert_eq!(action(&l, &[0, 1]), Some(1));
        assert_eq!(interior_is_stationary(&l, &s, &t, &[0, 2]), Some(true));
        assert_eq!(charge_is_constant(&l, &s, &t, &[0, 2]), Some(true));

        assert_eq!(action(&l, &[99]), None);
        assert_eq!(action(&l, &[-1]), None);
        assert_eq!(interior_is_stationary(&l, &s, &t, &[99, 100]), None);
        assert_eq!(interior_is_stationary(&l, &s, &t, &[0, 99]), None);
        assert_eq!(interior_is_stationary(&l, &s, &t, &[99, 0]), None);
        assert_eq!(charge_is_constant(&l, &s, &t, &[99, 0]), None);
        assert_eq!(charge_is_constant(&l, &s, &t, &[0, 99]), None);
        assert_eq!(admit_for_cost(&l, &[0, 1, 2]), Some(()));
        assert_eq!(admit_for_cost(&l, &[0, 3]), None);
        assert_eq!(admit_for_maps(&l, &s, &t, &[0, 1, 2]), Some(()));
        assert_eq!(admit_for_maps(&l, &s, &t, &[3]), None);

        // On the integers every configuration in range is admitted; a single one has action 0.
        let q = |x: i128, y: i128| quad(2, x, y);
        assert_eq!(action(&q, &[7]), Some(0));
        assert_eq!(action(&q, &[i128::MIN]), Some(0));
    }

    /// Invalid inputs and overflow return `None`.
    #[test]
    fn invalid_inputs_are_refused() {
        let table = vec![0i128; 9];
        assert_eq!(table_cost(0, &[], 0, 0), None);
        assert_eq!(table_cost(3, &table[..8], 0, 0), None);
        assert_eq!(table_cost(3, &table, 3, 0), None);
        assert_eq!(table_cost(3, &table, 0, -1), None);
        assert_eq!(rotate(0, 1, 0), None);
        assert_eq!(rotate(3, 1, 3), None);
        assert_eq!(rotate(3, i128::MAX, 2), None);
        assert_eq!(quad(i128::MAX, 0, 2), None);
        let l = |x: i128, y: i128| table_cost(3, &table, x, y);
        let s = |x: i128| rotate(3, 1, x);
        let t = |x: i128| rotate(3, -1, x);
        assert_eq!(action(&l, &[]), None);
        assert_eq!(action(&l, &[0, 3]), None);
        assert_eq!(charge(&l, &s, &t, 0, 3), None);
        assert_eq!(stationary_at(&l, &s, &t, 0, 5, 0), None);
        assert_eq!(charge_is_constant(&l, &s, &t, &[0]), None);
        assert_eq!(interior_is_stationary(&l, &s, &t, &[0]), None);
        assert_eq!(is_symmetry_on(&l, &s, &t, &[0, 7]), None);
    }
}
