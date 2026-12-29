//! DER-40, TFQ-0677 — `fm/lean/Math/WitnessedDifference/ContextReflection.lean`.
//! Mirrors `System`, `Hom`, `Congruent`, `identity`, `compose`, `Closure`,
//! `reflection`, `unit`, `factor`, `reflectHom`, and the theorems `hom_ext`,
//! `identity_left`, `identity_right`, `composition_associative`,
//! `reflection_congruent`, `closure_preserved`, `reflection_initial`,
//! `reflection_identity`, `reflection_composition`, `unit_natural`,
//! `reflecting_unit_requires_congruence`, `no_reflecting_completion`,
//! `countermodel_noncongruent`, `countermodel_has_no_reflecting_initial_object`.
//!
//! Provenance: ported from
//! TFQM@e45ed2e:code/rust/src/category_theory/context_reflection.rs
//! (`ContextSystem`, `obstruction`, `CongruenceReflection::new` with its
//! `merge_round`, `factor`, `reflect_arrow`), adapted: no dependency on the
//! legacy Moore type, arrows are plain maps checked by `is_hom`, errors are
//! `&'static str`. The exhaustive search `reflecting_completion` is new.
//!
//! A hom is determined by its map (`hom_ext`), so arrows are `Vec<usize>`.
//! The unit of the reflection is the identity map on the carrier.

use super::finite::{all_maps, canonical, check_table, merge, Res};

/// An equivalence (as class labels) with a context action `act[c][x]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextSystem {
    labels: Vec<usize>,
    act: Vec<Vec<usize>>,
}

impl ContextSystem {
    pub fn new(labels: Vec<usize>, act: Vec<Vec<usize>>) -> Res<Self> {
        let n = labels.len();
        if n == 0 {
            return Err("empty carrier refused");
        }
        for row in &act {
            if row.len() != n {
                return Err("action table shape refused");
            }
            check_table(row, n)?;
        }
        Ok(Self { labels: canonical(&labels), act })
    }
    pub fn states(&self) -> usize {
        self.labels.len()
    }
    pub fn contexts(&self) -> usize {
        self.act.len()
    }
    pub fn labels(&self) -> &[usize] {
        &self.labels
    }
    pub fn act(&self) -> &[Vec<usize>] {
        &self.act
    }
    pub fn related(&self, x: usize, y: usize) -> bool {
        x < self.states() && y < self.states() && self.labels[x] == self.labels[y]
    }
    /// A witness `(x, y, c)` with `rel x y` and not `rel (act c x) (act c y)`.
    pub fn obstruction(&self) -> Option<(usize, usize, usize)> {
        for x in 0..self.states() {
            for y in 0..x {
                for c in 0..self.contexts() {
                    if self.related(x, y) && !self.related(self.act[c][x], self.act[c][y]) {
                        return Some((x, y, c));
                    }
                }
            }
        }
        None
    }
    /// Lean `Congruent`.
    pub fn is_congruent(&self) -> bool {
        self.obstruction().is_none()
    }
    /// Lean `reflection`: the least action-stable equivalence above `rel`
    /// (`Closure`), with the chain of merge rounds that reaches it.
    pub fn reflection(&self) -> (ContextSystem, Vec<Vec<usize>>) {
        let mut labels = self.labels.clone();
        let mut chain = vec![labels.clone()];
        loop {
            let old = labels.clone();
            for x in 0..self.states() {
                for y in 0..x {
                    if old[x] == old[y] {
                        for row in &self.act {
                            merge(&mut labels, row[x], row[y]);
                        }
                    }
                }
            }
            labels = canonical(&labels);
            if labels == old {
                break;
            }
            chain.push(labels.clone());
        }
        (ContextSystem { labels, act: self.act.clone() }, chain)
    }
}

/// Lean `Hom`: `preserve` and `commute`. Refused on shape mismatch.
pub fn is_hom(s: &ContextSystem, t: &ContextSystem, map: &[usize]) -> Res<bool> {
    if map.len() != s.states() || s.contexts() != t.contexts() {
        return Err("arrow shape refused");
    }
    check_table(map, t.states())?;
    let preserve = (0..s.states())
        .all(|x| (0..x).all(|y| !s.related(x, y) || t.related(map[x], map[y])));
    let commute = (0..s.contexts())
        .all(|c| (0..s.states()).all(|x| map[s.act[c][x]] == t.act[c][map[x]]));
    Ok(preserve && commute)
}

pub fn identity(s: &ContextSystem) -> Vec<usize> {
    (0..s.states()).collect()
}

/// Lean `compose f g`: first `f`, then `g`.
pub fn compose(f: &[usize], g: &[usize]) -> Res<Vec<usize>> {
    f.iter().map(|&x| g.get(x).copied().ok_or("composite outside carrier refused")).collect()
}

/// Lean `factor`: an arrow `f : S -> T` into a congruent `T` is also an arrow
/// `reflection S -> T` (`closure_preserved`). The relation-preservation on
/// the saturated relation is re-checked, not assumed.
pub fn factor(s: &ContextSystem, t: &ContextSystem, f: &[usize]) -> Res<Vec<usize>> {
    if !is_hom(s, t, f)? {
        return Err("not an arrow of systems: refused");
    }
    if !t.is_congruent() {
        return Err("target not congruent: refused");
    }
    if !is_hom(&s.reflection().0, t, f)? {
        return Err("closure not preserved");
    }
    Ok(f.to_vec())
}

/// Lean `reflectHom`: the same map between the two reflections.
pub fn reflect_hom(s: &ContextSystem, t: &ContextSystem, f: &[usize]) -> Res<Vec<usize>> {
    if !is_hom(s, t, f)? {
        return Err("not an arrow of systems: refused");
    }
    let target = t.reflection().0;
    factor(s, &target, f)
}

/// `forall x y, T.rel (f x) (f y) -> S.rel x y`.
pub fn reflects(s: &ContextSystem, t: &ContextSystem, map: &[usize]) -> Res<bool> {
    if map.len() != s.states() {
        return Err("arrow shape refused");
    }
    check_table(map, t.states())?;
    Ok((0..s.states()).all(|x| (0..x).all(|y| !t.related(map[x], map[y]) || s.related(x, y))))
}

/// Search every map `S -> T` for a profile-reflecting arrow into a congruent
/// `T` (`no_reflecting_completion` says there is none when `S` is not congruent).
pub fn reflecting_completion(s: &ContextSystem, t: &ContextSystem) -> Res<Option<Vec<usize>>> {
    if !t.is_congruent() {
        return Ok(None);
    }
    for map in all_maps(s.states(), t.states())? {
        if is_hom(s, t, &map)? && reflects(s, t, &map)? {
            return Ok(Some(map));
        }
    }
    Ok(None)
}

/// Lean `countermodel` on `Three` = {left, middle, right} = {0, 1, 2}:
/// report false, false, true; the one context sends left to left and both
/// middle and right to right.
pub fn countermodel() -> ContextSystem {
    ContextSystem { labels: vec![0, 0, 1], act: vec![vec![0, 2, 2]] }
}
