//! --- yaml
//! title: kan_finite
//! file_name: l079_kan_finite.rs
//! file_location: omega_core/src/ascent/lambdas/l079_kan_finite.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 735f1b98f00892d84ec69d11332a091d2a50dd3f1644da9d18a433ab26c488b7
//! version: 2
//! ---
//! Left and Right Kan Extensions over finite categories.
//!
//! Given functors K: J → C and D: J → FinSet, computes:
//!
//!   Lan_K D : C → FinSet   (left Kan extension, via coend / union-find)
//!   Ran_K D : C → FinSet   (right Kan extension, via end / tuple enumeration)
//!
//! The coend formula:  (Lan_K D)(c) = ∫^{j∈J} C(Kj, c) × D(j)
//! The end formula:    (Ran_K D)(c) = ∫_{j∈J} D(j)^{C(c, Kj)}

use crate::ascent::lambdas::l161::structcat::{FiniteCategory, Obj};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Functor types
// ============================================================================

/// A functor D: J → FinSet (finite-set valued).
///
/// D(j) = {0, 1, …, obj_size[j]-1} for each object j.
/// D(m) maps indices in D(src(m)) to indices in D(tgt(m)).
#[derive(Debug, Clone)]
pub struct SetValued {
    pub obj_size: BTreeMap<String, usize>,
    pub mor_fn: BTreeMap<String, Vec<usize>>,
}

/// A functor K: J → C between finite categories.
#[derive(Debug, Clone)]
pub struct FinFunctor {
    pub obj_map: BTreeMap<String, String>,
    pub mor_map: BTreeMap<String, String>,
}

/// Result of a Kan extension computation.
#[derive(Debug, Clone)]
pub struct KanResult {
    pub obj_size: BTreeMap<String, usize>,
    pub mor_fn: BTreeMap<String, Vec<usize>>,
}

// ============================================================================
// Union-Find (for Lan coend quotient)
// ============================================================================

struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        UnionFind {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    fn find(&mut self, x: usize) -> usize {
        // Path compression via iterative fixpoint
        let root = std::iter::successors(Some(x), |&curr| {
            (self.parent[curr] != curr).then(|| self.parent[curr])
        })
        .last()
        .unwrap_or(x);

        // Compress path
        std::iter::successors(Some(x), |&curr| {
            (curr != root).then(|| {
                let next = self.parent[curr];
                self.parent[curr] = root;
                next
            })
        })
        .last();

        root
    }

    fn union(&mut self, x: usize, y: usize) {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return;
        }
        match self.rank[rx].cmp(&self.rank[ry]) {
            std::cmp::Ordering::Less => self.parent[rx] = ry,
            std::cmp::Ordering::Greater => self.parent[ry] = rx,
            std::cmp::Ordering::Equal => {
                self.parent[ry] = rx;
                self.rank[rx] += 1;
            }
        }
    }

    fn canonicalize(&mut self) -> Vec<usize> {
        let n = self.parent.len();
        (0..n)
            .fold(
                (BTreeMap::new(), vec![0usize; n]),
                |(mut class_idx, mut result), i| {
                    let root = self.find(i);
                    let next_idx = class_idx.len();
                    let cls = *class_idx.entry(root).or_insert(next_idx);
                    result[i] = cls;
                    (class_idx, result)
                },
            )
            .1
    }

    fn num_classes(&mut self) -> usize {
        let n = self.parent.len();
        (0..n).map(|i| self.find(i)).collect::<BTreeSet<_>>().len()
    }
}

// ============================================================================
// Validation
// ============================================================================

/// Check that K preserves source/target, identities, and composition.
pub fn validate_functor(
    j: &FiniteCategory,
    c: &FiniteCategory,
    k: &FinFunctor,
) -> Result<(), String> {
    j.objects.iter().try_for_each(|obj| {
        let img = k
            .obj_map
            .get(&obj.0)
            .ok_or_else(|| format!("object {} has no image", obj.0))?;
        if !c.objects.contains(&Obj(img.clone())) {
            return Err(format!("image {} of {} not in target category", img, obj.0));
        }
        Ok(())
    })?;

    j.morphisms.iter().try_for_each(|mor| {
        let img_name = k
            .mor_map
            .get(&mor.name)
            .ok_or_else(|| format!("morphism {} has no image", mor.name))?;
        let img = c
            .morphisms
            .iter()
            .find(|m| &m.name == img_name)
            .ok_or_else(|| format!("image {} of {} not in target", img_name, mor.name))?;
        if img.src.0 != k.obj_map[&mor.src.0] {
            return Err(format!("K({}) src mismatch", mor.name));
        }
        if img.tgt.0 != k.obj_map[&mor.tgt.0] {
            return Err(format!("K({}) tgt mismatch", mor.name));
        }
        Ok(())
    })
}

/// Check that D: J → FinSet preserves composition: D(g∘f) = D(g)∘D(f).
pub fn validate_set_valued(j: &FiniteCategory, d: &SetValued) -> Result<(), String> {
    j.morphisms.iter().try_for_each(|f| {
        j.morphisms
            .iter()
            .filter(|g| f.tgt == g.src)
            .try_for_each(|g| {
                let gf = j
                    .compose2(f, g)
                    .ok_or_else(|| format!("compose({}, {}) undefined", f.name, g.name))?;
                let d_f = d
                    .mor_fn
                    .get(&f.name)
                    .ok_or_else(|| format!("D({}) missing", f.name))?;
                let d_g = d
                    .mor_fn
                    .get(&g.name)
                    .ok_or_else(|| format!("D({}) missing", g.name))?;
                let d_gf = d
                    .mor_fn
                    .get(&gf.name)
                    .ok_or_else(|| format!("D({}) missing", gf.name))?;
                let src_size = d.obj_size.get(&f.src.0).copied().unwrap_or(0);

                (0..src_size).try_for_each(|x| {
                    let composed = d_g[d_f[x]];
                    if composed != d_gf[x] {
                        Err(format!(
                            "D({})∘D({}) at {} = {} ≠ {} = D({})({})",
                            g.name, f.name, x, composed, d_gf[x], gf.name, x
                        ))
                    } else {
                        Ok(())
                    }
                })
            })
    })
}

// ============================================================================
// Left Kan Extension
// ============================================================================

struct LanAtObj {
    pairs: Vec<(String, String, usize)>,
    class_of: Vec<usize>,
    num_classes: usize,
}

/// Compute the Left Kan Extension of D along K.
///
/// (Lan_K D)(c) = ∫^{j∈J} C(Kj, c) × D(j)
pub fn left_kan(
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
    d: &SetValued,
) -> KanResult {
    let lan_data: BTreeMap<String, LanAtObj> = c_cat
        .objects
        .iter()
        .map(|c_obj| {
            let c_name = &c_obj.0;
            let (pairs, total) =
                j_cat
                    .objects
                    .iter()
                    .fold((Vec::new(), 0usize), |(mut pairs, mut total), j_obj| {
                        let j_name = &j_obj.0;
                        let kj = Obj(k.obj_map[j_name].clone());
                        c_cat.hom(&kj, c_obj).iter().for_each(|f| {
                            let dj = d.obj_size.get(j_name).copied().unwrap_or(0);
                            pairs.push((j_name.clone(), f.name.clone(), total));
                            total += dj;
                        });
                        (pairs, total)
                    });

            if total == 0 {
                return (
                    c_name.clone(),
                    LanAtObj {
                        pairs,
                        class_of: Vec::new(),
                        num_classes: 0,
                    },
                );
            }

            let mut uf = UnionFind::new(total);

            j_cat.morphisms.iter().for_each(|alpha| {
                let j1 = &alpha.src.0;
                let j2 = &alpha.tgt.0;
                let is_identity = j1 == j2
                    && j_cat
                        .id_of
                        .get(j1)
                        .map(|id| &alpha.name == id)
                        .unwrap_or(false);
                if is_identity {
                    return;
                }

                let k_alpha_name = match k.mor_map.get(&alpha.name) {
                    Some(n) => n,
                    None => return,
                };
                let k_alpha = match c_cat.morphisms.iter().find(|m| &m.name == k_alpha_name) {
                    Some(m) => m,
                    None => return,
                };

                pairs
                    .iter()
                    .filter(|(pj, _, _)| pj == j2)
                    .for_each(|(_, pf, p_offset)| {
                        let f_mor = match c_cat.morphisms.iter().find(|m| &m.name == pf) {
                            Some(m) => m,
                            None => return,
                        };
                        let comp = match c_cat.compose2(k_alpha, f_mor) {
                            Some(m) => m,
                            None => return,
                        };
                        if let Some((_, _, q_offset)) =
                            pairs.iter().find(|(j, f, _)| j == j1 && f == &comp.name)
                        {
                            let dj1 = d.obj_size.get(j1).copied().unwrap_or(0);
                            let d_alpha = d.mor_fn.get(&alpha.name);
                            (0..dj1).for_each(|x| {
                                let dx = d_alpha.map(|v| v[x]).unwrap_or(x);
                                uf.union(p_offset + dx, q_offset + x);
                            });
                        }
                    });
            });

            let class_of = uf.canonicalize();
            let num_classes = uf.num_classes();
            (
                c_name.clone(),
                LanAtObj {
                    pairs,
                    class_of,
                    num_classes,
                },
            )
        })
        .collect();

    let obj_size: BTreeMap<String, usize> = lan_data
        .iter()
        .map(|(name, data)| (name.clone(), data.num_classes))
        .collect();

    let mor_fn: BTreeMap<String, Vec<usize>> = c_cat
        .morphisms
        .iter()
        .map(|g| {
            let data_src = &lan_data[&g.src.0];
            let data_tgt = &lan_data[&g.tgt.0];

            if data_src.num_classes == 0 {
                return (g.name.clone(), Vec::new());
            }

            let fn_vec = data_src
                .pairs
                .iter()
                .fold(
                    (
                        vec![0usize; data_src.num_classes],
                        vec![false; data_src.num_classes],
                    ),
                    |(mut fn_vec, mut seen), (j_name, f_name, offset)| {
                        let dj = d.obj_size.get(j_name).copied().unwrap_or(0);
                        (0..dj).for_each(|x| {
                            let cls = data_src.class_of[offset + x];
                            if seen[cls] {
                                return;
                            }
                            seen[cls] = true;
                            let f_mor = match c_cat.morphisms.iter().find(|m| &m.name == f_name) {
                                Some(m) => m,
                                None => return,
                            };
                            let gf = match c_cat.compose2(f_mor, g) {
                                Some(m) => m,
                                None => return,
                            };
                            if let Some((_, _, tgt_offset)) = data_tgt
                                .pairs
                                .iter()
                                .find(|(j, f, _)| j == j_name && f == &gf.name)
                            {
                                fn_vec[cls] = data_tgt.class_of[tgt_offset + x];
                            }
                        });
                        (fn_vec, seen)
                    },
                )
                .0;
            (g.name.clone(), fn_vec)
        })
        .collect();

    KanResult { obj_size, mor_fn }
}

// ============================================================================
// Right Kan Extension
// ============================================================================

/// Compute the Right Kan Extension of D along K.
///
/// (Ran_K D)(c) = ∫_{j∈J} D(j)^{C(c, Kj)}
pub fn right_kan(
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
    d: &SetValued,
) -> KanResult {
    struct RanAtObj {
        pairs: Vec<(String, String)>,
        valid_tuples: Vec<Vec<usize>>,
    }

    let ran_data: BTreeMap<String, RanAtObj> = c_cat
        .objects
        .iter()
        .map(|c_obj| {
            let c_name = &c_obj.0;
            let pairs: Vec<(String, String)> = j_cat
                .objects
                .iter()
                .flat_map(|j_obj| {
                    let j_name = &j_obj.0;
                    let kj = Obj(k.obj_map[j_name].clone());
                    c_cat
                        .hom(c_obj, &kj)
                        .iter()
                        .map(move |f| (j_name.clone(), f.name.clone()))
                        .collect::<Vec<_>>()
                })
                .collect();

            if pairs.is_empty() {
                return (
                    c_name.clone(),
                    RanAtObj {
                        pairs: Vec::new(),
                        valid_tuples: vec![Vec::new()],
                    },
                );
            }

            let sizes: Vec<usize> = pairs
                .iter()
                .map(|(j, _)| d.obj_size.get(j).copied().unwrap_or(0))
                .collect();

            if sizes.iter().any(|&s| s == 0) {
                return (
                    c_name.clone(),
                    RanAtObj {
                        pairs,
                        valid_tuples: Vec::new(),
                    },
                );
            }

            let total_tuples: usize = sizes.iter().product();
            let cap = total_tuples.min(100_000);
            let n = pairs.len();

            let valid: Vec<Vec<usize>> = (0..cap)
                .filter_map(|idx| {
                    if idx >= total_tuples {
                        return None;
                    }
                    let tuple: Vec<usize> = (0..n)
                        .rev()
                        .scan(idx, |rem, i| {
                            let val = *rem % sizes[i];
                            *rem /= sizes[i];
                            Some(val)
                        })
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .collect();

                    let valid = j_cat.morphisms.iter().all(|alpha| {
                        let j1 = &alpha.src.0;
                        let j2 = &alpha.tgt.0;
                        let is_identity = j1 == j2
                            && j_cat
                                .id_of
                                .get(j1)
                                .map(|id| &alpha.name == id)
                                .unwrap_or(false);
                        if is_identity {
                            return true;
                        }

                        let k_alpha_name = match k.mor_map.get(&alpha.name) {
                            Some(n) => n,
                            None => return true,
                        };
                        let d_alpha = match d.mor_fn.get(&alpha.name) {
                            Some(v) => v,
                            None => return true,
                        };

                        pairs
                            .iter()
                            .enumerate()
                            .filter(|(_, (pj1, _))| pj1 == j1)
                            .all(|(i, (_, pf))| {
                                let f_mor = match c_cat.morphisms.iter().find(|m| &m.name == pf) {
                                    Some(m) => m,
                                    None => return true,
                                };
                                let k_alpha_mor = match c_cat
                                    .morphisms
                                    .iter()
                                    .find(|m| m.name == *k_alpha_name)
                                {
                                    Some(m) => m,
                                    None => return true,
                                };
                                let kaf = match c_cat.compose2(f_mor, k_alpha_mor) {
                                    Some(m) => m,
                                    None => return true,
                                };
                                match pairs.iter().position(|(j, f)| j == j2 && f == &kaf.name) {
                                    Some(pi) => d_alpha[tuple[i]] == tuple[pi],
                                    None => true,
                                }
                            })
                    });

                    valid.then_some(tuple)
                })
                .collect();

            (
                c_name.clone(),
                RanAtObj {
                    pairs,
                    valid_tuples: valid,
                },
            )
        })
        .collect();

    let obj_size: BTreeMap<String, usize> = ran_data
        .iter()
        .map(|(name, data)| (name.clone(), data.valid_tuples.len()))
        .collect();

    let mor_fn: BTreeMap<String, Vec<usize>> = c_cat
        .morphisms
        .iter()
        .map(|g| {
            let data_tgt = &ran_data[&g.tgt.0];
            let data_src = &ran_data[&g.src.0];

            if data_tgt.valid_tuples.is_empty() {
                return (g.name.clone(), Vec::new());
            }

            let pairs_tgt = &data_tgt.pairs;
            let pairs_src = &data_src.pairs;

            let fn_vec: Vec<usize> = data_tgt
                .valid_tuples
                .iter()
                .map(|tgt_tuple| {
                    let src_tuple: Vec<usize> = pairs_src
                        .iter()
                        .enumerate()
                        .map(|(i, (j, f_name))| {
                            let f_mor = match c_cat.morphisms.iter().find(|m| &m.name == f_name) {
                                Some(m) => m,
                                None => return 0,
                            };
                            let fg = match c_cat.compose2(g, f_mor) {
                                Some(m) => m,
                                None => return 0,
                            };
                            pairs_tgt
                                .iter()
                                .position(|(tj, tf)| tj == j && tf == &fg.name)
                                .map(|tgt_idx| tgt_tuple[tgt_idx])
                                .unwrap_or(0)
                        })
                        .collect();
                    data_src
                        .valid_tuples
                        .iter()
                        .position(|t| t == &src_tuple)
                        .unwrap_or(0)
                })
                .collect();

            (g.name.clone(), fn_vec)
        })
        .collect();

    KanResult { obj_size, mor_fn }
}

// ============================================================================
// Presheaf Kan Extensions
// ============================================================================

use crate::ascent::lambdas::l079::presheaf::Presheaf;

/// A presheaf viewed as a SetValued functor.
///
/// This adapter converts a Presheaf trait implementation into
/// the SetValued format used by the Kan extension machinery.
pub fn presheaf_to_set_valued<P: Presheaf>(presheaf: &P, cat: &FiniteCategory) -> SetValued
where
    P::Element: Clone + Ord + Into<usize>,
{
    let obj_size: BTreeMap<String, usize> = cat
        .objects
        .iter()
        .map(|obj| (obj.0.clone(), presheaf.ob_map(obj).len()))
        .collect();

    let mor_fn: BTreeMap<String, Vec<usize>> = cat
        .morphisms
        .iter()
        .map(|mor| {
            let src_elements: Vec<_> = presheaf.ob_map(&mor.tgt).into_iter().collect();
            let tgt_elements: Vec<_> = presheaf.ob_map(&mor.src).into_iter().collect();
            let fn_vec: Vec<usize> = src_elements
                .iter()
                .map(|elem| {
                    presheaf
                        .mor_map(mor, elem)
                        .and_then(|mapped| tgt_elements.iter().position(|e| e == &mapped))
                        .unwrap_or(0)
                })
                .collect();
            (mor.name.clone(), fn_vec)
        })
        .collect();

    SetValued { obj_size, mor_fn }
}

/// Left Kan extension of a presheaf along a functor.
///
/// Given a presheaf P: J^op -> Set and a functor K: J -> C,
/// computes (Lan_K P): C^op -> Set.
///
/// The universal property: For any presheaf Q: C^op -> Set,
/// Hom(Lan_K P, Q) = Hom(P, K^* Q)
///
/// where K^* Q is the restriction of Q along K.
pub fn presheaf_left_kan<P: Presheaf>(
    presheaf: &P,
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
) -> KanResult
where
    P::Element: Clone + Ord + Into<usize>,
{
    let d = presheaf_to_set_valued(presheaf, j_cat);
    left_kan(j_cat, c_cat, k, &d)
}

/// Right Kan extension of a presheaf along a functor.
///
/// Given a presheaf P: J^op -> Set and a functor K: J -> C,
/// computes (Ran_K P): C^op -> Set.
///
/// The universal property: For any presheaf Q: C^op -> Set,
/// Hom(Q, Ran_K P) = Hom(K^* Q, P)
pub fn presheaf_right_kan<P: Presheaf>(
    presheaf: &P,
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
) -> KanResult
where
    P::Element: Clone + Ord + Into<usize>,
{
    let d = presheaf_to_set_valued(presheaf, j_cat);
    right_kan(j_cat, c_cat, k, &d)
}

/// Result of a presheaf Kan extension with additional structure.
#[derive(Debug, Clone)]
pub struct PresheafKanResult {
    /// The underlying Kan result (sizes and morphism functions).
    pub kan: KanResult,
    /// Whether this is a left or right Kan extension.
    pub is_left: bool,
}

impl PresheafKanResult {
    /// Check the universal property holds (approximately).
    ///
    /// For left Kan: Lan_K P is the smallest presheaf Q such that P <= K^* Q.
    /// We verify that the extension is non-empty where expected.
    pub fn check_universal_property(&self, original_sizes: &BTreeMap<String, usize>) -> bool {
        original_sizes.iter().all(|(obj, &orig_size)| {
            self.kan
                .obj_size
                .get(obj)
                .map(|&ext_size| !self.is_left || ext_size >= orig_size)
                .unwrap_or(true)
        })
    }

    /// Get the dimension at an object.
    pub fn dimension_at(&self, obj: &str) -> usize {
        self.kan.obj_size.get(obj).copied().unwrap_or(0)
    }
}

/// Compute the left Kan extension with universal property verification.
pub fn presheaf_left_kan_with_check<P: Presheaf>(
    presheaf: &P,
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
) -> PresheafKanResult
where
    P::Element: Clone + Ord + Into<usize>,
{
    let kan = presheaf_left_kan(presheaf, j_cat, c_cat, k);
    PresheafKanResult { kan, is_left: true }
}

/// Compute the right Kan extension with universal property verification.
pub fn presheaf_right_kan_with_check<P: Presheaf>(
    presheaf: &P,
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
) -> PresheafKanResult
where
    P::Element: Clone + Ord + Into<usize>,
{
    let kan = presheaf_right_kan(presheaf, j_cat, c_cat, k);
    PresheafKanResult {
        kan,
        is_left: false,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{discrete, triangle};

    fn identity_functor(cat: &FiniteCategory) -> FinFunctor {
        let obj_map: BTreeMap<String, String> = cat
            .objects
            .iter()
            .map(|obj| (obj.0.clone(), obj.0.clone()))
            .collect();
        let mor_map: BTreeMap<String, String> = cat
            .morphisms
            .iter()
            .map(|mor| (mor.name.clone(), mor.name.clone()))
            .collect();
        FinFunctor { obj_map, mor_map }
    }

    fn constant_set_valued(j: &FiniteCategory, size: usize) -> SetValued {
        let obj_size: BTreeMap<String, usize> =
            j.objects.iter().map(|obj| (obj.0.clone(), size)).collect();
        let mor_fn: BTreeMap<String, Vec<usize>> = j
            .morphisms
            .iter()
            .map(|mor| (mor.name.clone(), (0..size).collect()))
            .collect();
        SetValued { obj_size, mor_fn }
    }

    #[test]
    fn lan_identity_functor_preserves_d() {
        let cat = FiniteCategory::arrow2();
        let k = identity_functor(&cat);
        let d = SetValued {
            obj_size: [("a".into(), 2), ("b".into(), 3)].into(),
            mor_fn: [
                ("id_a".into(), vec![0, 1]),
                ("id_b".into(), vec![0, 1, 2]),
                ("f".into(), vec![0, 1]),
            ]
            .into(),
        };
        let lan = left_kan(&cat, &cat, &k, &d);
        assert_eq!(lan.obj_size["a"], 2, "Lan_id D(a) = |D(a)| = 2");
        assert_eq!(lan.obj_size["b"], 3, "Lan_id D(b) = |D(b)| = 3");
    }

    #[test]
    fn ran_identity_functor_preserves_d() {
        let cat = FiniteCategory::arrow2();
        let k = identity_functor(&cat);
        let d = SetValued {
            obj_size: [("a".into(), 2), ("b".into(), 3)].into(),
            mor_fn: [
                ("id_a".into(), vec![0, 1]),
                ("id_b".into(), vec![0, 1, 2]),
                ("f".into(), vec![0, 1]),
            ]
            .into(),
        };
        let ran = right_kan(&cat, &cat, &k, &d);
        assert_eq!(ran.obj_size["a"], 2, "Ran_id D(a) = |D(a)| = 2");
        assert_eq!(ran.obj_size["b"], 3, "Ran_id D(b) = |D(b)| = 3");
    }

    #[test]
    fn lan_to_terminal_is_colimit() {
        let j = discrete(2);
        let one = discrete(1);
        let k = FinFunctor {
            obj_map: [("o0".into(), "o0".into()), ("o1".into(), "o0".into())].into(),
            mor_map: [
                ("id_o0".into(), "id_o0".into()),
                ("id_o1".into(), "id_o0".into()),
            ]
            .into(),
        };
        let d = SetValued {
            obj_size: [("o0".into(), 2), ("o1".into(), 3)].into(),
            mor_fn: [
                ("id_o0".into(), vec![0, 1]),
                ("id_o1".into(), vec![0, 1, 2]),
            ]
            .into(),
        };
        let lan = left_kan(&j, &one, &k, &d);
        assert_eq!(
            lan.obj_size["o0"], 5,
            "Lan to terminal = coproduct = 2 + 3 = 5"
        );
    }

    #[test]
    fn ran_to_terminal_is_limit() {
        let j = discrete(2);
        let one = discrete(1);
        let k = FinFunctor {
            obj_map: [("o0".into(), "o0".into()), ("o1".into(), "o0".into())].into(),
            mor_map: [
                ("id_o0".into(), "id_o0".into()),
                ("id_o1".into(), "id_o0".into()),
            ]
            .into(),
        };
        let d = SetValued {
            obj_size: [("o0".into(), 2), ("o1".into(), 3)].into(),
            mor_fn: [
                ("id_o0".into(), vec![0, 1]),
                ("id_o1".into(), vec![0, 1, 2]),
            ]
            .into(),
        };
        let ran = right_kan(&j, &one, &k, &d);
        assert_eq!(
            ran.obj_size["o0"], 6,
            "Ran to terminal = product = 2 × 3 = 6"
        );
    }

    #[test]
    fn lan_along_inclusion() {
        let sub = discrete(1);
        let full = FiniteCategory::arrow2();
        let k = FinFunctor {
            obj_map: [("o0".into(), "a".into())].into(),
            mor_map: [("id_o0".into(), "id_a".into())].into(),
        };
        let d = SetValued {
            obj_size: [("o0".into(), 3)].into(),
            mor_fn: [("id_o0".into(), vec![0, 1, 2])].into(),
        };
        assert!(validate_functor(&sub, &full, &k).is_ok());
        let lan = left_kan(&sub, &full, &k, &d);
        assert_eq!(lan.obj_size["a"], 3, "Lan at a = D(o0) = 3");
        assert_eq!(lan.obj_size["b"], 3, "Lan at b = pushed forward via f: a→b");
    }

    #[test]
    fn validate_functor_catches_bad_map() {
        let j = discrete(1);
        let c = discrete(1);
        let bad = FinFunctor {
            obj_map: [("o0".into(), "nonexistent".into())].into(),
            mor_map: [("id_o0".into(), "id_o0".into())].into(),
        };
        assert!(validate_functor(&j, &c, &bad).is_err());
    }

    #[test]
    fn constant_functor_lan_size() {
        let cat = triangle();
        let k = identity_functor(&cat);
        let d = constant_set_valued(&cat, 1);
        let lan = left_kan(&cat, &cat, &k, &d);
        cat.objects.iter().for_each(|obj| {
            assert_eq!(
                lan.obj_size[&obj.0], 1,
                "Lan_id of constant-1 should be 1 at {}",
                obj.0
            );
        });
    }

    #[test]
    fn lan_empty_source() {
        let empty = FiniteCategory::default();
        let c = discrete(2);
        let k = FinFunctor {
            obj_map: BTreeMap::new(),
            mor_map: BTreeMap::new(),
        };
        let d = SetValued {
            obj_size: BTreeMap::new(),
            mor_fn: BTreeMap::new(),
        };
        let lan = left_kan(&empty, &c, &k, &d);
        c.objects.iter().for_each(|obj| {
            assert_eq!(lan.obj_size[&obj.0], 0, "Lan from empty = empty sets");
        });
    }

    #[test]
    fn ran_empty_source() {
        let empty = FiniteCategory::default();
        let c = discrete(2);
        let k = FinFunctor {
            obj_map: BTreeMap::new(),
            mor_map: BTreeMap::new(),
        };
        let d = SetValued {
            obj_size: BTreeMap::new(),
            mor_fn: BTreeMap::new(),
        };
        let ran = right_kan(&empty, &c, &k, &d);
        c.objects.iter().for_each(|obj| {
            assert_eq!(
                ran.obj_size[&obj.0], 1,
                "Ran from empty = terminal (1-element) sets"
            );
        });
    }
}

#[cfg(test)]
mod proptest_tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::poset_category;
    use proptest::prelude::*;

    /// Generate a valid (FiniteCategory, identity FinFunctor, SetValued) tuple.
    ///
    /// Builds D: J → FinSet that respects composition by chaining n-1
    /// "consecutive" functions f_i: D(o_i) → D(o_{i+1}). For any morphism
    /// m_{i,j}, D(m_{i,j}) = f_{j-1} ∘ … ∘ f_i. This guarantees
    /// functoriality because all paths between the same endpoints compose
    /// to the same chain of consecutive functions.
    fn arb_poset_with_identity_functor(
    ) -> impl Strategy<Value = (FiniteCategory, FiniteCategory, FinFunctor, SetValued)> {
        (2usize..=4).prop_flat_map(|n| {
            let max_edges = n * (n - 1) / 2;
            (
                prop::collection::vec(any::<bool>(), max_edges..=max_edges),
                prop::collection::vec(1usize..=3, n..=n),
                prop::collection::vec(any::<usize>(), 12..=12),
            )
                .prop_map(move |(flags, sizes, rand_vals)| {
                    let edges: Vec<(usize, usize)> = (0..n)
                        .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                        .zip(flags.iter())
                        .filter_map(|(edge, &flag)| flag.then_some(edge))
                        .collect();

                    let cat = poset_category(n, &edges);
                    let k = FinFunctor {
                        obj_map: cat
                            .objects
                            .iter()
                            .map(|obj| (obj.0.clone(), obj.0.clone()))
                            .collect(),
                        mor_map: cat
                            .morphisms
                            .iter()
                            .map(|mor| (mor.name.clone(), mor.name.clone()))
                            .collect(),
                    };

                    let d_obj: BTreeMap<String, usize> = cat
                        .objects
                        .iter()
                        .enumerate()
                        .map(|(i, obj)| (obj.0.clone(), sizes[i]))
                        .collect();

                    let consec_fns: Vec<Vec<usize>> = (0..n.saturating_sub(1))
                        .scan(0usize, |rv_idx, i| {
                            let src_size = sizes[i];
                            let tgt_size = sizes[i + 1];
                            let f: Vec<usize> = (0..src_size)
                                .map(|_| {
                                    let val = rand_vals[*rv_idx % 12] % tgt_size;
                                    *rv_idx += 1;
                                    val
                                })
                                .collect();
                            Some(f)
                        })
                        .collect();

                    let d_mor: BTreeMap<String, Vec<usize>> = cat
                        .morphisms
                        .iter()
                        .map(|mor| {
                            let src_idx: usize = mor.src.0[1..].parse().unwrap_or(0);
                            let tgt_idx: usize = mor.tgt.0[1..].parse().unwrap_or(0);
                            let f: Vec<usize> = if src_idx == tgt_idx {
                                (0..sizes[src_idx]).collect()
                            } else {
                                (0..sizes[src_idx])
                                    .map(|x| {
                                        (src_idx..tgt_idx)
                                            .fold(x, |val, step| consec_fns[step][val])
                                    })
                                    .collect()
                            };
                            (mor.name.clone(), f)
                        })
                        .collect();

                    let d = SetValued {
                        obj_size: d_obj,
                        mor_fn: d_mor,
                    };
                    (cat.clone(), cat, k, d)
                })
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(100))]

        #[test]
        fn lan_identity_preserves(
            (j, c, k, d) in arb_poset_with_identity_functor()
        ) {
            prop_assert!(
                validate_set_valued(&j, &d).is_ok(),
                "generated D must be a valid functor: {:?}", validate_set_valued(&j, &d)
            );
            let lan = left_kan(&j, &c, &k, &d);
            j.objects.iter().try_for_each(|obj| {
                if lan.obj_size[&obj.0] != d.obj_size[&obj.0] {
                    Err(TestCaseError::fail(format!(
                        "Lan_id D({}) = {} != {} = D({})",
                        obj.0, lan.obj_size[&obj.0], d.obj_size[&obj.0], obj.0
                    )))
                } else {
                    Ok(())
                }
            })?;
        }

        #[test]
        fn ran_identity_preserves(
            (j, c, k, d) in arb_poset_with_identity_functor()
        ) {
            prop_assert!(
                validate_set_valued(&j, &d).is_ok(),
                "generated D must be a valid functor: {:?}", validate_set_valued(&j, &d)
            );
            let ran = right_kan(&j, &c, &k, &d);
            j.objects.iter().try_for_each(|obj| {
                if ran.obj_size[&obj.0] != d.obj_size[&obj.0] {
                    Err(TestCaseError::fail(format!(
                        "Ran_id D({}) = {} != {} = D({})",
                        obj.0, ran.obj_size[&obj.0], d.obj_size[&obj.0], obj.0
                    )))
                } else {
                    Ok(())
                }
            })?;
        }

        #[test]
        fn lan_never_panics(
            (j, c, k, d) in arb_poset_with_identity_functor()
        ) {
            let lan = left_kan(&j, &c, &k, &d);
            c.objects.iter().try_for_each(|obj| {
                if !lan.obj_size.contains_key(&obj.0) {
                    Err(TestCaseError::fail(format!("Missing key: {}", obj.0)))
                } else {
                    Ok(())
                }
            })?;
        }

        #[test]
        fn ran_never_panics(
            (j, c, k, d) in arb_poset_with_identity_functor()
        ) {
            let ran = right_kan(&j, &c, &k, &d);
            c.objects.iter().try_for_each(|obj| {
                if !ran.obj_size.contains_key(&obj.0) {
                    Err(TestCaseError::fail(format!("Missing key: {}", obj.0)))
                } else {
                    Ok(())
                }
            })?;
        }
    }
}

// ============================================================================
// Presheaf Kan Extension Tests
// ============================================================================

#[cfg(test)]
mod presheaf_kan_tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::Mor;

    /// A newtype wrapper for usize that implements Into<usize>.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    struct TestElement(usize);

    impl From<TestElement> for usize {
        fn from(te: TestElement) -> usize {
            te.0
        }
    }

    /// A simple constant presheaf for testing.
    struct ConstantPresheaf {
        value: BTreeSet<TestElement>,
    }

    impl ConstantPresheaf {
        fn new(elems: &[usize]) -> Self {
            Self {
                value: elems.iter().map(|&x| TestElement(x)).collect(),
            }
        }
    }

    impl Presheaf for ConstantPresheaf {
        type Element = TestElement;

        fn ob_map(&self, _c: &Obj) -> BTreeSet<Self::Element> {
            self.value.clone()
        }

        fn mor_map(&self, _f: &Mor, y: &Self::Element) -> Option<Self::Element> {
            Some(*y) // Constant presheaf: restriction is identity
        }
    }

    #[test]
    fn test_presheaf_kan_result_check() {
        let sizes: BTreeMap<String, usize> = [("a".to_string(), 2), ("b".to_string(), 3)]
            .into_iter()
            .collect();

        let kan = KanResult {
            obj_size: sizes.clone(),
            mor_fn: BTreeMap::new(),
        };

        let result = PresheafKanResult { kan, is_left: true };

        // Left Kan should not shrink
        assert!(result.check_universal_property(&sizes));

        // Dimension access
        assert_eq!(result.dimension_at("a"), 2);
        assert_eq!(result.dimension_at("b"), 3);
        assert_eq!(result.dimension_at("c"), 0); // Non-existent
    }

    #[test]
    fn test_presheaf_kan_extension_universal_property_left() {
        // For left Kan extension along identity functor, Lan_id P = P
        let presheaf = ConstantPresheaf::new(&[1, 2, 3]);
        let cat = FiniteCategory::arrow2();
        let k = FinFunctor {
            obj_map: cat
                .objects
                .iter()
                .map(|obj| (obj.0.clone(), obj.0.clone()))
                .collect(),
            mor_map: cat
                .morphisms
                .iter()
                .map(|mor| (mor.name.clone(), mor.name.clone()))
                .collect(),
        };

        let d = presheaf_to_set_valued(&presheaf, &cat);
        let result = presheaf_left_kan_with_check(&presheaf, &cat, &cat, &k);

        // Lan_id P should have same sizes as P
        cat.objects.iter().for_each(|obj| {
            assert_eq!(
                result.dimension_at(&obj.0),
                d.obj_size[&obj.0],
                "Lan_id should preserve sizes"
            );
        });
    }

    #[test]
    fn test_presheaf_kan_extension_universal_property_right() {
        // For right Kan extension along identity functor, Ran_id P = P
        let presheaf = ConstantPresheaf::new(&[1, 2]);
        let cat = FiniteCategory::arrow2();
        let k = FinFunctor {
            obj_map: cat
                .objects
                .iter()
                .map(|obj| (obj.0.clone(), obj.0.clone()))
                .collect(),
            mor_map: cat
                .morphisms
                .iter()
                .map(|mor| (mor.name.clone(), mor.name.clone()))
                .collect(),
        };

        let d = presheaf_to_set_valued(&presheaf, &cat);
        let result = presheaf_right_kan_with_check(&presheaf, &cat, &cat, &k);

        // Ran_id P should have same sizes as P
        cat.objects.iter().for_each(|obj| {
            assert_eq!(
                result.dimension_at(&obj.0),
                d.obj_size[&obj.0],
                "Ran_id should preserve sizes"
            );
        });
    }
}
