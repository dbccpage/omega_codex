//! Finite left and right Kan extensions along a functor into finite sets.
//!
//! Borrowed from the historical `kan_finite` copy. The coend is a union-find
//! quotient. The end is a tuple enumeration. A missing tuple index is a
//! refusal. This is not a check of the Kan universal property.
//!
//! An empty end is one empty tuple. An empty coend is an empty set.

use std::collections::BTreeMap;

use crate::finite::{validate_category, FiniteCategory, Obj};

const TUPLE_CAP: usize = 100_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KanRefuse {
    NotACategory(String),
    Functor(String),
    SetValued(String),
    MissingMorphismImage(String),
    MissingComposition(String),
    MissingSetMap(String),
    MissingKanIndex,
    EnumerationTruncated { total: usize },
}

impl std::fmt::Display for KanRefuse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            KanRefuse::NotACategory(detail) => write!(f, "not a category: {detail}"),
            KanRefuse::Functor(detail) => write!(f, "functor: {detail}"),
            KanRefuse::SetValued(detail) => write!(f, "set-valued functor: {detail}"),
            KanRefuse::MissingMorphismImage(name) => write!(f, "missing morphism image {name}"),
            KanRefuse::MissingComposition(detail) => write!(f, "missing composition {detail}"),
            KanRefuse::MissingSetMap(name) => write!(f, "missing set map {name}"),
            KanRefuse::MissingKanIndex => write!(f, "missing kan index"),
            KanRefuse::EnumerationTruncated { total } => {
                write!(f, "end enumeration stopped before {total} tuples")
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct SetValued {
    pub obj_size: BTreeMap<String, usize>,
    pub mor_fn: BTreeMap<String, Vec<usize>>,
}

#[derive(Debug, Clone)]
pub struct FinFunctor {
    pub obj_map: BTreeMap<String, String>,
    pub mor_map: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KanResult {
    pub obj_size: BTreeMap<String, usize>,
    pub mor_fn: BTreeMap<String, Vec<usize>>,
}

struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, x: usize, y: usize) {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return;
        }
        if self.rank[rx] < self.rank[ry] {
            self.parent[rx] = ry;
        } else if self.rank[rx] > self.rank[ry] {
            self.parent[ry] = rx;
        } else {
            self.parent[ry] = rx;
            self.rank[rx] += 1;
        }
    }

    fn classes(&mut self) -> (Vec<usize>, usize) {
        let n = self.parent.len();
        let mut class_idx: BTreeMap<usize, usize> = BTreeMap::new();
        let mut next = 0usize;
        let mut result = vec![0usize; n];
        for i in 0..n {
            let root = self.find(i);
            let cls = *class_idx.entry(root).or_insert_with(|| {
                let c = next;
                next += 1;
                c
            });
            result[i] = cls;
        }
        (result, next)
    }
}

fn category_ok(cat: &FiniteCategory) -> Result<(), KanRefuse> {
    match validate_category(cat).into_iter().next() {
        Some(violation) => Err(KanRefuse::NotACategory(format!(
            "{}: {}",
            violation.law, violation.detail
        ))),
        None => Ok(()),
    }
}

pub fn validate_functor(
    j: &FiniteCategory,
    c: &FiniteCategory,
    k: &FinFunctor,
) -> Result<(), KanRefuse> {
    for obj in &j.objects {
        let img = k
            .obj_map
            .get(&obj.0)
            .ok_or_else(|| KanRefuse::Functor(format!("object {} has no image", obj.0)))?;
        if !c.objects.contains(&Obj(img.clone())) {
            return Err(KanRefuse::Functor(format!(
                "image {img} of {} is not in the target",
                obj.0
            )));
        }
    }
    for mor in &j.morphisms {
        let img_name = k.mor_map.get(&mor.name).ok_or_else(|| {
            KanRefuse::MissingMorphismImage(mor.name.clone())
        })?;
        let img = c.morphism(img_name).ok_or_else(|| {
            KanRefuse::Functor(format!("image {img_name} of {} is not in the target", mor.name))
        })?;
        let src = k.obj_map.get(&mor.src.0).ok_or_else(|| {
            KanRefuse::Functor(format!("object {} has no image", mor.src.0))
        })?;
        let tgt = k.obj_map.get(&mor.tgt.0).ok_or_else(|| {
            KanRefuse::Functor(format!("object {} has no image", mor.tgt.0))
        })?;
        if img.src.0 != *src || img.tgt.0 != *tgt {
            return Err(KanRefuse::Functor(format!("{} does not preserve source and target", mor.name)));
        }
    }
    for obj in &j.objects {
        let id_name = j.id_of.get(&obj.0).ok_or_else(|| {
            KanRefuse::NotACategory(format!("no identity for {}", obj.0))
        })?;
        let image_obj = &k.obj_map[&obj.0];
        let image_id = c.id_of.get(image_obj).ok_or_else(|| {
            KanRefuse::NotACategory(format!("no identity for {image_obj}"))
        })?;
        let got = k.mor_map.get(id_name).ok_or_else(|| {
            KanRefuse::MissingMorphismImage(id_name.clone())
        })?;
        if got != image_id {
            return Err(KanRefuse::Functor(format!(
                "identity {id_name} maps to {got}, not {image_id}"
            )));
        }
    }
    for f in &j.morphisms {
        for g in &j.morphisms {
            if f.tgt != g.src {
                continue;
            }
            let Some(gf) = j.compose2(f, g) else {
                return Err(KanRefuse::MissingComposition(format!("{} then {}", f.name, g.name)));
            };
            let kf = c
                .morphism(&k.mor_map[&f.name])
                .ok_or_else(|| KanRefuse::MissingMorphismImage(f.name.clone()))?;
            let kg = c
                .morphism(&k.mor_map[&g.name])
                .ok_or_else(|| KanRefuse::MissingMorphismImage(g.name.clone()))?;
            let kgf = c
                .morphism(&k.mor_map[&gf.name])
                .ok_or_else(|| KanRefuse::MissingMorphismImage(gf.name.clone()))?;
            let composed = c.compose2(kf, kg).ok_or_else(|| {
                KanRefuse::MissingComposition(format!("image of {} then {}", f.name, g.name))
            })?;
            if composed.name != kgf.name {
                return Err(KanRefuse::Functor(format!(
                    "composition of {} then {} is not preserved",
                    f.name, g.name
                )));
            }
        }
    }
    Ok(())
}

pub fn validate_set_valued(j: &FiniteCategory, d: &SetValued) -> Result<(), KanRefuse> {
    for obj in &j.objects {
        let size = *d.obj_size.get(&obj.0).ok_or_else(|| {
            KanRefuse::SetValued(format!("missing size for {}", obj.0))
        })?;
        let id = j.id_of.get(&obj.0).ok_or_else(|| {
            KanRefuse::NotACategory(format!("no identity for {}", obj.0))
        })?;
        let id_map = d.mor_fn.get(id).ok_or_else(|| KanRefuse::MissingSetMap(id.clone()))?;
        if id_map.len() != size || id_map.iter().enumerate().any(|(i, &y)| i != y) {
            return Err(KanRefuse::SetValued(format!("identity {id} is not the identity function")));
        }
    }
    for f in &j.morphisms {
        for g in &j.morphisms {
            if f.tgt != g.src {
                continue;
            }
            let gf = j.compose2(f, g).ok_or_else(|| {
                KanRefuse::MissingComposition(format!("{} then {}", f.name, g.name))
            })?;
            let d_f = d.mor_fn.get(&f.name).ok_or_else(|| KanRefuse::MissingSetMap(f.name.clone()))?;
            let d_g = d.mor_fn.get(&g.name).ok_or_else(|| KanRefuse::MissingSetMap(g.name.clone()))?;
            let d_gf = d.mor_fn.get(&gf.name).ok_or_else(|| KanRefuse::MissingSetMap(gf.name.clone()))?;
            let src_size = *d.obj_size.get(&f.src.0).ok_or_else(|| {
                KanRefuse::SetValued(format!("missing size for {}", f.src.0))
            })?;
            if d_f.len() != src_size {
                return Err(KanRefuse::SetValued(format!("{} has the wrong length", f.name)));
            }
            for (x, &fx) in d_f.iter().enumerate() {
                let composed = *d_g.get(fx).ok_or_else(|| KanRefuse::MissingKanIndex)?;
                let direct = *d_gf.get(x).ok_or_else(|| KanRefuse::MissingKanIndex)?;
                if composed != direct {
                    return Err(KanRefuse::SetValued(format!(
                        "{} then {} disagrees with {} at {x}",
                        f.name, g.name, gf.name
                    )));
                }
            }
        }
    }
    Ok(())
}

fn is_identity(cat: &FiniteCategory, mor: &crate::finite::Mor) -> bool {
    cat.id_of.get(&mor.src.0).is_some_and(|id| id == &mor.name)
}

/// `Ok(None)` means the two arrows do not meet. A missing table entry for arrows
/// that do meet is a refusal. The historical copy treated both as a skip.
fn required_composite<'a>(
    cat: &'a FiniteCategory,
    earlier: &crate::finite::Mor,
    later: &crate::finite::Mor,
) -> Result<Option<&'a crate::finite::Mor>, KanRefuse> {
    if earlier.tgt != later.src {
        return Ok(None);
    }
    match cat.compose2(earlier, later) {
        Some(mor) => Ok(Some(mor)),
        None => Err(KanRefuse::MissingComposition(format!(
            "{} then {}",
            earlier.name, later.name
        ))),
    }
}

struct LanAtObj {
    pairs: Vec<(String, String, usize)>,
    class_of: Vec<usize>,
    num_classes: usize,
}

pub fn left_kan(
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
    d: &SetValued,
) -> Result<KanResult, KanRefuse> {
    category_ok(j_cat)?;
    category_ok(c_cat)?;
    validate_functor(j_cat, c_cat, k)?;
    validate_set_valued(j_cat, d)?;

    let mut obj_size = BTreeMap::new();
    let mut mor_fn = BTreeMap::new();
    let mut lan_data: BTreeMap<String, LanAtObj> = BTreeMap::new();

    for c_obj in &c_cat.objects {
        let c_name = &c_obj.0;
        let mut pairs: Vec<(String, String, usize)> = Vec::new();
        let mut total = 0usize;
        for j_obj in &j_cat.objects {
            let j_name = &j_obj.0;
            let kj_name = k.obj_map.get(j_name).ok_or_else(|| {
                KanRefuse::Functor(format!("object {j_name} has no image"))
            })?;
            let kj = Obj(kj_name.clone());
            let dj = *d.obj_size.get(j_name).ok_or_else(|| {
                KanRefuse::SetValued(format!("missing size for {j_name}"))
            })?;
            for f in c_cat.hom(&kj, c_obj) {
                pairs.push((j_name.clone(), f.name.clone(), total));
                total += dj;
            }
        }
        if total == 0 {
            obj_size.insert(c_name.clone(), 0);
            lan_data.insert(
                c_name.clone(),
                LanAtObj {
                    pairs,
                    class_of: Vec::new(),
                    num_classes: 0,
                },
            );
            continue;
        }
        let mut uf = UnionFind::new(total);
        for alpha in &j_cat.morphisms {
            if is_identity(j_cat, alpha) {
                continue;
            }
            let j1 = &alpha.src.0;
            let j2 = &alpha.tgt.0;
            let k_alpha_name = k.mor_map.get(&alpha.name).ok_or_else(|| {
                KanRefuse::MissingMorphismImage(alpha.name.clone())
            })?;
            let k_alpha = c_cat.morphism(k_alpha_name).ok_or_else(|| {
                KanRefuse::MissingMorphismImage(k_alpha_name.clone())
            })?;
            let d_alpha = d.mor_fn.get(&alpha.name).ok_or_else(|| {
                KanRefuse::MissingSetMap(alpha.name.clone())
            })?;
            let dj1 = *d.obj_size.get(j1).ok_or_else(|| {
                KanRefuse::SetValued(format!("missing size for {j1}"))
            })?;
            if d_alpha.len() != dj1 {
                return Err(KanRefuse::SetValued(format!("{} has the wrong length", alpha.name)));
            }
            for &(ref pj, ref pf, p_offset) in &pairs {
                if pj != j2 {
                    continue;
                }
                let f_mor = c_cat.morphism(pf).ok_or_else(|| KanRefuse::MissingKanIndex)?;
                let Some(comp) = required_composite(c_cat, k_alpha, f_mor)? else {
                    continue;
                };
                let partner = pairs
                    .iter()
                    .find(|(j, f, _)| j == j1 && f == &comp.name)
                    .ok_or(KanRefuse::MissingKanIndex)?;
                let q_offset = partner.2;
                for x in 0..dj1 {
                    uf.union(p_offset + d_alpha[x], q_offset + x);
                }
            }
        }
        let (class_of, num_classes) = uf.classes();
        obj_size.insert(c_name.clone(), num_classes);
        lan_data.insert(
            c_name.clone(),
            LanAtObj {
                pairs,
                class_of,
                num_classes,
            },
        );
    }

    for g in &c_cat.morphisms {
        let data_src = &lan_data[&g.src.0];
        let data_tgt = &lan_data[&g.tgt.0];
        if data_src.num_classes == 0 {
            mor_fn.insert(g.name.clone(), Vec::new());
            continue;
        }
        let mut fn_vec = vec![None; data_src.num_classes];
        for &(ref j_name, ref f_name, offset) in &data_src.pairs {
            let dj = d.obj_size[j_name];
            for x in 0..dj {
                let cls = data_src.class_of[offset + x];
                if fn_vec[cls].is_some() {
                    continue;
                }
                let f_mor = c_cat.morphism(f_name).ok_or(KanRefuse::MissingKanIndex)?;
                let Some(gf) = required_composite(c_cat, f_mor, g)? else {
                    continue;
                };
                let tgt = data_tgt
                    .pairs
                    .iter()
                    .find(|(j, f, _)| j == j_name && f == &gf.name)
                    .ok_or(KanRefuse::MissingKanIndex)?;
                fn_vec[cls] = Some(data_tgt.class_of[tgt.2 + x]);
            }
        }
        let mut out = Vec::with_capacity(fn_vec.len());
        for image in fn_vec {
            out.push(image.ok_or(KanRefuse::MissingKanIndex)?);
        }
        mor_fn.insert(g.name.clone(), out);
    }
    Ok(KanResult { obj_size, mor_fn })
}

struct RanAtObj {
    pairs: Vec<(String, String)>,
    valid_tuples: Vec<Vec<usize>>,
}

pub fn right_kan(
    j_cat: &FiniteCategory,
    c_cat: &FiniteCategory,
    k: &FinFunctor,
    d: &SetValued,
) -> Result<KanResult, KanRefuse> {
    category_ok(j_cat)?;
    category_ok(c_cat)?;
    validate_functor(j_cat, c_cat, k)?;
    validate_set_valued(j_cat, d)?;

    let mut obj_size = BTreeMap::new();
    let mut mor_fn = BTreeMap::new();
    let mut ran_data: BTreeMap<String, RanAtObj> = BTreeMap::new();

    for c_obj in &c_cat.objects {
        let c_name = &c_obj.0;
        let mut pairs: Vec<(String, String)> = Vec::new();
        for j_obj in &j_cat.objects {
            let j_name = &j_obj.0;
            let kj = Obj(k.obj_map[j_name].clone());
            for f in c_cat.hom(c_obj, &kj) {
                pairs.push((j_name.clone(), f.name.clone()));
            }
        }
        if pairs.is_empty() {
            obj_size.insert(c_name.clone(), 1);
            ran_data.insert(
                c_name.clone(),
                RanAtObj {
                    pairs,
                    valid_tuples: vec![Vec::new()],
                },
            );
            continue;
        }
        let sizes: Vec<usize> = pairs
            .iter()
            .map(|(j, _)| d.obj_size[j])
            .collect();
        if sizes.iter().any(|&s| s == 0) {
            obj_size.insert(c_name.clone(), 0);
            ran_data.insert(
                c_name.clone(),
                RanAtObj {
                    pairs,
                    valid_tuples: Vec::new(),
                },
            );
            continue;
        }
        let total = sizes.iter().try_fold(1usize, |acc, &s| acc.checked_mul(s));
        let Some(total) = total else {
            return Err(KanRefuse::EnumerationTruncated { total: usize::MAX });
        };
        if total > TUPLE_CAP {
            return Err(KanRefuse::EnumerationTruncated { total });
        }
        let mut valid = Vec::new();
        let n = pairs.len();
        'outer: for idx in 0..total {
            let mut tuple = vec![0usize; n];
            let mut rem = idx;
            for i in (0..n).rev() {
                tuple[i] = rem % sizes[i];
                rem /= sizes[i];
            }
            for alpha in &j_cat.morphisms {
                if is_identity(j_cat, alpha) {
                    continue;
                }
                let d_alpha = &d.mor_fn[&alpha.name];
                let k_alpha = c_cat.morphism(&k.mor_map[&alpha.name]).ok_or_else(|| {
                    KanRefuse::MissingMorphismImage(alpha.name.clone())
                })?;
                for (i, (pj1, pf)) in pairs.iter().enumerate() {
                    if pj1 != &alpha.src.0 {
                        continue;
                    }
                    let f_mor = c_cat.morphism(pf).ok_or(KanRefuse::MissingKanIndex)?;
                    let Some(kaf) = required_composite(c_cat, f_mor, k_alpha)? else {
                        continue;
                    };
                    let pi = pairs
                        .iter()
                        .position(|(j, f)| j == &alpha.tgt.0 && f == &kaf.name)
                        .ok_or(KanRefuse::MissingKanIndex)?;
                    if d_alpha[tuple[i]] != tuple[pi] {
                        continue 'outer;
                    }
                }
            }
            valid.push(tuple);
        }
        obj_size.insert(c_name.clone(), valid.len());
        ran_data.insert(
            c_name.clone(),
            RanAtObj {
                pairs,
                valid_tuples: valid,
            },
        );
    }

    for g in &c_cat.morphisms {
        let data_tgt = &ran_data[&g.tgt.0];
        let data_src = &ran_data[&g.src.0];
        if data_tgt.valid_tuples.is_empty() {
            mor_fn.insert(g.name.clone(), Vec::new());
            continue;
        }
        let mut fn_vec = Vec::with_capacity(data_tgt.valid_tuples.len());
        for tgt_tuple in &data_tgt.valid_tuples {
            let mut src_tuple = vec![0usize; data_src.pairs.len()];
            for (i, (j, f_name)) in data_src.pairs.iter().enumerate() {
                let f_mor = c_cat.morphism(f_name).ok_or(KanRefuse::MissingKanIndex)?;
                let Some(fg) = required_composite(c_cat, g, f_mor)? else {
                    continue;
                };
                let tgt_idx = data_tgt
                    .pairs
                    .iter()
                    .position(|(tj, tf)| tj == j && tf == &fg.name)
                    .ok_or(KanRefuse::MissingKanIndex)?;
                src_tuple[i] = tgt_tuple[tgt_idx];
            }
            let src_idx = data_src
                .valid_tuples
                .iter()
                .position(|t| t == &src_tuple)
                .ok_or(KanRefuse::MissingKanIndex)?;
            fn_vec.push(src_idx);
        }
        mor_fn.insert(g.name.clone(), fn_vec);
    }
    Ok(KanResult { obj_size, mor_fn })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::finite::{discrete, triangle, FiniteCategory};

    fn identity_functor(cat: &FiniteCategory) -> FinFunctor {
        FinFunctor {
            obj_map: cat.objects.iter().map(|o| (o.0.clone(), o.0.clone())).collect(),
            mor_map: cat.morphisms.iter().map(|m| (m.name.clone(), m.name.clone())).collect(),
        }
    }

    fn arrow_d() -> SetValued {
        SetValued {
            obj_size: [("a".into(), 2), ("b".into(), 3)].into(),
            mor_fn: [
                ("id_a".into(), vec![0, 1]),
                ("id_b".into(), vec![0, 1, 2]),
                ("f".into(), vec![0, 1]),
            ]
            .into(),
        }
    }

    #[test]
    fn identity_lan_and_ran_keep_the_set_sizes() {
        let cat = FiniteCategory::arrow2();
        let k = identity_functor(&cat);
        let d = arrow_d();
        let lan = left_kan(&cat, &cat, &k, &d).unwrap();
        let ran = right_kan(&cat, &cat, &k, &d).unwrap();
        assert_eq!(lan.obj_size["a"], 2);
        assert_eq!(lan.obj_size["b"], 3);
        assert_eq!(ran.obj_size["a"], 2);
        assert_eq!(ran.obj_size["b"], 3);
    }

    #[test]
    fn lan_to_a_point_is_the_coproduct_and_ran_is_the_product() {
        let j = discrete(2);
        let one = discrete(1);
        let k = FinFunctor {
            obj_map: [("o0".into(), "o0".into()), ("o1".into(), "o0".into())].into(),
            mor_map: [("id_o0".into(), "id_o0".into()), ("id_o1".into(), "id_o0".into())].into(),
        };
        let d = SetValued {
            obj_size: [("o0".into(), 2), ("o1".into(), 3)].into(),
            mor_fn: [("id_o0".into(), vec![0, 1]), ("id_o1".into(), vec![0, 1, 2])].into(),
        };
        assert_eq!(left_kan(&j, &one, &k, &d).unwrap().obj_size["o0"], 5);
        assert_eq!(right_kan(&j, &one, &k, &d).unwrap().obj_size["o0"], 6);
    }

    #[test]
    fn lan_along_an_inclusion_pushes_the_set_forward() {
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
        let lan = left_kan(&sub, &full, &k, &d).unwrap();
        assert_eq!(lan.obj_size["a"], 3);
        assert_eq!(lan.obj_size["b"], 3);
    }

    #[test]
    fn a_bad_object_image_and_a_missing_set_map_are_refusals() {
        let j = discrete(1);
        let c = discrete(1);
        let bad = FinFunctor {
            obj_map: [("o0".into(), "nonexistent".into())].into(),
            mor_map: [("id_o0".into(), "id_o0".into())].into(),
        };
        let d = SetValued {
            obj_size: [("o0".into(), 1)].into(),
            mor_fn: [("id_o0".into(), vec![0])].into(),
        };
        assert!(left_kan(&j, &c, &bad, &d).is_err());

        let cat = FiniteCategory::arrow2();
        let k = identity_functor(&cat);
        let mut broken = arrow_d();
        broken.mor_fn.remove("f");
        assert!(matches!(
            left_kan(&cat, &cat, &k, &broken),
            Err(KanRefuse::MissingSetMap(_))
        ));
    }

    #[test]
    fn an_end_past_the_cap_is_not_a_partial_count() {
        let j = discrete(6);
        let one = discrete(1);
        let k = FinFunctor {
            obj_map: (0..6).map(|i| (format!("o{i}"), "o0".into())).collect(),
            mor_map: (0..6).map(|i| (format!("id_o{i}"), "id_o0".into())).collect(),
        };
        let d = SetValued {
            obj_size: (0..6).map(|i| (format!("o{i}"), 10)).collect(),
            mor_fn: (0..6).map(|i| (format!("id_o{i}"), (0..10).collect())).collect(),
        };
        assert!(matches!(
            right_kan(&j, &one, &k, &d),
            Err(KanRefuse::EnumerationTruncated { total: 1_000_000 })
        ));
    }

    #[test]
    fn constant_one_and_the_empty_source_keep_their_sizes() {
        let cat = triangle();
        let k = identity_functor(&cat);
        let d = SetValued {
            obj_size: cat.objects.iter().map(|o| (o.0.clone(), 1)).collect(),
            mor_fn: cat
                .morphisms
                .iter()
                .map(|m| (m.name.clone(), vec![0]))
                .collect(),
        };
        let lan = left_kan(&cat, &cat, &k, &d).unwrap();
        for obj in &cat.objects {
            assert_eq!(lan.obj_size[&obj.0], 1);
        }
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
        let lan = left_kan(&empty, &c, &k, &d).unwrap();
        let ran = right_kan(&empty, &c, &k, &d).unwrap();
        for obj in &c.objects {
            assert_eq!(lan.obj_size[&obj.0], 0);
            assert_eq!(ran.obj_size[&obj.0], 1);
        }
    }

    #[test]
    fn a_missing_index_is_not_reported_as_zero() {
        let message = KanRefuse::MissingKanIndex.to_string();
        assert_eq!(message, "missing kan index");
        assert!(!message.contains('0'));
    }
}
