//! Heath (1971) / Fagin (1977) binary splits, FD projection, losslessness,
//! dependency preservation, and Bernstein (1976) 3NF synthesis (`NF-07`).
//!
//! AuthorityEffect: None.

use super::chase::{chase_join_dependency, ChaseOptions, ChaseStatus};
use super::schema::{
    combinations, compute_attribute_closure, compute_minimal_cover, union_all, AttrSet,
    FunctionalDependency, MultivaluedDependency, RelationalError, RelationalSchema,
};

fn ensure_subset(attrs: &AttrSet, heading: &AttrSet) -> Result<(), RelationalError> {
    let extra: AttrSet = attrs.difference(heading).cloned().collect();
    if !extra.is_empty() {
        return Err(RelationalError::OutOfHeadingAttributes {
            attrs: extra,
            heading: heading.clone(),
        });
    }
    Ok(())
}

/// Heath (1971) binary split for a non-trivial FD `X -> Y`: `(X ∪ Y, H \ (Y \ X))`.
pub fn heath_binary_split(
    heading: &AttrSet,
    fd: &FunctionalDependency,
) -> Result<(AttrSet, AttrSet), RelationalError> {
    if heading.is_empty() {
        return Err(RelationalError::EmptyHeading);
    }
    ensure_subset(&fd.determinant, heading)?;
    ensure_subset(&fd.dependent, heading)?;
    if fd.is_trivial() {
        return Err(RelationalError::TrivialDependency);
    }
    let r1: AttrSet = fd.determinant.union(&fd.dependent).cloned().collect();
    let y_minus_x: AttrSet = fd.dependent.difference(&fd.determinant).cloned().collect();
    let r2: AttrSet = heading.difference(&y_minus_x).cloned().collect();
    Ok((r1, r2))
}

/// Fagin (1977) binary split for an MVD `X ->> Y`: `(X ∪ Y, X ∪ (H \ (X ∪ Y)))`.
pub fn fagin_binary_split(
    heading: &AttrSet,
    mvd: &MultivaluedDependency,
) -> Result<(AttrSet, AttrSet), RelationalError> {
    if heading.is_empty() {
        return Err(RelationalError::EmptyHeading);
    }
    ensure_subset(&mvd.determinant, heading)?;
    ensure_subset(&mvd.dependent, heading)?;
    if mvd.is_trivial(heading) {
        return Err(RelationalError::TrivialDependency);
    }
    let xy: AttrSet = mvd.determinant.union(&mvd.dependent).cloned().collect();
    let rest: AttrSet = heading.difference(&xy).cloned().collect();
    let r2: AttrSet = mvd.determinant.union(&rest).cloned().collect();
    Ok((xy, r2))
}

/// Projection of `dependencies` onto `subset`, reduced to a minimal cover.
pub fn project_functional_dependencies(
    dependencies: &[FunctionalDependency],
    subset: &AttrSet,
) -> Vec<FunctionalDependency> {
    let members: Vec<String> = subset.iter().cloned().collect();
    let mut projected = Vec::new();
    for size in 1..members.len() {
        for comb in combinations(&members, size) {
            let det: AttrSet = comb.into_iter().collect();
            let dep: AttrSet = compute_attribute_closure(&det, dependencies)
                .intersection(subset)
                .filter(|a| !det.contains(*a))
                .cloned()
                .collect();
            if !dep.is_empty() {
                projected.push(FunctionalDependency {
                    determinant: det,
                    dependent: dep,
                });
            }
        }
    }
    compute_minimal_cover(&projected)
}

/// Lossless-join check using full fixpoint chase (`early_exit = false`).
pub fn is_lossless_decomposition(
    schema: &RelationalSchema,
    components: &[AttrSet],
) -> Result<bool, RelationalError> {
    let union = union_all(components);
    if union != schema.attributes {
        return Err(RelationalError::ComponentUnionMismatch {
            union,
            heading: schema.attributes.clone(),
        });
    }
    if components.len() == 1 && components[0] == schema.attributes {
        return Ok(true);
    }
    let res = chase_join_dependency(
        &schema.attributes,
        &schema.dependency_list(),
        components,
        &ChaseOptions::full(),
    )?;
    match res.status {
        ChaseStatus::Accept => Ok(true),
        ChaseStatus::Reject => Ok(false),
        ChaseStatus::BudgetUnknown => Err(RelationalError::BudgetExhausted),
    }
}

/// Checks whether the union of projected FDs across `components` entails every FD of `schema`.
pub fn is_dependency_preserving(schema: &RelationalSchema, components: &[AttrSet]) -> bool {
    let deps = schema.dependency_list();
    let mut projected_all = Vec::new();
    for comp in components {
        projected_all.extend(project_functional_dependencies(&deps, comp));
    }
    deps.iter().all(|fd| {
        let cl = compute_attribute_closure(&fd.determinant, &projected_all);
        fd.dependent.is_subset(&cl)
    })
}

/// Bernstein (1976) 3NF synthesis: lossless and dependency-preserving.
pub fn synthesize_3nf_bernstein(schema: &RelationalSchema) -> Vec<AttrSet> {
    let cover = compute_minimal_cover(&schema.dependency_list());
    let mut groups: Vec<(AttrSet, AttrSet)> = Vec::new();
    for fd in &cover {
        if let Some(entry) = groups.iter_mut().find(|(d, _)| *d == fd.determinant) {
            entry.1.extend(fd.dependent.iter().cloned());
        } else {
            groups.push((fd.determinant.clone(), fd.dependent.clone()));
        }
    }
    let mut subschemas: Vec<AttrSet> = groups
        .iter()
        .map(|(d, y)| d.union(y).cloned().collect())
        .collect();
    let keys = schema.candidate_keys();
    if !keys.is_empty() && !keys.iter().any(|k| subschemas.iter().any(|s| k.is_subset(s))) {
        let mut ordered = keys;
        ordered.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        subschemas.push(ordered[0].clone());
    }
    let mut pruned: Vec<AttrSet> = Vec::new();
    for s1 in &subschemas {
        let dominated = subschemas.iter().any(|s2| s1.is_subset(s2) && s1 != s2);
        if !dominated && !pruned.contains(s1) {
            pruned.push(s1.clone());
        }
    }
    pruned.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
    pruned
}
