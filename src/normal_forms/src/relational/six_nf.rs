//! Semantic 6NF checker with heading-coverage check, maximal-proper projection
//! reduction (`SnfRetirement.SixNf`), and subsingleton-domain failure boundary
//! (`SnfRetirement.SixNfDomains`) (`NF-05`, `NF-06`).
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::chase::{chase_join_dependency, ChaseOptions, ChaseStatus};
use super::schema::{AttrSet, JoinDependency, RelationalError, RelationalSchema};

/// 6NF verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SixNfVerdict {
    Holds,
    Violated { reason: String },
}

/// Maximal-proper projection family `{ H \ {a} : a ∈ H }` (requires `|H| >= 2`).
pub fn maximal_proper_components(heading: &AttrSet) -> Vec<AttrSet> {
    if heading.len() < 2 {
        return Vec::new();
    }
    heading
        .iter()
        .map(|omit| {
            let mut c = heading.clone();
            c.remove(omit);
            c
        })
        .collect()
}

/// Checks semantic 6NF against supplied JDs, optional per-column domain sizes,
/// and the maximal-proper projection family under `schema.dependencies`.
pub fn check_6nf(
    schema: &RelationalSchema,
    jds: &[JoinDependency],
    domain_sizes: Option<&BTreeMap<String, usize>>,
) -> Result<SixNfVerdict, RelationalError> {
    if schema.attributes.is_empty() {
        return Err(RelationalError::EmptyHeading);
    }
    for jd in jds {
        if jd.heading != schema.attributes {
            return Err(RelationalError::HeadingMismatch {
                declared: jd.heading.clone(),
                expected: schema.attributes.clone(),
            });
        }
    }

    // Mirrors SnfRetirement.SixNfDomains.not_sixNF_of_subsingleton.
    if schema.attributes.len() >= 2 {
        if let Some(sizes) = domain_sizes {
            let all_subsingleton = schema
                .attributes
                .iter()
                .all(|a| sizes.get(a).copied().is_some_and(|sz| sz <= 1));
            if all_subsingleton {
                return Ok(SixNfVerdict::Violated {
                    reason: "subsingleton column domains force maximal-proper JD losslessness"
                        .to_string(),
                });
            }
        }
    }

    for jd in jds {
        if !jd.is_trivial() {
            return Ok(SixNfVerdict::Violated {
                reason: format!("non-trivial join dependency declared: {:?}", jd.components),
            });
        }
    }

    // Mirrors SnfRetirement.SixNf.sixNF_iff_not_maximal_holds for |H| >= 2.
    if schema.attributes.len() >= 2 {
        let max_proper = maximal_proper_components(&schema.attributes);
        let res = chase_join_dependency(
            &schema.attributes,
            &schema.dependency_list(),
            &max_proper,
            &ChaseOptions::full(),
        )?;
        match res.status {
            ChaseStatus::Accept => {
                return Ok(SixNfVerdict::Violated {
                    reason: "maximal-proper projection family is implied lossless by FDs"
                        .to_string(),
                });
            }
            ChaseStatus::Reject => {}
            ChaseStatus::BudgetUnknown => return Err(RelationalError::BudgetExhausted),
        }
    }

    Ok(SixNfVerdict::Holds)
}

