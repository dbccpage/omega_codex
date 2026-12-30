//! Family-analysis report policy (ALEPHIR_REFACTOR_006: moved out of
//! `infrastructure/store.rs`).
//!
//! AuthorityEffect: None.
//!
//! Which families are reported, the evidence label each carries (all are
//! syntactic leads, never equivalence), the bounds on cluster and hub
//! queries, and how coverage is judged. Counting and grouping are storage
//! queries behind `FamilyRepository`.

use crate::domain::ir_keys::{DepHub, FamilyAnalysisReport, FamilyCluster};
use crate::outcome::EngineError;
use std::collections::BTreeMap;

/// Hard cap on clusters and hubs per family, whatever the caller asks.
pub const MAX_REPORT_LIMIT: usize = 500;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FamilyMetric {
    ThmDefCount,
    OldHeadConstantNonNull,
    ConclusionHeadNonNull,
    WithBody,
    TheoremWithBody,
    TotalDepEdges,
    MaxCoercionDepth,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FamilyKey {
    /// Same type and body key (declarations with a body).
    ExactExpression,
    /// Same body DAG root.
    SharedBody,
    /// Same type key (theorems and defs).
    ExactType,
    /// Same stripped type key (theorems and defs).
    StrippedType,
    /// Same coercion-stripped key (theorems and defs).
    CoercionStripped,
}

impl FamilyKey {
    pub const ALL: [FamilyKey; 5] = [
        FamilyKey::ExactExpression,
        FamilyKey::SharedBody,
        FamilyKey::ExactType,
        FamilyKey::StrippedType,
        FamilyKey::CoercionStripped,
    ];

    /// Evidence class recorded on every cluster of this family.
    pub fn classification(self) -> &'static str {
        match self {
            FamilyKey::ExactExpression => "exact-type-and-body-key-lead",
            FamilyKey::SharedBody => "shared-body-dag-root-lead",
            FamilyKey::ExactType => "exact-type-key-lead",
            FamilyKey::StrippedType => "stripped-type-lead",
            FamilyKey::CoercionStripped => "structural-lead-only-not-equivalence",
        }
    }
}

pub trait FamilyRepository {
    fn metric(&mut self, metric: FamilyMetric) -> Result<usize, EngineError>;
    fn basis_hint_counts(&mut self) -> Result<BTreeMap<String, usize>, EngineError>;
    fn coercion_depth_histogram(&mut self) -> Result<BTreeMap<String, usize>, EngineError>;
    /// Groups of at least `min_cluster` (>= 1), largest first, at most `limit`.
    fn clusters(
        &mut self,
        key: FamilyKey,
        min_cluster: usize,
        limit: usize,
        classification: &str,
    ) -> Result<Vec<FamilyCluster>, EngineError>;
    fn top_dep_hubs(&mut self, limit: usize) -> Result<Vec<DepHub>, EngineError>;
}

/// Coverage counts the caller established before analysis.
pub struct Coverage {
    pub total_active_decls: usize,
    pub indexed_sig_decls: usize,
    pub missing_sig_decls: usize,
}

pub fn analyze_families<R: FamilyRepository + ?Sized>(
    repo: &mut R,
    db_path: String,
    min_cluster: usize,
    limit: usize,
    coverage: Coverage,
) -> Result<FamilyAnalysisReport, EngineError> {
    let min_cluster = min_cluster.max(1);
    let limit = limit.clamp(1, MAX_REPORT_LIMIT);
    let mut clusters = Vec::with_capacity(FamilyKey::ALL.len());
    for key in FamilyKey::ALL {
        clusters.push(repo.clusters(key, min_cluster, limit, key.classification())?);
    }
    let [exact_expression_clusters, shared_body_clusters, exact_type_clusters, stripped_type_clusters, coercion_stripped_clusters]: [Vec<FamilyCluster>; 5] =
        clusters.try_into().map_err(|_| EngineError::new("internal", "family count"))?;
    Ok(FamilyAnalysisReport {
        db_path,
        total_active_decls: coverage.total_active_decls,
        indexed_sig_decls: coverage.indexed_sig_decls,
        missing_sig_decls: coverage.missing_sig_decls,
        index_coverage_complete: coverage.missing_sig_decls == 0,
        thm_def_count: repo.metric(FamilyMetric::ThmDefCount)?,
        old_head_constant_non_null: repo.metric(FamilyMetric::OldHeadConstantNonNull)?,
        conclusion_head_non_null: repo.metric(FamilyMetric::ConclusionHeadNonNull)?,
        with_body_count: repo.metric(FamilyMetric::WithBody)?,
        thm_with_body_count: repo.metric(FamilyMetric::TheoremWithBody)?,
        total_dep_edges: repo.metric(FamilyMetric::TotalDepEdges)?,
        max_coercion_depth: repo.metric(FamilyMetric::MaxCoercionDepth)?,
        basis_hint_counts: repo.basis_hint_counts()?,
        coercion_depth_histogram: repo.coercion_depth_histogram()?,
        exact_expression_clusters,
        shared_body_clusters,
        exact_type_clusters,
        stripped_type_clusters,
        coercion_stripped_clusters,
        top_dep_hubs: repo.top_dep_hubs(limit)?,
    })
}
