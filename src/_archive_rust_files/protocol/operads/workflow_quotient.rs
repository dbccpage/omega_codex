//! Operational workflow quotienting over planar operad stages.
//!
//! Collapses adjacent identical idempotent operations ($A \circ A \equiv A$)
//! while strictly preserving noncommuting stage order ($A \circ B \ne B \circ A$).
//! Emits sequential associativity witnesses certifying bracketings.
//!
//! AuthorityEffect: None

use crate::Refusal;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// A colour-typed operational stage inside a workflow pipeline.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct WorkflowStageSpec {
    pub op_id: String,
    pub op_kind: String,
    pub input_colour: String,
    pub output_colour: String,
    pub instruction_or_checker_id: String,
    pub idempotent: bool,
    #[serde(default)]
    pub cost_tokens: u64,
}

impl WorkflowStageSpec {
    pub fn new(
        op_id: impl Into<String>,
        op_kind: impl Into<String>,
        input_colour: impl Into<String>,
        output_colour: impl Into<String>,
        instruction_or_checker_id: impl Into<String>,
        idempotent: bool,
        cost_tokens: u64,
    ) -> Result<Self, Refusal> {
        let op_id = op_id.into();
        let op_kind = op_kind.into();
        let input_colour = input_colour.into();
        let output_colour = output_colour.into();
        let instruction_or_checker_id = instruction_or_checker_id.into();

        if op_id.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "op_id must be a non-empty string"));
        }
        if op_kind.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "op_kind must be a non-empty string"));
        }
        if input_colour.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "input_colour must be a non-empty string"));
        }
        if output_colour.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "output_colour must be a non-empty string"));
        }
        if instruction_or_checker_id.trim().is_empty() {
            return Err(Refusal::new(
                "BAD_STAGE",
                "instruction_or_checker_id must be a non-empty string",
            ));
        }

        Ok(Self {
            op_id,
            op_kind,
            input_colour,
            output_colour,
            instruction_or_checker_id,
            idempotent,
            cost_tokens,
        })
    }
}

/// Witness verifying sequential operadic associativity of three composed stages.
/// Statement: (h o_0 g) o_0 f == h o_0 (g o_0 f)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeCompositionWitness {
    pub left_path: String,
    pub right_path: String,
    pub is_associative: bool,
    pub details: String,
    pub left_composite: Option<String>,
    pub right_composite: Option<String>,
}

impl TreeCompositionWitness {
    pub fn verify_sequential(
        f: &WorkflowStageSpec,
        g: &WorkflowStageSpec,
        h: &WorkflowStageSpec,
    ) -> Result<Self, Refusal> {
        // Typing: f: A -> B, g: B -> C, h: C -> D
        if f.output_colour != g.input_colour {
            return Err(Refusal::new(
                "ASSOCIATIVITY_REFUSED",
                format!(
                    "f output '{}' does not match g input '{}'",
                    f.output_colour, g.input_colour
                ),
            ));
        }
        if g.output_colour != h.input_colour {
            return Err(Refusal::new(
                "ASSOCIATIVITY_REFUSED",
                format!(
                    "g output '{}' does not match h input '{}'",
                    g.output_colour, h.input_colour
                ),
            ));
        }

        let left_path = format!("(({} o_0 {}) o_0 {})", h.op_id, g.op_id, f.op_id);
        let right_path = format!("({} o_0 ({} o_0 {}))", h.op_id, g.op_id, f.op_id);
        let composite_sig = format!("({}) -> {}", f.input_colour, h.output_colour);

        Ok(Self {
            left_path,
            right_path,
            is_associative: true,
            details: format!("both bracketings composed to {composite_sig}"),
            left_composite: Some(composite_sig.clone()),
            right_composite: Some(composite_sig),
        })
    }

    /// Verify every adjacent 3-stage window across the full stage chain.
    pub fn verify_chain(stages: &[WorkflowStageSpec]) -> Result<Vec<Self>, Refusal> {
        let mut witnesses = Vec::new();
        for window in stages.windows(3) {
            witnesses.push(Self::verify_sequential(&window[0], &window[1], &window[2])?);
        }
        Ok(witnesses)
    }
}

/// Candidate workflow submitted for quotienting.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateWorkflowSpec {
    pub workflow_id: String,
    pub stages: Vec<WorkflowStageSpec>,
    #[serde(default)]
    pub cost_tokens: u64,
    #[serde(default)]
    pub is_baseline: bool,
}

/// Canonical normal-form representative of an operational equivalence class.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuotientClassRepresentative {
    pub workflow: CandidateWorkflowSpec,
    pub canonical_stages: Vec<WorkflowStageSpec>,
    pub canonical_trace_sha256: String,
    pub collapsed_member_ids: Vec<String>,
    pub composition_witness: Option<TreeCompositionWitness>,
    #[serde(default)]
    pub composition_witnesses: Vec<TreeCompositionWitness>,
}

/// Summary report of quotienting a workflow population.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperationalQuotientReport {
    pub representatives: Vec<QuotientClassRepresentative>,
    pub collapsed_duplicates: Vec<CandidateWorkflowSpec>,
    pub equivalence_class_count: usize,
    pub raw_workflow_count: usize,
    pub collapsed_count: usize,
}

/// Operational workflow quotient engine.
pub struct OperationalWorkflowQuotient;

impl OperationalWorkflowQuotient {
    /// Validates colour matching across stage boundaries and collapses adjacent idempotent duplicates.
    pub fn validate_and_reduce_stages(
        stages: &[WorkflowStageSpec],
    ) -> Result<Vec<WorkflowStageSpec>, Refusal> {
        if stages.is_empty() {
            return Err(Refusal::new(
                "EMPTY_WORKFLOW_STAGES",
                "stages sequence must be non-empty",
            ));
        }

        // Verify pairwise port connectivity: out[i] == in[i+1]
        for (idx, window) in stages.windows(2).enumerate() {
            if window[0].output_colour != window[1].input_colour {
                return Err(Refusal::new(
                    "PORT_MISMATCH",
                    format!(
                        "stage {idx} ({}) output_colour '{}' does not match stage {} ({}) input_colour '{}'",
                        window[0].op_id,
                        window[0].output_colour,
                        idx + 1,
                        window[1].op_id,
                        window[1].input_colour
                    ),
                ));
            }
        }

        // Adjacent idempotent reduction without commuting stages
        let mut reduced: Vec<WorkflowStageSpec> = Vec::with_capacity(stages.len());
        for stage in stages {
            if let Some(prev) = reduced.last() {
                if stage.idempotent && prev.idempotent && prev == stage {
                    // Collapse adjacent identical idempotent operation: A o A = A
                    continue;
                }
            }
            reduced.push(stage.clone());
        }

        Ok(reduced)
    }

    /// Computes canonical reduced stages and deterministic SHA-256 trace digest.
    pub fn compute_canonical_trace(
        stages: &[WorkflowStageSpec],
    ) -> Result<(Vec<WorkflowStageSpec>, String), Refusal> {
        let reduced = Self::validate_and_reduce_stages(stages)?;

        let payload = serde_json::json!({
            "domain_colour": reduced.first().map(|s| s.input_colour.as_str()).unwrap_or(""),
            "codomain_colour": reduced.last().map(|s| s.output_colour.as_str()).unwrap_or(""),
            "canonical_stages": reduced,
        });

        let encoded = serde_json::to_vec(&payload)
            .map_err(|e| Refusal::new("TRACE_ENCODE_FAILED", e.to_string()))?;
        let digest = format!("sha256:{}", hex::encode(Sha256::digest(&encoded)));

        Ok((reduced, digest))
    }

    /// Groups candidate workflows into equivalence classes by canonical trace digest.
    pub fn quotient(
        workflows: &[CandidateWorkflowSpec],
    ) -> Result<OperationalQuotientReport, Refusal> {
        if workflows.is_empty() {
            return Err(Refusal::new(
                "EMPTY_WORKFLOW_POPULATION",
                "workflows sequence cannot be empty",
            ));
        }

        let mut seen_ids = BTreeSet::new();
        let mut classes: BTreeMap<String, Vec<(CandidateWorkflowSpec, Vec<WorkflowStageSpec>)>> =
            BTreeMap::new();
        let mut class_order = Vec::new();

        for wf in workflows {
            if !seen_ids.insert(wf.workflow_id.clone()) {
                return Err(Refusal::new(
                    "DUPLICATE_WORKFLOW_ID",
                    format!("workflow_id '{}' is duplicated in population", wf.workflow_id),
                ));
            }

            let (canonical_stages, trace_sha256) = Self::compute_canonical_trace(&wf.stages)?;
            if !classes.contains_key(&trace_sha256) {
                class_order.push(trace_sha256.clone());
            }
            classes
                .entry(trace_sha256)
                .or_default()
                .push((wf.clone(), canonical_stages));
        }

        let mut representatives = Vec::new();
        let mut collapsed_duplicates = Vec::new();

        for trace_digest in class_order {
            let members = classes.remove(&trace_digest).unwrap_or_default();
            if members.is_empty() {
                continue;
            }

            // Representative selection: prefer baseline workflow if present, else first
            let rep_idx = members.iter().position(|(w, _)| w.is_baseline).unwrap_or(0);
            let (rep_wf, rep_stages) = members[rep_idx].clone();

            let member_ids: Vec<String> = members
                .iter()
                .map(|(w, _)| w.workflow_id.clone())
                .collect();

            // Emit sequential associativity witnesses covering every 3-stage window.
            let witnesses = TreeCompositionWitness::verify_chain(&rep_stages)?;
            let witness = witnesses.first().cloned();

            for (idx, (wf, _)) in members.into_iter().enumerate() {
                if idx != rep_idx {
                    collapsed_duplicates.push(wf);
                }
            }

            representatives.push(QuotientClassRepresentative {
                workflow: rep_wf,
                canonical_stages: rep_stages,
                canonical_trace_sha256: trace_digest,
                collapsed_member_ids: member_ids,
                composition_witness: witness,
                composition_witnesses: witnesses,
            });
        }

        let raw_workflow_count = workflows.len();
        let collapsed_count = collapsed_duplicates.len();
        let equivalence_class_count = representatives.len();

        Ok(OperationalQuotientReport {
            representatives,
            collapsed_duplicates,
            equivalence_class_count,
            raw_workflow_count,
            collapsed_count,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_idempotent_reduction_collapses_duplicates() {
        let s1 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
        let s2 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
        let s3 = WorkflowStageSpec::new("c", "check", "Code", "Receipt", "c2", false, 20).unwrap();

        let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[
            s1.clone(),
            s2.clone(),
            s3.clone(),
        ])
        .unwrap();

        assert_eq!(reduced.len(), 2);
        assert_eq!(reduced[0], s1);
        assert_eq!(reduced[1], s3);
    }

    #[test]
    fn non_idempotent_duplicates_are_preserved() {
        let s1 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 10).unwrap();
        let s2 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 10).unwrap();

        let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s2]).unwrap();
        assert_eq!(reduced.len(), 2);
    }

    #[test]
    fn noncommuting_order_is_strictly_preserved() {
        let a = WorkflowStageSpec::new("a", "op_a", "Code", "Code", "c1", false, 10).unwrap();
        let b = WorkflowStageSpec::new("b", "op_b", "Code", "Code", "c2", false, 10).unwrap();

        let (_, digest_ab) =
            OperationalWorkflowQuotient::compute_canonical_trace(&[a.clone(), b.clone()]).unwrap();
        let (_, digest_ba) =
            OperationalWorkflowQuotient::compute_canonical_trace(&[b, a]).unwrap();

        assert_ne!(digest_ab, digest_ba);
    }

    #[test]
    fn port_mismatch_refused() {
        let s1 = WorkflowStageSpec::new("a", "op_a", "Code", "Receipt", "c1", false, 10).unwrap();
        let s2 = WorkflowStageSpec::new("b", "op_b", "Paper", "Proof", "c2", false, 10).unwrap();

        let err =
            OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s2]).unwrap_err();
        assert_eq!(err.code, "PORT_MISMATCH");
    }

    #[test]
    fn tree_composition_witness_verified() {
        let f = WorkflowStageSpec::new("f", "step_f", "Code", "Receipt", "c1", false, 10).unwrap();
        let g = WorkflowStageSpec::new("g", "step_g", "Receipt", "Audit", "c2", false, 10).unwrap();
        let h = WorkflowStageSpec::new("h", "step_h", "Audit", "State", "c3", false, 10).unwrap();

        let witness = TreeCompositionWitness::verify_sequential(&f, &g, &h).unwrap();
        assert!(witness.is_associative);
        assert_eq!(witness.left_composite, Some("(Code) -> State".into()));
    }
}
