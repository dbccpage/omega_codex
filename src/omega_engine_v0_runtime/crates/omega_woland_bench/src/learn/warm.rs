//! The W-warm learner, wired into the runner as hooks. AuthorityEffect: None.
use super::formulary::{select_from, BenchFormulary, ADMISSION_ISSUER};
use super::mine::{mine, reproduce_twice};
use super::transport::{transport, RELATION_ROLES};
use crate::answer::ANSWER_SCHEMA_TEXT;
use crate::arms::{extract_prompt, OperandText, CHECKER_ID, SYSTEM_TEXT};
use crate::disguise::{render, Disguise};
use crate::instance::{generate_tournament, RenderPlan};
use crate::ledger::{BenchLedger, LedgerKind};
use crate::manifest::{Arm, KeyLine, Manifest, PublicInstance, TestSpec};
use crate::runner::{GradedTriple, RunHooks};
use crate::seed::SeedStream;
use crate::BenchError;
use omega_epistemic_immune_system::thymus::{ThymusGate, ThymusVerdict};
use omega_prompt_civilization::prompt_family::{text_digest, Fitness, PromptNode, RepairStep, Shape};
use serde_json::json;
use std::collections::BTreeMap;

pub const MAX_OPERANDS: usize = 3;
pub const MAX_OPERAND_TOKENS: usize = 1200;
pub const PANEL_SIZE: u32 = 24;

/// The sealed self panel: Condorcet controls no solver ever sees, plus the
/// fixed prompt texts every turn carries. The panel seed is derived from the
/// manifest's seed digest (the run seed itself is not in the manifest).
pub fn self_panel(manifest: &Manifest) -> Result<ThymusGate, BenchError> {
    let digest = hex::decode(&manifest.spec.seed_sha256).map_err(|e| BenchError::new("MANIFEST_INVALID", e.to_string()))?;
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(digest.get(..8).ok_or_else(|| BenchError::new("MANIFEST_INVALID", "seed digest"))?);
    let mut stream = SeedStream::new(u64::from_le_bytes(bytes), "omega_woland_bench.self_panel");
    let mut samples = vec![SYSTEM_TEXT.to_string(), ANSWER_SCHEMA_TEXT.to_string()];
    for k in 0..PANEL_SIZE {
        let t = generate_tournament(stream.next_u64(), 4 + k % 3, k % 2 == 0)?;
        samples.push(render(&RenderPlan::Tournament(t), Disguise::Condorcet, stream.next_u64())?.text);
    }
    Ok(ThymusGate::new(samples))
}

pub struct WarmLearner {
    formulary: BenchFormulary,
    panel: ThymusGate,
    rule_sha256: String,
    tests: BTreeMap<String, TestSpec>,
    frozen: BTreeMap<String, Vec<OperandText>>,
    /// Source disguise of each admitted operand, for a declared transport.
    sources: BTreeMap<String, Disguise>,
}

impl WarmLearner {
    pub fn new(manifest: &Manifest, formulary: BenchFormulary) -> Result<Self, BenchError> {
        Ok(Self {
            formulary,
            panel: self_panel(manifest)?,
            rule_sha256: manifest.admission_rule_sha256.clone(),
            tests: manifest.spec.tests.clone(),
            frozen: BTreeMap::new(),
            sources: BTreeMap::new(),
        })
    }

    pub fn formulary(&self) -> &BenchFormulary {
        &self.formulary
    }

    fn learn_one(
        &mut self,
        ledger: &mut BenchLedger,
        instance: &PublicInstance,
        key: &KeyLine,
        g: &GradedTriple,
    ) -> Result<(), BenchError> {
        let epoch = ledger.len();
        let Some(mut item) = mine(instance, key, &g.outcome, g.grade, g.extraction.as_ref(), &g.grade_record_sha256, epoch)
        else {
            return Ok(());
        };
        ledger.append(
            LedgerKind::Candidate,
            json!({"item": serde_json::to_value(&item).map_err(ser)?, "authority_effect": "None"}),
        )?;
        let verdict = self.panel.screen(&mut item.spec);
        ledger.append(
            LedgerKind::Screen,
            json!({"anti_skill_id": item.spec.id, "verdict": serde_json::to_value(&verdict).map_err(ser)?, "authority_effect": "None"}),
        )?;
        if !matches!(verdict, ThymusVerdict::Survived { .. }) {
            return Ok(());
        }
        item.reproduced = reproduce_twice(instance, key, &g.outcome, g.grade);
        let admitted = self.formulary.admit_rule_a(&item, Some(&self.rule_sha256), ADMISSION_ISSUER, epoch);
        let record = match &admitted {
            Ok(receipt) => ledger.append(
                LedgerKind::Admission,
                json!({"admitted": true, "operand": item.operand, "receipt": serde_json::to_value(receipt).map_err(ser)?,
                       "reproduced": item.reproduced, "rule_sha256": self.rule_sha256, "authority_effect": "None"}),
            )?,
            Err(e) => ledger.append(
                LedgerKind::Admission,
                json!({"admitted": false, "operand_id": item.operand.id, "refusal": e.code(), "reproduced": item.reproduced,
                       "rule_sha256": self.rule_sha256, "authority_effect": "None"}),
            )?,
        };
        if admitted.is_ok() {
            self.sources.insert(item.operand.id.clone(), instance.disguise);
            let record_sha = record.record_sha256.clone();
            let before_text = extract_prompt(instance, &[]);
            let after_text = extract_prompt(instance, std::slice::from_ref(&item.operand));
            let root = PromptNode {
                prompt_digest: text_digest(&before_text),
                relation: "root".into(),
                shape: Some(Shape::from_text(&before_text)),
                parent_id: None,
                reader_digest: None,
                domain_labels: Vec::new(),
            };
            let root_id = root.node_id().map_err(|r| BenchError::new("PROMPT_NODE_INVALID", format!("{r:?}")))?;
            let child = PromptNode {
                prompt_digest: text_digest(&after_text),
                relation: "repaired_from".into(),
                shape: Some(Shape::from_text(&after_text)),
                parent_id: Some(root_id.clone()),
                reader_digest: None,
                domain_labels: Vec::new(),
            };
            let child_id = child.node_id().map_err(|r| BenchError::new("PROMPT_NODE_INVALID", format!("{r:?}")))?;
            let step = RepairStep {
                input_node_id: root_id,
                output_node_id: child_id,
                ddc_letter: Some("C".into()),
                residual_before: None,
                residual_after: None,
                call_ids: Vec::new(),
                fitness: Fitness {
                    cost_microusd: json!(g.outcome.cost_microusd),
                    input_tokens: json!(g.outcome.input_tokens),
                    output_tokens: json!(g.outcome.output_tokens),
                    checker_verdict: g.grade.as_str().into(),
                    checker_id: Some(CHECKER_ID.into()),
                    obstruction_removed: None,
                },
                operad_op: None,
                evidence: vec![format!("sha256:{record_sha}")],
            };
            ledger.append(
                LedgerKind::PromptFamilyStep,
                json!({"nodes": [root, child], "step": step, "authority_effect": "None"}),
            )?;
        }
        Ok(())
    }
}

fn ser(e: serde_json::Error) -> BenchError {
    BenchError::new("SERIALIZE_FAILED", e.to_string())
}

impl RunHooks for WarmLearner {
    fn operands(&mut self, test: &str, arm: Arm, instance: &PublicInstance) -> Vec<OperandText> {
        if arm != Arm::WWarm {
            return Vec::new();
        }
        let Some(spec) = self.tests.get(test) else { return Vec::new() };
        if spec.accumulate {
            return self.formulary.select_operands(&instance.text, MAX_OPERANDS, MAX_OPERAND_TOKENS);
        }
        let Some(frozen) = spec.frozen_from.as_ref().and_then(|src| self.frozen.get(src)) else { return Vec::new() };
        if spec.transport.as_deref() == Some(RELATION_ROLES) {
            let moved: Vec<OperandText> = frozen
                .iter()
                .filter_map(|op| transport(op, *self.sources.get(&op.id)?, instance.disguise))
                .collect();
            return select_from(&moved, &instance.text, MAX_OPERANDS, MAX_OPERAND_TOKENS);
        }
        select_from(frozen, &instance.text, MAX_OPERANDS, MAX_OPERAND_TOKENS)
    }

    fn after_instance(
        &mut self,
        ledger: &mut BenchLedger,
        test: &str,
        instance: &PublicInstance,
        key: &KeyLine,
        graded: &[GradedTriple],
    ) -> Result<(), BenchError> {
        if !self.tests.get(test).is_some_and(|t| t.accumulate) {
            return Ok(());
        }
        for g in graded.iter().filter(|g| g.outcome.arm == Arm::WWarm) {
            self.learn_one(ledger, instance, key, g)?;
        }
        Ok(())
    }

    fn test_end(&mut self, test: &str) {
        if self.tests.get(test).is_some_and(|t| t.accumulate) {
            self.frozen.insert(test.to_string(), self.formulary.admitted().to_vec());
        }
    }
}
