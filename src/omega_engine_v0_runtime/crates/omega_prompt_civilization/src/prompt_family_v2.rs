//! Prompt node v2: a v1 node plus a birth id, for siblings born at once (the
//! parts of one composite prompt). AuthorityEffect: None.
//!
//! Versioned addition: a v2 node with no birth id has exactly its v1 digest,
//! and the v1 wire still refuses a `birth_id` field.
use crate::prompt_family::{canonical_digest, is_sha256_ref, PromptNode, Refusal};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub const PROMPT_NODE_V2_SCHEMA: &str = "omega.prompt-node.v2";

fn refuse(code: &str, message: &str) -> Refusal {
    Refusal {
        code: code.into(),
        message: message.into(),
        locus: "omega_prompt_civilization.prompt_family_v2".into(),
        details: BTreeMap::new(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PromptNodeV2 {
    pub schema: String,
    pub v1: PromptNode,
    pub birth_id: Option<String>,
    pub generation: u64,
}

impl PromptNodeV2 {
    pub fn from_v1(v1: PromptNode) -> Self {
        Self { schema: PROMPT_NODE_V2_SCHEMA.into(), v1, birth_id: None, generation: 0 }
    }

    pub fn node_id(&self) -> Result<String, Refusal> {
        if self.schema != PROMPT_NODE_V2_SCHEMA {
            return Err(refuse("PROMPT_NODE_V2_INVALID", "schema must be omega.prompt-node.v2"));
        }
        match &self.birth_id {
            None => self.v1.node_id(),
            Some(birth) => canonical_digest(&json!(["v2", self.v1.node_id()?, birth, self.generation])),
        }
    }
}

/// Children born at once from one parent: relation `contains`, the parent's
/// node id, one shared birth id, and the parent's generation.
pub fn birth_children(
    parent: &PromptNodeV2,
    child_prompt_digests: &[String],
    birth_id: &str,
) -> Result<Vec<PromptNodeV2>, Refusal> {
    if child_prompt_digests.is_empty() {
        return Err(refuse("PROMPT_NODE_V2_INVALID", "a birth needs at least one child"));
    }
    if birth_id.trim().is_empty() {
        return Err(refuse("PROMPT_NODE_V2_INVALID", "birth id is required"));
    }
    let mut seen = BTreeSet::new();
    for d in child_prompt_digests {
        if !is_sha256_ref(d) {
            return Err(refuse("PROMPT_NODE_V2_INVALID", "child prompt digest must be sha256:<64 hex>"));
        }
        if !seen.insert(d) {
            return Err(refuse("PROMPT_NODE_V2_INVALID", "duplicate child prompt digest"));
        }
    }
    let parent_id = parent.node_id()?;
    Ok(child_prompt_digests
        .iter()
        .map(|d| PromptNodeV2 {
            schema: PROMPT_NODE_V2_SCHEMA.into(),
            v1: PromptNode {
                prompt_digest: d.clone(),
                relation: "contains".into(),
                shape: None,
                parent_id: Some(parent_id.clone()),
                reader_digest: parent.v1.reader_digest.clone(),
                domain_labels: Vec::new(),
            },
            birth_id: Some(birth_id.to_string()),
            generation: parent.generation,
        })
        .collect())
}
