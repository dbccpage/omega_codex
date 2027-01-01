//! The workbench operator catalogue (`catalog/workbench_ops.v1.json`) and
//! resolution of requested operation ids. Strict parse: unknown fields are
//! refused. Only selected operations contribute text to a prepared prompt.
//! AuthorityEffect: None.

use crate::{refuse, GENERIC_FAMILY, OPS_SCHEMA, PROCUREMENT_FAMILY};
use omega_symbol_game_runtime::refusal::Refusal;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

pub const OPS_JSON: &str = include_str!("catalog/workbench_ops.v1.json");
pub const OP_ID_PREFIX: &str = "omega.pfp.workbench.op.";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkbenchOp {
    pub id: String,
    pub name: String,
    pub purpose: String,
    pub effect_text: String,
    pub prerequisites: Vec<String>,
    pub input_type: String,
    pub output_type: String,
    pub failure_modes: Vec<String>,
    pub checker_id: String,
    /// "host_checked" or "prompt_only".
    pub evidence_status: String,
    pub families: Vec<String>,
    /// Healthy-operation ids from the engine's prompt catalogue this one composes.
    pub composes: Vec<String>,
    pub system_clause: Option<String>,
    pub user_clause: String,
    pub source: String,
    pub status: String,
    pub authority_effect: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpsCatalog {
    pub schema_version: String,
    pub catalog_version: String,
    pub authority_effect: String,
    pub scope: String,
    pub operations: Vec<WorkbenchOp>,
}

/// A healthy operation of the engine's prompt catalogue, passed in as data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HealthyRef {
    pub id: String,
    pub name: String,
    pub proposal: String,
}

fn catalog_invalid(message: impl Into<String>) -> Refusal {
    refuse("CATALOG_INVALID", message)
}

impl OpsCatalog {
    pub fn parse(text: &str) -> Result<Self, Refusal> {
        let catalog: OpsCatalog = serde_json::from_str(text)
            .map_err(|e| catalog_invalid(format!("workbench ops catalogue: {e}")))?;
        if catalog.schema_version != OPS_SCHEMA {
            return Err(catalog_invalid(format!(
                "schema_version must be {OPS_SCHEMA}"
            )));
        }
        if catalog.authority_effect != "None" {
            return Err(catalog_invalid("authority_effect must be None"));
        }
        if catalog.operations.is_empty() {
            return Err(catalog_invalid("no operations"));
        }
        let mut seen: Vec<&str> = Vec::new();
        for op in &catalog.operations {
            let tail = op
                .id
                .strip_prefix(OP_ID_PREFIX)
                .and_then(|t| {
                    t.strip_suffix(".v1").or_else(|| {
                        if op.id == "omega.pfp.workbench.op.normalize_tiers.v2" {
                            t.strip_suffix(".v2")
                        } else {
                            None
                        }
                    })
                })
                .ok_or_else(|| catalog_invalid(format!("{} is not a workbench op id", op.id)))?;
            if tail != op.name || tail.is_empty() {
                return Err(catalog_invalid(format!(
                    "{} does not match its name",
                    op.id
                )));
            }
            if seen.contains(&op.id.as_str()) {
                return Err(catalog_invalid(format!("{} appears twice", op.id)));
            }
            seen.push(&op.id);
            if op.status != "PROPOSED" {
                return Err(catalog_invalid(format!("{} must be PROPOSED", op.id)));
            }
            if op.authority_effect != "None" {
                return Err(catalog_invalid(format!(
                    "{} authority_effect must be None",
                    op.id
                )));
            }
            if !matches!(op.evidence_status.as_str(), "host_checked" | "prompt_only") {
                return Err(catalog_invalid(format!(
                    "{} has an unknown evidence_status",
                    op.id
                )));
            }
            if op.families.is_empty()
                || op.families.iter().any(|f| {
                    f != GENERIC_FAMILY && f != PROCUREMENT_FAMILY && f != crate::tiered::FAMILY
                })
            {
                return Err(catalog_invalid(format!(
                    "{} names an unknown family",
                    op.id
                )));
            }
            if op.composes.iter().any(|c| !c.starts_with("HP_PROMPT_")) {
                return Err(catalog_invalid(format!("{} composes a non-HP id", op.id)));
            }
            let required = [
                &op.purpose,
                &op.effect_text,
                &op.input_type,
                &op.output_type,
                &op.checker_id,
                &op.user_clause,
                &op.source,
            ];
            if required.iter().any(|s| s.trim().is_empty())
                || op.prerequisites.is_empty()
                || op.failure_modes.is_empty()
                || op
                    .system_clause
                    .as_ref()
                    .is_some_and(|s| s.trim().is_empty())
            {
                return Err(catalog_invalid(format!(
                    "{} has an empty required field",
                    op.id
                )));
            }
        }
        Ok(catalog)
    }

    pub fn get(&self, id: &str) -> Option<&WorkbenchOp> {
        self.operations.iter().find(|o| o.id == id)
    }

    /// The default selection for a family: every op that lists it, catalogue order.
    pub fn defaults_for(&self, family: &str) -> Vec<&WorkbenchOp> {
        self.operations
            .iter()
            .filter(|o| o.families.iter().any(|f| f == family))
            .collect()
    }
}

pub fn ops_catalogue() -> Result<&'static OpsCatalog, Refusal> {
    static CELL: OnceLock<Result<OpsCatalog, Refusal>> = OnceLock::new();
    CELL.get_or_init(|| OpsCatalog::parse(OPS_JSON))
        .as_ref()
        .map_err(Clone::clone)
}

/// Requested ids split by kind. Anything not in either catalogue is refused.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ResolvedOps {
    pub workbench: Vec<String>,
    pub healthy: Vec<String>,
}

pub fn resolve_ids(
    ids: &[String],
    catalog: &OpsCatalog,
    healthy: &[HealthyRef],
) -> Result<ResolvedOps, Refusal> {
    let mut out = ResolvedOps::default();
    for id in ids {
        let dup = out.workbench.contains(id) || out.healthy.contains(id);
        if dup {
            continue;
        }
        if catalog.get(id).is_some() {
            out.workbench.push(id.clone());
        } else if healthy.iter().any(|h| &h.id == id) {
            out.healthy.push(id.clone());
        } else {
            return Err(refuse(
                "OP_UNKNOWN",
                format!(
                    "{} is not an operation this workbench can run; reference-only and unknown ids are never executed",
                    id.chars().take(120).collect::<String>()
                ),
            ));
        }
    }
    Ok(out)
}

/// The ops whose text enters the prompt: the explicit workbench ids, or the
/// family default. An explicit op that does not list the family is refused.
pub fn select_for_family<'a>(
    catalog: &'a OpsCatalog,
    family: &str,
    explicit: &[String],
) -> Result<Vec<&'a WorkbenchOp>, Refusal> {
    if explicit.is_empty() {
        return Ok(catalog.defaults_for(family));
    }
    let mut chosen: Vec<&WorkbenchOp> = Vec::new();
    for id in explicit {
        let op = catalog
            .get(id)
            .ok_or_else(|| refuse("OP_UNKNOWN", format!("{id} is not a workbench operation")))?;
        if !op.families.iter().any(|f| f == family) {
            return Err(refuse(
                "OP_NOT_APPLICABLE",
                format!("{} does not apply to the {family} family", op.id),
            ));
        }
        chosen.push(op);
    }
    // Catalogue order, so the prompt does not depend on request order.
    chosen.sort_by_key(|o| {
        catalog
            .operations
            .iter()
            .position(|c| c.id == o.id)
            .unwrap_or(usize::MAX)
    });
    Ok(chosen)
}
