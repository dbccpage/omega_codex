//! Attach existing operad, antibody, prompt, stage, and mode records to the
//! 22-role plan.
//!
//! The plan stays `omega.woland.retinue-plan.v1`. This module does not mint a
//! `woland.{role}` operation binding. `council::RetinueMode::Full` stays the
//! eight scene seats. The PFP controller `pfp-staged.0.3` seats only the
//! numbered stages that name a seat. The twenty Symbol Game modes name no
//! roster role and stay on the catalog. A record that names no roster role
//! stays unseated. Prompt-civilization, the prompt workbench, `pfp_immune`,
//! and `pfp_operads` have no role index, and this workspace has no
//! `operad_theory` member. AuthorityEffect is None. Nothing here calls a model.
use super::roster::{
    effective_schedule, governed_plan, AUTHORITY_EFFECT, ROLE_ORDER, SCHEMA_PLAN, RetinuePlan,
    RetinueStep,
};
use crate::council::{RetinueMode, CORE_SEATS};
use crate::primary_gates::known_gate_id;
use crate::specialization::{self, PortName};
use crate::stage::ports::Refusal;
use serde_json::Value;
use serde_yaml::Value as Yaml;
use sha2::{Digest, Sha256};

const LOCUS: &str = "woland.teamwork.wiring";
const OPERAD_SCHEMA: &str = "omega.woland.prompt-family-operads.v1";
const OPERAD_FAMILY: &str = "woland-teamwork-v4";
const GOVERNED_YAML: &str = include_str!(
    "../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml"
);
const OPERAD_REGISTRY: &str = include_str!(
    "../../../../omega_engine_operads/skill_operad/json/prompt_family_operads.json"
);
const COUNCIL_LAYOUT: &str = include_str!("../council_layout_v1.json");
const PFP_CONTROLLER: &str = include_str!(
    "../../../../omega_engine_pfp/infrastructure/yaml/stages/controller.yaml"
);
const PFP_MODE_CATALOG: &str = include_str!(
    "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_catalog.yaml"
);
const PFP_MODES_MANIFEST: &str = include_str!(
    "../../../../omega_engine_pfp/infrastructure/yaml/modes/modes_manifest.yaml"
);
const PFP_POLICY: &str = "SPK-001";
const PFP_STAGE_VERSION: &str = "pfp-staged.0.3";
const PFP_GOLDEN_SHA256: &str = "9dc28c250ede23de15480296de0650692dc7c0345a1e48ca3e04add431a15b6c";
const PFP_MANIFEST_VERSION: &str = "2.0.0";
const PFP_MODES_TITLE: &str = "The Twenty Canonical Modes of The Symbol Game (PFP)";
const STAGE_NAMES: [&str; 11] = [
    "admit",
    "ideation",
    "audit",
    "l2_extraction",
    "evaluation",
    "adversarial",
    "challenge_replay",
    "selection",
    "receipt",
    "hand_off",
    "evidence_plan",
];
/// `stages.py` `CLUSTER_MEMBERS`, in catalog order.
const MODE_CLUSTERS: [(&str, &[u8]); 5] = [
    ("Cluster I: Carrier & Representation", &[1, 2, 6, 15]),
    ("Cluster II: Internal Steering", &[3, 4, 5]),
    ("Cluster III: Group & Cochain Structure", &[7, 8, 12, 13]),
    ("Cluster IV: Dialectical & Adversarial", &[10, 11, 14, 16, 17, 20]),
    ("Cluster V: Foundational Mechanization", &[9, 18, 19]),
];
/// `modes_manifest.yaml` cluster titles. They are not the catalog cluster strings.
const MANIFEST_CLUSTERS: [(&str, &[u8]); 5] = [
    ("Carrier & Representation Modes", &[1, 2, 6, 15]),
    ("Internal & Attention Steering Modes", &[3, 4, 5]),
    ("Group & Cochain Structure Modes", &[7, 8, 12, 13]),
    ("Dialectical & Adversarial Modes", &[10, 11, 14, 16, 17, 20]),
    ("Foundational & Mechanized Proof Modes", &[9, 18, 19]),
];

fn refuse(code: &str, message: impl Into<String>) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.into();
    refusal
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// The catalogue digest is of the LF bytes. This checkout's autocrlf rewrite
/// stores CRLF, so a CRLF file is accepted only when its LF translation matches.
fn matches_catalogue(bytes: &[u8], expected: &str) -> bool {
    if sha256_hex(bytes) == expected {
        return true;
    }
    let mut lf = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'\r' && bytes.get(index + 1) == Some(&b'\n') {
            lf.push(b'\n');
            index += 2;
        } else {
            lf.push(bytes[index]);
            index += 1;
        }
    }
    sha256_hex(&lf) == expected
}

fn instruction_bytes(skill_id: &str) -> Option<&'static [u8]> {
    Some(match skill_id {
        "woland-fixture-transport-block-then-later-seat-blocked" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-fixture-transport-block-then-later-seat-blocked.md"
        ),
        "woland-native-gate-unavailable-then-native-gates-fail" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-native-gate-unavailable-then-native-gates-fail.md"
        ),
        "woland-provider-http-400-then-native-gates-fail" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-provider-http-400-then-native-gates-fail.md"
        ),
        "woland-input-coercion-antibody" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-input-coercion-antibody.md"
        ),
        "woland-parser-work-antibody" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-parser-work-antibody.md"
        ),
        "woland-stale-task-antibody" => include_bytes!(
            "../../../../omega_engine_operads/catalog/contracts/v1/instructions/woland-stale-task-antibody.md"
        ),
        _ => return None,
    })
}

fn prompt_bytes(path: &str) -> Option<&'static [u8]> {
    Some(match path {
        "omega_engine_operads/catalog/contracts/v1/prompts/typed_input_review.md" => {
            include_bytes!("../../../../omega_engine_operads/catalog/contracts/v1/prompts/typed_input_review.md")
        }
        "omega_engine_operads/catalog/contracts/v1/prompts/exact_parser_review.md" => {
            include_bytes!("../../../../omega_engine_operads/catalog/contracts/v1/prompts/exact_parser_review.md")
        }
        "omega_engine_operads/catalog/contracts/v1/prompts/current_task_guard_review.md" => {
            include_bytes!(
                "../../../../omega_engine_operads/catalog/contracts/v1/prompts/current_task_guard_review.md"
            )
        }
        _ => return None,
    })
}

fn lesson_text(skill_id: &str) -> Option<&'static str> {
    Some(match skill_id {
        "woland-input-coercion-antibody" => include_str!(
            "../../../../omega_engine_operads/catalog/contracts/v1/lessons/woland-input-coercion-antibody.json"
        ),
        "woland-parser-work-antibody" => include_str!(
            "../../../../omega_engine_operads/catalog/contracts/v1/lessons/woland-parser-work-antibody.json"
        ),
        "woland-stale-task-antibody" => include_str!(
            "../../../../omega_engine_operads/catalog/contracts/v1/lessons/woland-stale-task-antibody.json"
        ),
        _ => return None,
    })
}

const ANTIBODY_SKILLS: [&str; 3] = [
    "woland-input-coercion-antibody",
    "woland-parser-work-antibody",
    "woland-stale-task-antibody",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResponseProfile {
    pub profile: &'static str,
    /// Compact profiles have a wire name. `legacy-v1` is omitted on the old wire.
    pub wire_name: Option<&'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatPrompt {
    pub sketch: String,
    pub sketch_sha256: String,
    pub response_profiles: Vec<ResponseProfile>,
    /// Object keys the existing PFP answer uses for this kind. A build answer is a string.
    pub response_fields: Vec<&'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatOperad {
    pub skill_id: String,
    pub instruction_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntibodyRecord {
    pub skill_id: String,
    pub antibody_id: String,
    pub admission: String,
    pub prompt_uri: String,
    pub prompt_sha256: String,
    pub instruction_sha256: String,
    /// Empty when the lesson names no roster role.
    pub seats: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatStage {
    pub phase: String,
    pub kind: String,
    pub pipeline_acts: Vec<String>,
    pub primary_gate_id: &'static str,
    /// Council scene acts whose declared seats include this role. Empty outside the eight.
    pub council_acts: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatModes {
    pub communication: String,
    /// `core` and `full` from `RetinueMode`. Empty when the role is roster-only.
    pub council: Vec<&'static str>,
    pub activation: String,
    pub view: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwarmStage {
    pub stage_id: String,
    pub act: String,
    pub ports: Vec<&'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatWiring {
    pub role_id: String,
    pub prompt: SeatPrompt,
    pub operads: Vec<SeatOperad>,
    pub antibody_ids: Vec<String>,
    pub stage: SeatStage,
    pub modes: SeatModes,
    /// Numbered PFP pipeline stages whose controller names this role.
    pub pfp_stages: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RosterWiring {
    pub authority_effect: String,
    pub orchestrator_mode: String,
    pub plan_schema: String,
    pub swarm_stages: Vec<SwarmStage>,
    pub scene_seat_count: usize,
    /// Scene seats that are not roster roles. `seat_intern` is one of the eight.
    pub roster_absent_scene_seats: Vec<String>,
    pub antibodies: Vec<AntibodyRecord>,
    /// `omega_engine_pfp` controller `pfp-staged.0.3`. Stages that name no seat stay here.
    pub pfp_pipeline: PfpPipeline,
    /// The twenty Symbol Game modes. The catalog names no roster role.
    pub pfp_modes: PfpModeCatalog,
    pub seats: Vec<SeatWiring>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PfpPipelineStage {
    pub stage: u8,
    pub name: String,
    pub executor: String,
    pub requires: Vec<u8>,
    /// Controller seat id. Absent on host plumbing and on stage 11.
    pub seat: Option<String>,
    /// Roster role for `seat`.
    pub role_id: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PfpPipeline {
    pub policy_id: String,
    pub version: String,
    pub authority_effect: String,
    pub public_stage_count: usize,
    pub source_golden_sha256: String,
    pub stages: Vec<PfpPipelineStage>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PfpMode {
    pub mode_id: u8,
    pub name: String,
    pub cluster: String,
    pub contract_path: String,
    pub extra_specs: Vec<String>,
    /// Empty: `mode_catalog.yaml` has no seat field.
    pub seats: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PfpModeCatalog {
    pub authority_effect: String,
    pub manifest_version: String,
    pub title: String,
    pub modes: Vec<PfpMode>,
}

fn orchestrator_mode() -> Result<String, Refusal> {
    let parsed: serde_yaml::Value = serde_yaml::from_str(GOVERNED_YAML)
        .map_err(|error| refuse("RETINUE_YAML_INVALID", error.to_string()))?;
    let mode = parsed
        .get("orchestrator_mode")
        .and_then(serde_yaml::Value::as_str)
        .unwrap_or("");
    if mode != "NATIVE" {
        return Err(refuse(
            "RETINUE_ORCHESTRATOR_REQUIRED",
            "the default workflow must be NATIVE",
        ));
    }
    Ok(mode.to_owned())
}

fn roster_role(seat: &str) -> Result<Option<&'static str>, Refusal> {
    let Some(name) = seat.strip_prefix("seat_") else {
        return Err(refuse("COUNCIL_SEAT_UNBOUND", seat));
    };
    match name {
        "the_master" => Ok(Some("master")),
        "intern" => Ok(None),
        other => match ROLE_ORDER.iter().copied().find(|role| *role == other) {
            Some(role) => Ok(Some(role)),
            None => Err(refuse("COUNCIL_SEAT_UNBOUND", seat)),
        },
    }
}

struct CouncilIndex {
    scene_seat_count: usize,
    scene_seats: Vec<String>,
    absent: Vec<String>,
    core_roles: Vec<&'static str>,
    full_roles: Vec<&'static str>,
    acts: Vec<(&'static str, Vec<String>)>,
}

fn council_index() -> Result<CouncilIndex, Refusal> {
    let layout: Value = serde_json::from_str(COUNCIL_LAYOUT)
        .map_err(|error| refuse("COUNCIL_LAYOUT_INVALID", error.to_string()))?;
    let rows = layout
        .get("core_required")
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", "core_required"))?;
    if rows.len() != 8 {
        return Err(refuse(
            "COUNCIL_LAYOUT_INVALID",
            "the scene retinue is the eight seats",
        ));
    }
    let mut absent = Vec::new();
    let mut full_roles = Vec::new();
    let mut scene_ids = Vec::new();
    for row in rows {
        let seat = row
            .get(0)
            .and_then(Value::as_str)
            .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", "scene seat"))?;
        scene_ids.push(seat);
        match roster_role(seat)? {
            Some(role) => full_roles.push(role),
            None => absent.push(seat.to_owned()),
        }
    }
    let mut core_roles = Vec::new();
    for seat in CORE_SEATS {
        let role = roster_role(seat)?.ok_or_else(|| refuse("COUNCIL_SEAT_UNBOUND", seat))?;
        if !full_roles.contains(&role) {
            return Err(refuse("COUNCIL_SEAT_UNBOUND", seat));
        }
        core_roles.push(role);
    }
    if core_roles.len() != CORE_SEATS.len() || full_roles.len() != 7 || absent != ["seat_intern"] {
        return Err(refuse(
            "COUNCIL_LAYOUT_INVALID",
            "core is five roster roles and the eighth scene seat is intern",
        ));
    }
    let scenes = layout
        .get("act_scenes")
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", "act_scenes"))?;
    let mut acts: Vec<(&str, Vec<String>)> = ROLE_ORDER.iter().map(|role| (*role, Vec::new())).collect();
    for scene in scenes {
        let act_id = scene
            .get(0)
            .and_then(Value::as_str)
            .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", "act id"))?;
        let members = scene
            .get(2)
            .and_then(Value::as_array)
            .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", act_id))?;
        for member in members {
            let seat = member
                .as_str()
                .ok_or_else(|| refuse("COUNCIL_LAYOUT_INVALID", act_id))?;
            if !scene_ids.contains(&seat) {
                return Err(refuse("COUNCIL_SEAT_UNBOUND", seat));
            }
            if let Some(role) = roster_role(seat)? {
                acts.iter_mut()
                    .find(|(name, _)| *name == role)
                    .ok_or_else(|| refuse("COUNCIL_SEAT_UNBOUND", role))?
                    .1
                    .push(act_id.to_owned());
            }
        }
    }
    Ok(CouncilIndex {
        scene_seat_count: rows.len(),
        scene_seats: scene_ids.iter().map(|seat| (*seat).to_owned()).collect(),
        absent,
        core_roles,
        full_roles,
        acts,
    })
}

fn primary_gate(role: &str) -> Result<&'static str, Refusal> {
    let gate = match role {
        "hella" => "PFP-01-HELLA",
        "koroviev" => "PFP-02-KOROVIEV",
        "begemot" => "PFP-03-BEGEMOT",
        "azazello" => "PFP-04-AZAZELLO",
        "abadonna" => "PFP-05-ABADONNA",
        "margarita" => "PFP-06-MARGARITA",
        "master" => "PFP-07-THE-MASTER",
        "bezdomny" => "PFP-08-BEZDOMNY",
        "bengalsky" => "PFP-09-BENGALSKY",
        "annushka" => "PFP-10-ANNUSHKA",
        "stravinsky" => "PFP-11-STRAVINSKY",
        "pontius_pilate" => "PFP-12-PILATE",
        "woland" => "PFP-13-WOLAND",
        "natasha" => "PFP-14-NATASHA",
        "jeremy" => "PFP-15-JEREMY",
        "liudmila" => "PFP-16-LIUDMILA",
        "polina" => "PFP-17-POLINA",
        "yaroslava" => "PFP-18-YAROSLAVA",
        "levy_matvei" => "PFP-19-LEVY-MATVEI",
        "aphranius" => "PFP-20-APHRANIUS",
        "yeshua" => "PFP-21-YESHUA",
        "mark_ratslayer" => "PFP-22-RATSLAYER",
        _ => return Err(refuse("PRIMARY_GATE_UNBOUND", role)),
    };
    if !known_gate_id(gate) {
        return Err(refuse("PRIMARY_GATE_UNBOUND", gate));
    }
    Ok(gate)
}

fn response_of(step: &RetinueStep) -> Result<SeatPrompt, Refusal> {
    let (profiles, fields): (Vec<ResponseProfile>, &[&str]) = if step.communication == "deterministic" {
        if step.role_id != "hella" {
            return Err(refuse("HELLA_MUST_BE_DETERMINISTIC", &step.role_id));
        }
        (Vec::new(), &[][..])
    } else if step.communication == "pfp" {
        let fields: &[&str] = match step.kind.as_str() {
            "build" => &[],
            "review" => &["summary", "findings"],
            "learn" => &["summary", "findings", "lessons"],
            _ => return Err(refuse("RETINUE_STAGE_MISMATCH", &step.kind)),
        };
        (
            vec![
                ResponseProfile { profile: "legacy-v1", wire_name: None },
                ResponseProfile {
                    profile: "compact-v1",
                    wire_name: Some("omega.woland.role-prompt.compact.v1"),
                },
                ResponseProfile {
                    profile: "compact-v2",
                    wire_name: Some("omega.woland.role-prompt.compact.v2"),
                },
            ],
            fields,
        )
    } else {
        return Err(refuse("RETINUE_PFP_REQUIRED", &step.role_id));
    };
    Ok(SeatPrompt {
        sketch: step.sketch.clone(),
        sketch_sha256: step.sketch_sha256.clone(),
        response_profiles: profiles,
        response_fields: fields.to_vec(),
    })
}

fn string_list(value: &Value, code: &str) -> Result<Vec<String>, Refusal> {
    let items = value.as_array().ok_or_else(|| refuse(code, "expected a list"))?;
    items
        .iter()
        .map(|item| {
            item.as_str()
                .filter(|text| !text.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| refuse(code, "expected a non-empty string"))
        })
        .collect()
}

fn load_operads() -> Result<Vec<(SeatOperad, Vec<String>)>, Refusal> {
    let registry: Value = serde_json::from_str(OPERAD_REGISTRY)
        .map_err(|error| refuse("OPERAD_REGISTRY_SCHEMA_REFUSED", error.to_string()))?;
    if registry.get("schema_version").and_then(Value::as_str) != Some(OPERAD_SCHEMA) {
        return Err(refuse("OPERAD_REGISTRY_SCHEMA_REFUSED", OPERAD_SCHEMA));
    }
    if registry.get("authority_effect").and_then(Value::as_str) != Some(AUTHORITY_EFFECT) {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", "operad registry"));
    }
    let families = registry
        .get("families")
        .and_then(Value::as_object)
        .ok_or_else(|| refuse("OPERAD_REGISTRY_SCHEMA_REFUSED", "families"))?;
    if families.len() != 1 || !families.contains_key(OPERAD_FAMILY) {
        return Err(refuse("OPERAD_FAMILY_UNBOUND", "woland-teamwork-v4"));
    }
    let items = families
        .get(OPERAD_FAMILY)
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("OPERAD_FAMILY_UNBOUND", OPERAD_FAMILY))?;
    let mut attached = Vec::new();
    let mut seen = Vec::new();
    for item in items {
        let skill_id = item
            .get("skill_id")
            .and_then(Value::as_str)
            .ok_or_else(|| refuse("OPERAD_RECORD_ABSENT", "skill_id"))?;
        if seen.contains(&skill_id) {
            return Err(refuse("OPERAD_RECORD_ABSENT", skill_id));
        }
        seen.push(skill_id);
        let path = item
            .get("instruction_path")
            .and_then(Value::as_str)
            .unwrap_or("");
        if path != format!("omega_engine_operads/catalog/contracts/v1/instructions/{skill_id}.md") {
            return Err(refuse("OPERAD_RECORD_ABSENT", path));
        }
        let digest = item
            .get("instruction_sha256")
            .and_then(Value::as_str)
            .ok_or_else(|| refuse("OPERAD_DIGEST_MISMATCH", skill_id))?;
        let bytes = instruction_bytes(skill_id).ok_or_else(|| refuse("OPERAD_RECORD_ABSENT", skill_id))?;
        if !matches_catalogue(bytes, digest) {
            return Err(refuse("OPERAD_DIGEST_MISMATCH", skill_id));
        }
        let seats = string_list(
            item.get("seats").unwrap_or(&Value::Null),
            "OPERAD_SEAT_UNKNOWN",
        )?;
        if seats.is_empty() || seats.iter().any(|seat| !ROLE_ORDER.contains(&seat.as_str())) {
            return Err(refuse("OPERAD_SEAT_UNKNOWN", skill_id));
        }
        attached.push((
            SeatOperad {
                skill_id: skill_id.to_owned(),
                instruction_sha256: digest.to_owned(),
            },
            seats,
        ));
    }
    Ok(attached)
}

fn load_antibodies() -> Result<Vec<AntibodyRecord>, Refusal> {
    let mut records = Vec::new();
    for skill_id in ANTIBODY_SKILLS {
        let text = lesson_text(skill_id).ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?;
        let lesson: Value = serde_json::from_str(text)
            .map_err(|error| refuse("ANTIBODY_RECORD_ABSENT", error.to_string()))?;
        if lesson.get("skill_id").and_then(Value::as_str) != Some(skill_id) {
            return Err(refuse("ANTIBODY_RECORD_ABSENT", skill_id));
        }
        if lesson.get("kind").and_then(Value::as_str) != Some("antibody") {
            return Err(refuse("ANTIBODY_RECORD_ABSENT", skill_id));
        }
        if lesson.get("authority_effect").and_then(Value::as_str) != Some(AUTHORITY_EFFECT) {
            return Err(refuse("AUTHORITY_EFFECT_REFUSED", skill_id));
        }
        if lesson.get("admission").and_then(Value::as_str) != Some("Unadmitted")
            || lesson.get("pharmacy_status").and_then(Value::as_str) != Some("candidate")
        {
            return Err(refuse("ANTIBODY_ADMISSION_UNBOUND", skill_id));
        }
        let instruction = lesson
            .get("instruction")
            .ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?;
        let instruction_path = instruction.get("path").and_then(Value::as_str).unwrap_or("");
        let instruction_sha = instruction.get("sha256").and_then(Value::as_str).unwrap_or("");
        if instruction_path
            != format!("omega_engine_operads/catalog/contracts/v1/instructions/{skill_id}.md")
        {
            return Err(refuse("ANTIBODY_RECORD_ABSENT", instruction_path));
        }
        let bytes = instruction_bytes(skill_id).ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?;
        if !matches_catalogue(bytes, instruction_sha) {
            return Err(refuse("ANTIBODY_DIGEST_MISMATCH", skill_id));
        }
        let prompt = lesson
            .get("prompt")
            .ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?;
        let prompt_path = prompt.get("path").and_then(Value::as_str).unwrap_or("");
        let prompt_sha = prompt.get("sha256").and_then(Value::as_str).unwrap_or("");
        let prompt_bytes = prompt_bytes(prompt_path).ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", prompt_path))?;
        if !matches_catalogue(prompt_bytes, prompt_sha) {
            return Err(refuse("ANTIBODY_DIGEST_MISMATCH", prompt_path));
        }
        let seats = match lesson.get("seats") {
            None | Some(Value::Null) => Vec::new(),
            Some(items) => string_list(items, "ANTIBODY_SEAT_UNKNOWN")?,
        };
        if seats.iter().any(|seat| !ROLE_ORDER.contains(&seat.as_str())) {
            return Err(refuse("ANTIBODY_SEAT_UNKNOWN", skill_id));
        }
        records.push(AntibodyRecord {
            skill_id: skill_id.to_owned(),
            antibody_id: lesson
                .get("antibody_id")
                .and_then(Value::as_str)
                .ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?
                .to_owned(),
            admission: "Unadmitted".into(),
            prompt_uri: lesson
                .get("prompt_uri")
                .and_then(Value::as_str)
                .ok_or_else(|| refuse("ANTIBODY_RECORD_ABSENT", skill_id))?
                .to_owned(),
            prompt_sha256: prompt_sha.to_owned(),
            instruction_sha256: instruction_sha.to_owned(),
            seats,
        });
    }
    Ok(records)
}

fn port_name(port: PortName) -> &'static str {
    match port {
        PortName::WolandRuntime => "woland_runtime",
        PortName::NativeBout => "native_bout",
        PortName::SeatTransport => "seat_transport",
        PortName::SgtEmission => "sgt_emission",
        PortName::ImmuneAntibodies => "immune_antibodies",
        PortName::OeopLearning => "oeop_learning",
        PortName::OeopAntiSkill => "oeop_anti_skill",
        PortName::PromptGenealogy => "prompt_genealogy",
        PortName::CodaEvaluation => "coda_evaluation",
        PortName::LggrGluing => "lggr_gluing",
        PortName::EnvelopeStore => "envelope_store",
    }
}

fn swarm_stages() -> Result<Vec<SwarmStage>, Refusal> {
    let swarm = specialization::base();
    swarm.validate().map_err(|refusal| refuse(refusal.code.as_str(), refusal.message))?;
    if swarm.authority_effect != AUTHORITY_EFFECT {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", "swarm specialization"));
    }
    if swarm.stage_plan.len() != specialization::ACTS.len() {
        return Err(refuse("STAGE_PLAN_INVALID", "the base plan has seven acts"));
    }
    let mut stages = Vec::new();
    for (stage, act) in swarm.stage_plan.iter().zip(specialization::ACTS) {
        if stage.act != act {
            return Err(refuse("STAGE_PLAN_INVALID", &stage.stage_id));
        }
        stages.push(SwarmStage {
            stage_id: stage.stage_id.clone(),
            act: stage.act.clone(),
            ports: stage.ports.iter().copied().map(port_name).collect(),
        });
    }
    Ok(stages)
}

fn yaml_map<'a>(value: &'a Yaml, code: &str) -> Result<&'a serde_yaml::Mapping, Refusal> {
    value.as_mapping().ok_or_else(|| refuse(code, "expected a mapping"))
}

fn exact_keys(value: &Yaml, allowed: &[&str], code: &str) -> Result<(), Refusal> {
    let map = yaml_map(value, code)?;
    if map.len() != allowed.len() {
        return Err(refuse(code, "field set"));
    }
    for key in map.keys() {
        let name = key.as_str().ok_or_else(|| refuse(code, "key"))?;
        if !allowed.contains(&name) {
            return Err(refuse(code, name));
        }
    }
    Ok(())
}

fn yaml_string(value: &Yaml, key: &str) -> Result<String, Refusal> {
    value
        .get(key)
        .and_then(Yaml::as_str)
        .filter(|text| !text.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| refuse("PFP_RECORD_INVALID", key))
}

fn yaml_u8(value: &Yaml, key: &str) -> Result<u8, Refusal> {
    let number = value.get(key).and_then(Yaml::as_i64).ok_or_else(|| refuse("PFP_RECORD_INVALID", key))?;
    u8::try_from(number).map_err(|_| refuse("PFP_RECORD_INVALID", key))
}

fn yaml_u8_list(value: &Yaml, key: &str) -> Result<Vec<u8>, Refusal> {
    let items = value
        .get(key)
        .and_then(Yaml::as_sequence)
        .ok_or_else(|| refuse("PFP_RECORD_INVALID", key))?;
    items
        .iter()
        .map(|item| {
            let number = item.as_i64().ok_or_else(|| refuse("PFP_RECORD_INVALID", key))?;
            u8::try_from(number).map_err(|_| refuse("PFP_RECORD_INVALID", key))
        })
        .collect()
}

fn optional_string(value: &Yaml, key: &str) -> Result<Option<String>, Refusal> {
    match value.get(key) {
        None | Some(Yaml::Null) => Ok(None),
        Some(Yaml::String(text)) if !text.is_empty() => Ok(Some(text.clone())),
        Some(_) => Err(refuse("PFP_RECORD_INVALID", key)),
    }
}

fn expected_executor(stage: u8) -> &'static str {
    if matches!(stage, 1 | 5 | 7 | 8 | 9 | 10) {
        "host"
    } else {
        "model"
    }
}

/// `stages.py` `SEAT_BY_STAGE`. Stages outside this map name no seat.
fn expected_seat(stage: u8) -> Option<&'static str> {
    match stage {
        2 | 4 => Some("seat_begemot"),
        3 => Some("seat_koroviev"),
        5 => Some("seat_woland"),
        6 => Some("seat_margarita"),
        8 => Some("seat_the_master"),
        _ => None,
    }
}

fn requires_ok(stage: u8, requires: &[u8]) -> Result<(), Refusal> {
    let mut previous = 0u8;
    for item in requires {
        if *item <= previous || *item >= stage {
            return Err(refuse("PFP_STAGE_REQUIRES_INVALID", format!("stage {stage}")));
        }
        previous = *item;
    }
    if stage > 1 && requires.is_empty() {
        return Err(refuse("PFP_STAGE_REQUIRES_INVALID", format!("stage {stage}")));
    }
    const MINIMUM: [(u8, &[u8]); 7] = [
        (5, &[2, 4]),
        (6, &[4, 5]),
        (7, &[4, 5, 6]),
        (8, &[5, 7]),
        (9, &[1, 5, 7]),
        (10, &[9]),
        (11, &[9]),
    ];
    if let Some((_, minimum)) = MINIMUM.iter().find(|(number, _)| *number == stage) {
        if minimum.iter().any(|item| !requires.contains(item)) {
            return Err(refuse("PFP_STAGE_REQUIRES_INVALID", format!("stage {stage}")));
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct StageIdentity {
    stage: u8,
    name: String,
    executor: String,
    requires: Vec<u8>,
    seat: Option<String>,
}

fn read_identity(value: &Yaml) -> Result<StageIdentity, Refusal> {
    Ok(StageIdentity {
        stage: yaml_u8(value, "stage")?,
        name: yaml_string(value, "name")?,
        executor: yaml_string(value, "executor")?,
        requires: yaml_u8_list(value, "requires")?,
        seat: optional_string(value, "seat")?,
    })
}

fn stage_file(stage: u8) -> Option<&'static str> {
    Some(match stage {
        1 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_1_admit.yaml"),
        2 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_2_ideation.yaml"),
        3 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_3_audit.yaml"),
        4 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_4_l2_extraction.yaml"),
        5 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_5_evaluation.yaml"),
        6 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_6_adversarial.yaml"),
        7 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_7_challenge_replay.yaml"),
        8 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_8_selection.yaml"),
        9 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_9_receipt.yaml"),
        10 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_10_hand_off.yaml"),
        11 => include_str!("../../../../omega_engine_pfp/infrastructure/yaml/stages/stage_11_evidence_plan.yaml"),
        _ => return None,
    })
}

fn load_pfp_pipeline() -> Result<PfpPipeline, Refusal> {
    let controller: Yaml = serde_yaml::from_str(PFP_CONTROLLER)
        .map_err(|error| refuse("PFP_CONTROLLER_INVALID", error.to_string()))?;
    exact_keys(
        &controller,
        &[
            "policy_id",
            "version",
            "public_stage_count",
            "authority_effect",
            "system_prompt",
            "worked_example",
            "stages",
            "source_golden_sha256",
        ],
        "PFP_CONTROLLER_INVALID",
    )?;
    if yaml_string(&controller, "policy_id")? != PFP_POLICY {
        return Err(refuse("PFP_CONTROLLER_INVALID", PFP_POLICY));
    }
    if yaml_string(&controller, "version")? != PFP_STAGE_VERSION {
        return Err(refuse("PFP_CONTROLLER_INVALID", PFP_STAGE_VERSION));
    }
    if yaml_string(&controller, "authority_effect")? != AUTHORITY_EFFECT {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", "pfp controller"));
    }
    if yaml_string(&controller, "system_prompt")?.is_empty() || yaml_string(&controller, "worked_example")?.is_empty() {
        return Err(refuse("PFP_CONTROLLER_INVALID", "prompt"));
    }
    let golden = yaml_string(&controller, "source_golden_sha256")?;
    if golden != PFP_GOLDEN_SHA256 || golden.len() != 64 || !golden.chars().all(|item| item.is_ascii_hexdigit()) {
        return Err(refuse("PFP_CONTROLLER_INVALID", "source_golden_sha256"));
    }
    let rows = controller
        .get("stages")
        .and_then(Yaml::as_sequence)
        .ok_or_else(|| refuse("PFP_CONTROLLER_INVALID", "stages"))?;
    if yaml_u8(&controller, "public_stage_count")? != 11 || rows.len() != 11 {
        return Err(refuse("PFP_CONTROLLER_INVALID", "public_stage_count"));
    }
    let mut stages = Vec::with_capacity(11);
    for (index, row) in rows.iter().enumerate() {
        let map = yaml_map(row, "PFP_CONTROLLER_INVALID")?;
        for key in map.keys() {
            let name = key.as_str().ok_or_else(|| refuse("PFP_CONTROLLER_INVALID", "key"))?;
            if !["stage", "name", "executor", "requires", "seat"].contains(&name) {
                return Err(refuse("PFP_FIELD_FORBIDDEN", name));
            }
        }
        for required in ["stage", "name", "executor", "requires"] {
            if row.get(required).is_none() {
                return Err(refuse("PFP_CONTROLLER_INVALID", required));
            }
        }
        let identity = read_identity(row)?;
        let stage = u8::try_from(index + 1).map_err(|_| refuse("PFP_CONTROLLER_INVALID", "stage"))?;
        if identity.stage != stage {
            return Err(refuse("PFP_STAGE_IDENTITY_REFUSED", format!("stage {stage}")));
        }
        let expected_name = STAGE_NAMES[(stage - 1) as usize];
        if identity.name != expected_name
            || identity.executor != expected_executor(stage)
            || identity.seat.as_deref() != expected_seat(stage)
        {
            return Err(refuse("PFP_STAGE_IDENTITY_REFUSED", format!("stage {stage}")));
        }
        requires_ok(stage, &identity.requires)?;
        let file = stage_file(stage).ok_or_else(|| refuse("PFP_STAGE_FILE_ABSENT", format!("stage {stage}")))?;
        let parsed: Yaml = serde_yaml::from_str(file).map_err(|error| refuse("PFP_STAGE_FILE_INVALID", error.to_string()))?;
        let file_identity = read_identity(&parsed)?;
        if file_identity != identity {
            return Err(refuse("PFP_STAGE_FILE_MISMATCH", format!("stage {stage}")));
        }
        if yaml_string(&parsed, "version")? != PFP_STAGE_VERSION
            || yaml_string(&parsed, "derived_under_policy")? != PFP_POLICY
            || yaml_string(&parsed, "authority_effect")? != AUTHORITY_EFFECT
        {
            return Err(refuse("PFP_STAGE_FILE_MISMATCH", format!("stage {stage}")));
        }
        let role_id = match identity.seat.as_deref() {
            None => None,
            Some(seat) => Some(
                roster_role(seat)?
                    .ok_or_else(|| refuse("PFP_STAGE_SEAT_UNBOUND", seat))?
                    .to_owned(),
            ),
        };
        stages.push(PfpPipelineStage {
            stage,
            name: identity.name,
            executor: identity.executor,
            requires: identity.requires,
            seat: identity.seat,
            role_id,
        });
    }
    Ok(PfpPipeline {
        policy_id: PFP_POLICY.into(),
        version: PFP_STAGE_VERSION.into(),
        authority_effect: AUTHORITY_EFFECT.into(),
        public_stage_count: stages.len(),
        source_golden_sha256: golden,
        stages,
    })
}

fn mode_contract(path: &str) -> Option<&'static str> {
    Some(match path {
        "mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml"
        ),
        "mode_02_packets_and_sealed_envelopes/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_02_packets_and_sealed_envelopes/contract.yaml"
        ),
        "mode_03_attention_head_and_logit_steering/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_03_attention_head_and_logit_steering/contract.yaml"
        ),
        "mode_04_epistemic_antibody_injections/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_04_epistemic_antibody_injections/contract.yaml"
        ),
        "mode_05_skill_injection_and_operad_morphisms/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_05_skill_injection_and_operad_morphisms/contract.yaml"
        ),
        "mode_06_cot_scratchpad_boundary_probes/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_06_cot_scratchpad_boundary_probes/contract.yaml"
        ),
        "mode_07_sn_permutation_and_braid_equivariance/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_07_sn_permutation_and_braid_equivariance/contract.yaml"
        ),
        "mode_08_discrete_cochain_involutions/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_08_discrete_cochain_involutions/contract.yaml"
        ),
        "mode_09_lean4_proof_kernel_elaboration/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_09_lean4_proof_kernel_elaboration/contract.yaml"
        ),
        "mode_10_cemetery_dag_mining/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_10_cemetery_dag_mining/contract.yaml"
        ),
        "mode_11_woland_adversarial_tribunal/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_11_woland_adversarial_tribunal/contract.yaml"
        ),
        "mode_12_simplicial_triangulation_and_regge/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_12_simplicial_triangulation_and_regge/contract.yaml"
        ),
        "mode_13_normal_form_confluent_chase/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_13_normal_form_confluent_chase/contract.yaml"
        ),
        "mode_14_fail_closed_typed_refusal/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_14_fail_closed_typed_refusal/contract.yaml"
        ),
        "mode_15_interactive_tui_repl_board/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_15_interactive_tui_repl_board/contract.yaml"
        ),
        "mode_16_4e_cognitive_autopoiesis/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_16_4e_cognitive_autopoiesis/contract.yaml"
        ),
        "mode_17_polygraph_confluence_consensus/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_17_polygraph_confluence_consensus/contract.yaml"
        ),
        "mode_18_mub6_moduli_variety/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_18_mub6_moduli_variety/contract.yaml"
        ),
        "mode_19_genesis_first_cut_arb/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_19_genesis_first_cut_arb/contract.yaml"
        ),
        "mode_20_multi_agent_debate_oversight/contract.yaml" => include_str!(
            "../../../../omega_engine_pfp/infrastructure/yaml/modes/mode_20_multi_agent_debate_oversight/contract.yaml"
        ),
        _ => return None,
    })
}

fn contract_path_ok(mode_id: u8, path: &str) -> bool {
    let prefix = format!("mode_{mode_id:02}_");
    let Some(rest) = path.strip_prefix(&prefix) else {
        return false;
    };
    let Some(stem) = rest.strip_suffix("/contract.yaml") else {
        return false;
    };
    !stem.is_empty()
        && !stem.contains('/')
        && stem.chars().all(|item| item.is_ascii_lowercase() || item.is_ascii_digit() || item == '_')
}

fn cluster_members(name: &str) -> Option<&'static [u8]> {
    MODE_CLUSTERS.iter().find(|(cluster, _)| *cluster == name).map(|(_, members)| *members)
}

fn load_pfp_modes() -> Result<PfpModeCatalog, Refusal> {
    let catalog: Yaml = serde_yaml::from_str(PFP_MODE_CATALOG)
        .map_err(|error| refuse("PFP_MODE_CATALOG_INVALID", error.to_string()))?;
    exact_keys(&catalog, &["authority_effect", "entries"], "PFP_MODE_CATALOG_INVALID")?;
    if yaml_string(&catalog, "authority_effect")? != AUTHORITY_EFFECT {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", "pfp mode catalog"));
    }
    let entries = catalog
        .get("entries")
        .and_then(Yaml::as_sequence)
        .ok_or_else(|| refuse("PFP_MODE_CATALOG_INVALID", "entries"))?;
    let mut modes = Vec::with_capacity(entries.len());
    for entry in entries {
        exact_keys(
            entry,
            &["mode_id", "name", "cluster", "contract_path", "extra_specs"],
            "PFP_FIELD_FORBIDDEN",
        )
        .or_else(|_| exact_keys(entry, &["mode_id", "name", "cluster", "contract_path"], "PFP_FIELD_FORBIDDEN"))?;
        let mode_id = yaml_u8(entry, "mode_id")?;
        let name = yaml_string(entry, "name")?;
        let cluster = yaml_string(entry, "cluster")?;
        let contract_path = yaml_string(entry, "contract_path")?;
        let members = cluster_members(&cluster).ok_or_else(|| refuse("PFP_MODE_CLUSTER_UNKNOWN", &cluster))?;
        if !members.contains(&mode_id) || !contract_path_ok(mode_id, &contract_path) {
            return Err(refuse("PFP_MODE_CATALOG_INVALID", format!("mode {mode_id}")));
        }
        let extra_specs = if entry.get("extra_specs").is_some() {
            let specs = entry
                .get("extra_specs")
                .and_then(Yaml::as_sequence)
                .ok_or_else(|| refuse("PFP_MODE_CATALOG_INVALID", "extra_specs"))?;
            specs
                .iter()
                .map(|item| {
                    item.as_str()
                        .filter(|text| !text.is_empty())
                        .map(str::to_owned)
                        .ok_or_else(|| refuse("PFP_MODE_CATALOG_INVALID", "extra_specs"))
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        let contract = mode_contract(&contract_path).ok_or_else(|| refuse("PFP_MODE_CONTRACT_ABSENT", &contract_path))?;
        let header: Yaml = serde_yaml::from_str(contract)
            .map_err(|error| refuse("PFP_MODE_CONTRACT_INVALID", error.to_string()))?;
        if yaml_u8(&header, "mode_id")? != mode_id || yaml_string(&header, "cluster")? != cluster {
            return Err(refuse("PFP_MODE_CONTRACT_MISMATCH", format!("mode {mode_id}")));
        }
        if yaml_string(&header, "authority_effect")? != AUTHORITY_EFFECT || yaml_string(&header, "name")?.is_empty() {
            return Err(refuse("PFP_MODE_CONTRACT_INVALID", format!("mode {mode_id}")));
        }
        modes.push(PfpMode {
            mode_id,
            name,
            cluster,
            contract_path,
            extra_specs,
            seats: Vec::new(),
        });
    }
    let mut ids: Vec<u8> = modes.iter().map(|mode| mode.mode_id).collect();
    ids.sort_unstable();
    if ids != (1..=20).collect::<Vec<_>>() {
        return Err(refuse("PFP_MODE_CATALOG_INVALID", "mode ids 1..20"));
    }
    modes.sort_by_key(|mode| mode.mode_id);
    let manifest: Yaml = serde_yaml::from_str(PFP_MODES_MANIFEST)
        .map_err(|error| refuse("PFP_MODES_MANIFEST_INVALID", error.to_string()))?;
    if yaml_string(&manifest, "manifest_version")? != PFP_MANIFEST_VERSION {
        return Err(refuse("PFP_MODES_MANIFEST_INVALID", PFP_MANIFEST_VERSION));
    }
    if yaml_string(&manifest, "title")? != PFP_MODES_TITLE {
        return Err(refuse("PFP_MODES_MANIFEST_INVALID", PFP_MODES_TITLE));
    }
    let clusters = yaml_map(
        manifest.get("clusters").ok_or_else(|| refuse("PFP_MODES_MANIFEST_INVALID", "clusters"))?,
        "PFP_MODES_MANIFEST_INVALID",
    )?;
    if clusters.len() != MANIFEST_CLUSTERS.len() {
        return Err(refuse("PFP_MODE_CLUSTER_MISMATCH", "clusters"));
    }
    let mut seen = [false; MANIFEST_CLUSTERS.len()];
    for cluster in clusters.values() {
        let name = yaml_string(cluster, "name")?;
        let listed = yaml_u8_list(cluster, "modes")?;
        let index = MANIFEST_CLUSTERS
            .iter()
            .position(|(title, members)| *title == name && listed.as_slice() == *members)
            .ok_or_else(|| refuse("PFP_MODE_CLUSTER_MISMATCH", &name))?;
        if seen[index] {
            return Err(refuse("PFP_MODE_CLUSTER_MISMATCH", name));
        }
        seen[index] = true;
    }
    if seen.iter().any(|item| !*item) {
        return Err(refuse("PFP_MODE_CLUSTER_MISMATCH", "clusters"));
    }
    let refs = manifest
        .get("modes")
        .and_then(Yaml::as_sequence)
        .ok_or_else(|| refuse("PFP_MODES_MANIFEST_INVALID", "modes"))?;
    if refs.len() != modes.len() {
        return Err(refuse("PFP_MODES_MANIFEST_INVALID", "modes"));
    }
    for refer in refs {
        exact_keys(refer, &["id", "file", "name", "cluster"], "PFP_FIELD_FORBIDDEN")?;
        let mode_id = yaml_u8(refer, "id")?;
        let mode = modes
            .iter()
            .find(|item| item.mode_id == mode_id)
            .ok_or_else(|| refuse("PFP_MODES_MANIFEST_INVALID", format!("mode {mode_id}")))?;
        if yaml_string(refer, "file")? != mode.contract_path || yaml_string(refer, "cluster")? != mode.cluster {
            return Err(refuse("PFP_MODE_CONTRACT_MISMATCH", format!("mode {mode_id}")));
        }
        if yaml_string(refer, "name")?.is_empty() {
            return Err(refuse("PFP_MODES_MANIFEST_INVALID", format!("mode {mode_id}")));
        }
    }
    Ok(PfpModeCatalog {
        authority_effect: AUTHORITY_EFFECT.into(),
        manifest_version: PFP_MANIFEST_VERSION.into(),
        title: PFP_MODES_TITLE.into(),
        modes,
    })
}

/// Wire the governed plan to the records that already name its roles.
///
/// Operads come from the reviewed `woland-teamwork-v4` family. Antibody lessons
/// that name no seat stay on `antibodies` and off every seat. Response profiles
/// are the existing legacy and compact profiles; Hella, being deterministic,
/// has none. The seven-act swarm plan stays on the wiring, not on a seat. The
/// PFP pipeline seats only stages 2, 3, 4, 5, 6, and 8. The twenty modes stay
/// unseated.
pub fn wire(plan: &RetinuePlan) -> Result<RosterWiring, Refusal> {
    if plan.schema_version != SCHEMA_PLAN || plan.authority_effect != AUTHORITY_EFFECT {
        return Err(refuse("RETINUE_PLAN_REFUSED", &plan.schema_version));
    }
    let roles: Vec<&str> = plan.steps.iter().map(|step| step.role_id.as_str()).collect();
    if roles != ROLE_ORDER {
        return Err(refuse("RETINUE_TOTALITY_REQUIRED", "retain the versioned 22-role order"));
    }
    let schedule = effective_schedule(plan)?;
    if schedule.authority_effect != AUTHORITY_EFFECT {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", "schedule"));
    }
    let council = council_index()?;
    let operads = load_operads()?;
    let antibodies = load_antibodies()?;
    let pfp_pipeline = load_pfp_pipeline()?;
    let pfp_modes = load_pfp_modes()?;
    for stage in &pfp_pipeline.stages {
        if let Some(seat) = &stage.seat {
            if !council.scene_seats.iter().any(|scene| scene == seat) {
                return Err(refuse("PFP_STAGE_SEAT_UNBOUND", seat));
            }
        }
    }
    if pfp_modes.modes.iter().any(|mode| !mode.seats.is_empty()) {
        return Err(refuse("PFP_MODE_SEAT_UNDECLARED", "the mode catalog names no roster role"));
    }
    let mut seats = Vec::with_capacity(ROLE_ORDER.len());
    for step in &plan.steps {
        let policy = schedule
            .seats
            .iter()
            .find(|seat| seat.role_id == step.role_id)
            .ok_or_else(|| refuse("SCHEDULE_SEAT_UNKNOWN", &step.role_id))?;
        let mut council_modes = Vec::new();
        if council.core_roles.contains(&step.role_id.as_str()) {
            council_modes.push(RetinueMode::Core.as_str());
        }
        if council.full_roles.contains(&step.role_id.as_str()) {
            council_modes.push(RetinueMode::Full.as_str());
        }
        let council_acts = council
            .acts
            .iter()
            .find(|(role, _)| *role == step.role_id)
            .map(|(_, acts)| acts.clone())
            .unwrap_or_default();
        let seat_operads = operads
            .iter()
            .filter(|(_, named)| named.iter().any(|seat| seat == &step.role_id))
            .map(|(operad, _)| operad.clone())
            .collect();
        let antibody_ids = antibodies
            .iter()
            .filter(|record| record.seats.iter().any(|seat| seat == &step.role_id))
            .map(|record| record.antibody_id.clone())
            .collect();
        seats.push(SeatWiring {
            role_id: step.role_id.clone(),
            prompt: response_of(step)?,
            operads: seat_operads,
            antibody_ids,
            stage: SeatStage {
                phase: step.phase.clone(),
                kind: step.kind.clone(),
                pipeline_acts: step.pipeline_acts.clone(),
                primary_gate_id: primary_gate(&step.role_id)?,
                council_acts,
            },
            modes: SeatModes {
                communication: step.communication.clone(),
                council: council_modes,
                activation: policy.activation.clone(),
                view: policy.view.clone(),
            },
            pfp_stages: pfp_pipeline
                .stages
                .iter()
                .filter(|stage| stage.role_id.as_deref() == Some(step.role_id.as_str()))
                .map(|stage| stage.stage)
                .collect(),
        });
    }
    Ok(RosterWiring {
        authority_effect: AUTHORITY_EFFECT.into(),
        orchestrator_mode: orchestrator_mode()?,
        plan_schema: plan.schema_version.clone(),
        swarm_stages: swarm_stages()?,
        scene_seat_count: council.scene_seat_count,
        roster_absent_scene_seats: council.absent,
        antibodies,
        pfp_pipeline,
        pfp_modes,
        seats,
    })
}

/// The governed roster with its existing records attached.
pub fn governed_wiring() -> Result<RosterWiring, Refusal> {
    wire(&governed_plan()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seat<'a>(wiring: &'a RosterWiring, role: &str) -> &'a SeatWiring {
        wiring.seats.iter().find(|seat| seat.role_id == role).unwrap()
    }

    #[test]
    fn existing_records_attach_and_unnamed_seats_stay_empty() {
        let plan = governed_plan().unwrap();
        let wiring = wire(&plan).unwrap();
        assert_eq!(wiring.authority_effect, "None");
        assert_eq!(wiring.orchestrator_mode, "NATIVE");
        assert_eq!(wiring.plan_schema, SCHEMA_PLAN);
        assert_eq!(plan.schema_version, SCHEMA_PLAN);
        assert_eq!(wiring.seats.len(), 22);
        assert_eq!(wiring.scene_seat_count, 8);
        assert_eq!(wiring.roster_absent_scene_seats, ["seat_intern"]);

        let stage_ids: Vec<&str> = wiring.swarm_stages.iter().map(|stage| stage.stage_id.as_str()).collect();
        assert_eq!(
            stage_ids,
            [
                "intake",
                "retinue_debate",
                "carrier_measurement",
                "gauge_break",
                "gluing_audit",
                "compost",
                "terminal_gate",
            ]
        );
        assert_eq!(
            wiring.swarm_stages[0].ports,
            ["woland_runtime", "immune_antibodies"]
        );

        let hella = seat(&wiring, "hella");
        assert_eq!(hella.modes.communication, "deterministic");
        assert!(hella.prompt.response_profiles.is_empty());
        assert!(hella.prompt.response_fields.is_empty());
        assert_eq!(hella.prompt.sketch, "wolands_retinue/hella.md");
        assert_eq!(hella.prompt.sketch_sha256.len(), 64);
        assert_eq!(
            hella.operads.iter().map(|item| item.skill_id.as_str()).collect::<Vec<_>>(),
            [
                "woland-fixture-transport-block-then-later-seat-blocked",
                "woland-native-gate-unavailable-then-native-gates-fail",
            ]
        );
        assert_eq!(hella.stage.primary_gate_id, "PFP-01-HELLA");
        assert_eq!(hella.stage.phase, "intake");
        assert_eq!(hella.stage.council_acts, ["act1_perception"]);
        assert_eq!(hella.modes.council, ["full"]);
        assert_eq!(hella.modes.activation, "always");
        assert_eq!(hella.modes.view, "chain");
        assert!(hella.antibody_ids.is_empty());

        let azazello = seat(&wiring, "azazello");
        assert_eq!(
            azazello.operads.iter().map(|item| item.skill_id.as_str()).collect::<Vec<_>>(),
            ["woland-provider-http-400-then-native-gates-fail"]
        );
        let bezdomny = seat(&wiring, "bezdomny");
        assert_eq!(bezdomny.operads.len(), 3);
        assert_eq!(bezdomny.stage.primary_gate_id, "PFP-08-BEZDOMNY");
        assert_eq!((bezdomny.stage.phase.as_str(), bezdomny.stage.kind.as_str()), ("learning", "learn"));
        assert_eq!(bezdomny.prompt.response_fields, ["summary", "findings", "lessons"]);
        assert!(bezdomny.stage.council_acts.is_empty());
        assert!(bezdomny.modes.council.is_empty());

        let woland = seat(&wiring, "woland");
        assert_eq!(woland.operads.len(), 3);
        assert_eq!(woland.modes.council, ["core", "full"]);
        assert_eq!(woland.stage.council_acts, ["act3_epistemic_sieve"]);
        assert_eq!(woland.stage.primary_gate_id, "PFP-13-WOLAND");

        let jeremy = seat(&wiring, "jeremy");
        assert!(jeremy.operads.is_empty());
        assert!(jeremy.antibody_ids.is_empty());
        assert!(jeremy.modes.council.is_empty());
        assert!(jeremy.stage.council_acts.is_empty());
        assert_eq!(jeremy.stage.primary_gate_id, "PFP-15-JEREMY");
        assert_eq!(jeremy.stage.kind, "build");
        assert!(jeremy.prompt.response_fields.is_empty());
        assert_eq!(
            jeremy.prompt.response_profiles.iter().map(|item| item.profile).collect::<Vec<_>>(),
            ["legacy-v1", "compact-v1", "compact-v2"]
        );
        assert_eq!(
            jeremy.prompt.response_profiles[1].wire_name,
            Some("omega.woland.role-prompt.compact.v1")
        );
        assert_eq!(
            jeremy.prompt.response_profiles[2].wire_name,
            Some("omega.woland.role-prompt.compact.v2")
        );
        assert!(jeremy.prompt.response_profiles[0].wire_name.is_none());

        let koroviev = seat(&wiring, "koroviev");
        assert_eq!(koroviev.prompt.response_fields, ["summary", "findings"]);
        assert_eq!(koroviev.stage.council_acts, ["act2_retinue_debate"]);
        assert_eq!(koroviev.modes.council, ["core", "full"]);

        assert_eq!(seat(&wiring, "master").modes.council, ["core", "full"]);
        assert_eq!(seat(&wiring, "master").stage.council_acts, ["act5_terminal_verdict"]);
        assert_eq!(seat(&wiring, "abadonna").modes.council, ["full"]);
        assert_eq!(seat(&wiring, "abadonna").stage.council_acts, ["act7_crystallization"]);
        assert_eq!(seat(&wiring, "margarita").stage.council_acts, ["act4_sandbox"]);
        assert_eq!(seat(&wiring, "begemot").stage.council_acts, ["act2_retinue_debate"]);
        assert!(wiring.seats.iter().all(|item| !item.stage.council_acts.iter().any(|act| act == "act6_intern_report")));

        let with_operads = wiring.seats.iter().filter(|item| !item.operads.is_empty()).count();
        assert_eq!(with_operads, 4);
        assert!(wiring.seats.iter().all(|item| item.antibody_ids.is_empty()));
        assert_eq!(wiring.antibodies.len(), 3);
        assert!(wiring.antibodies.iter().all(|item| item.seats.is_empty() && item.admission == "Unadmitted"));
        assert_eq!(
            wiring.antibodies.iter().map(|item| item.antibody_id.as_str()).collect::<Vec<_>>(),
            [
                "ab_silent_input_schema_coercion",
                "ab_preconstruction_exact_parser_work",
                "ab_stale_task_rejection_transfer",
            ]
        );
        let gates: Vec<&str> = wiring.seats.iter().map(|item| item.stage.primary_gate_id).collect();
        assert_eq!(gates.len(), 22);
        assert!(gates.iter().all(|gate| known_gate_id(gate) && !gate.starts_with("PFP-EMP")));
        assert_eq!(seat(&wiring, "mark_ratslayer").stage.primary_gate_id, "PFP-22-RATSLAYER");

        let pipeline = &wiring.pfp_pipeline;
        assert_eq!(pipeline.policy_id, "SPK-001");
        assert_eq!(pipeline.version, "pfp-staged.0.3");
        assert_eq!(pipeline.authority_effect, "None");
        assert_eq!(pipeline.public_stage_count, 11);
        assert_eq!(
            pipeline.source_golden_sha256,
            "9dc28c250ede23de15480296de0650692dc7c0345a1e48ca3e04add431a15b6c"
        );
        assert_eq!(
            pipeline.stages.iter().map(|stage| stage.name.as_str()).collect::<Vec<_>>(),
            [
                "admit",
                "ideation",
                "audit",
                "l2_extraction",
                "evaluation",
                "adversarial",
                "challenge_replay",
                "selection",
                "receipt",
                "hand_off",
                "evidence_plan",
            ]
        );
        assert_eq!(
            pipeline
                .stages
                .iter()
                .filter(|stage| stage.executor == "host")
                .map(|stage| stage.stage)
                .collect::<Vec<_>>(),
            [1, 5, 7, 8, 9, 10]
        );
        assert_eq!(
            pipeline
                .stages
                .iter()
                .filter_map(|stage| stage.seat.as_deref().map(|seat| (stage.stage, seat)))
                .collect::<Vec<_>>(),
            [
                (2, "seat_begemot"),
                (3, "seat_koroviev"),
                (4, "seat_begemot"),
                (5, "seat_woland"),
                (6, "seat_margarita"),
                (8, "seat_the_master"),
            ]
        );
        assert_eq!(
            pipeline
                .stages
                .iter()
                .filter(|stage| stage.seat.is_none())
                .map(|stage| stage.stage)
                .collect::<Vec<_>>(),
            [1, 7, 9, 10, 11]
        );
        let required: std::collections::BTreeSet<u8> = pipeline.stages.iter().flat_map(|stage| stage.requires.iter().copied()).collect();
        assert_eq!((1..=11u8).filter(|stage| !required.contains(stage)).collect::<Vec<_>>(), [8, 10, 11]);
        assert_eq!(seat(&wiring, "begemot").pfp_stages, [2, 4]);
        assert_eq!(seat(&wiring, "koroviev").pfp_stages, [3]);
        assert_eq!(seat(&wiring, "woland").pfp_stages, [5]);
        assert_eq!(seat(&wiring, "margarita").pfp_stages, [6]);
        assert_eq!(seat(&wiring, "master").pfp_stages, [8]);
        assert!(seat(&wiring, "hella").pfp_stages.is_empty());
        assert!(seat(&wiring, "jeremy").pfp_stages.is_empty());
        assert_eq!(wiring.seats.iter().filter(|item| !item.pfp_stages.is_empty()).count(), 5);

        let modes = &wiring.pfp_modes;
        assert_eq!(modes.authority_effect, "None");
        assert_eq!(modes.manifest_version, "2.0.0");
        assert_eq!(modes.title, "The Twenty Canonical Modes of The Symbol Game (PFP)");
        assert_eq!(modes.modes.len(), 20);
        assert_eq!(modes.modes.iter().map(|mode| mode.mode_id).collect::<Vec<_>>(), (1..=20).collect::<Vec<_>>());
        assert!(modes.modes.iter().all(|mode| mode.seats.is_empty()));
        assert_eq!(modes.modes[0].name, "Hieroglyphics & Glyph Alphabets");
        assert_eq!(modes.modes[10].mode_id, 11);
        assert_eq!(modes.modes[10].name, "Woland Adversarial Tribunal");
        assert!(modes.modes[10].seats.is_empty());
    }
}
