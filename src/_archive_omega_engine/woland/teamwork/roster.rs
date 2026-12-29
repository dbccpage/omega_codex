//! The closed 22-role teamwork roster and its schedule.
//!
//! The order, stages, and schedule rules are the ones in
//! `omega_engine_woland/use_cases/teamwork/brief.py` and `teamwork_schedule.py`.
//! Members come from `wolands_retinue.yaml`. Each role's prompt is the existing
//! sketch under `wolands_retinue/`. A plan with no schedule is the full retinue:
//! every role, always on, chain view. Hella stays deterministic and does not
//! call a model. AuthorityEffect is None. This is retinue-plan v1: an operad
//! operation binding is a v2 field and is not invented here. `wiring` attaches
//! the operad, antibody, prompt, stage, and mode records that already exist.
use crate::stage::ports::Refusal;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub const SCHEMA_PLAN: &str = "omega.woland.retinue-plan.v1";
pub const SCHEMA_SCHEDULE: &str = "omega.woland.retinue-schedule.v1";
pub const AUTHORITY_EFFECT: &str = "None";

/// `brief.py` `RETINUE_ROLE_ORDER`.
pub const ROLE_ORDER: [&str; 22] = [
    "hella",
    "azazello",
    "natasha",
    "yaroslava",
    "begemot",
    "jeremy",
    "koroviev",
    "annushka",
    "polina",
    "bengalsky",
    "stravinsky",
    "liudmila",
    "levy_matvei",
    "aphranius",
    "pontius_pilate",
    "mark_ratslayer",
    "yeshua",
    "margarita",
    "abadonna",
    "master",
    "woland",
    "bezdomny",
];

/// Seats a schedule cannot switch off or blind.
pub const REQUIRED_SEATS: [&str; 6] = [
    "hella", "azazello", "jeremy", "koroviev", "woland", "bezdomny",
];

const GOVERNED_YAML: &str = include_str!(
    "../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml"
);
const LOCUS: &str = "woland.teamwork.roster";

fn refuse(code: &str, message: impl Into<String>) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.into();
    refusal
}

fn sketch_bytes(role: &str) -> Option<&'static [u8]> {
    Some(match role {
        "abadonna" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/abadonna.md"),
        "annushka" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/annushka.md"),
        "aphranius" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/aphranius.md"),
        "azazello" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/azazello.md"),
        "begemot" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/begemot.md"),
        "bengalsky" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/bengalsky.md"),
        "bezdomny" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/bezdomny.md"),
        "hella" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/hella.md"),
        "jeremy" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/jeremy.md"),
        "koroviev" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/koroviev.md"),
        "levy_matvei" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/levy_matvei.md"),
        "liudmila" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/liudmila.md"),
        "margarita" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/margarita.md"),
        "mark_ratslayer" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/mark_ratslayer.md"),
        "master" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/master.md"),
        "natasha" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/natasha.md"),
        "polina" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/polina.md"),
        "pontius_pilate" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/pontius_pilate.md"),
        "stravinsky" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/stravinsky.md"),
        "woland" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/woland.md"),
        "yaroslava" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/yaroslava.md"),
        "yeshua" => include_bytes!("../../../../omega_engine_woland/the_master_and_margarita/wolands_retinue/yeshua.md"),
        _ => return None,
    })
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn stage(index: usize) -> (&'static str, &'static str) {
    if index < 5 {
        ("intake", "review")
    } else if index == 5 {
        ("build", "build")
    } else if index == 21 {
        ("learning", "learn")
    } else {
        ("review", "review")
    }
}

fn role_id_of_sketch(sketch: &str) -> Result<&str, Refusal> {
    let Some(role) = sketch
        .strip_prefix("wolands_retinue/")
        .and_then(|rest| rest.strip_suffix(".md"))
    else {
        return Err(refuse("RETINUE_SKETCH_INVALID", sketch));
    };
    if role.is_empty() || role.contains('/') {
        return Err(refuse("RETINUE_SKETCH_INVALID", sketch));
    }
    Ok(role)
}

fn text_field<'a>(member: &'a Value, key: &str, role: &str) -> Result<&'a str, Refusal> {
    match member.get(key).and_then(Value::as_str) {
        Some(text) if !text.trim().is_empty() => Ok(text),
        _ => Err(refuse(
            "RETINUE_MEMBER_INVALID",
            format!("{role} is missing {key}"),
        )),
    }
}

fn string_list(member: &Value, key: &str, role: &str) -> Result<Vec<String>, Refusal> {
    let Some(items) = member.get(key).and_then(Value::as_array) else {
        return Err(refuse(
            "RETINUE_MEMBER_INVALID",
            format!("{role} is missing {key}"),
        ));
    };
    if items.is_empty() {
        return Err(refuse(
            "RETINUE_MEMBER_INVALID",
            format!("{role}.{key} is empty"),
        ));
    }
    items
        .iter()
        .map(|item| {
            item.as_str()
                .filter(|text| !text.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| refuse("RETINUE_MEMBER_INVALID", format!("{role}.{key}")))
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetinueStep {
    pub role_id: String,
    pub name: String,
    pub role: String,
    pub cognitive_operator: String,
    pub pipeline_acts: Vec<String>,
    pub model_tiers: Vec<String>,
    pub default_tier: String,
    pub phase: String,
    pub kind: String,
    pub communication: String,
    pub sketch: String,
    pub sketch_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatPolicy {
    pub role_id: String,
    pub activation: String,
    pub view: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetinueSchedule {
    pub schema_version: String,
    pub name: String,
    pub seats: Vec<SeatPolicy>,
    pub quorum_clean_reviews: u32,
    pub repair_cohort: String,
    pub authority_effect: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetinuePlan {
    pub schema_version: String,
    pub source_sha256: String,
    pub source_version: String,
    pub steps: Vec<RetinueStep>,
    /// Absent means the full scene-by-scene retinue.
    pub schedule: Option<RetinueSchedule>,
    pub authority_effect: String,
}

fn activation_ok(text: &str) -> bool {
    matches!(text, "always" | "once" | "until_quorum" | "on_findings" | "off")
}

fn view_ok(text: &str) -> bool {
    matches!(text, "chain" | "blind")
}

fn name_ok(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_lowercase() && !first.is_ascii_digit() {
        return false;
    }
    let mut count = 1usize;
    for ch in chars {
        if count == 64 {
            return false;
        }
        if !(ch.is_ascii_lowercase() || ch.is_ascii_digit() || ch == '_' || ch == '-') {
            return false;
        }
        count += 1;
    }
    true
}

fn check_schedule(schedule: &RetinueSchedule) -> Result<(), Refusal> {
    if schedule.schema_version != SCHEMA_SCHEDULE {
        return Err(refuse("SCHEDULE_SPEC_INVALID", schedule.schema_version.clone()));
    }
    if schedule.authority_effect != AUTHORITY_EFFECT {
        return Err(refuse("AUTHORITY_EFFECT_REFUSED", schedule.authority_effect.clone()));
    }
    if !name_ok(&schedule.name) {
        return Err(refuse("SCHEDULE_SPEC_INVALID", schedule.name.clone()));
    }
    if !(1..=15).contains(&schedule.quorum_clean_reviews) {
        return Err(refuse(
            "SCHEDULE_SPEC_INVALID",
            schedule.quorum_clean_reviews.to_string(),
        ));
    }
    if schedule.repair_cohort != "full" && schedule.repair_cohort != "always_and_finders" {
        return Err(refuse("SCHEDULE_SPEC_INVALID", schedule.repair_cohort.clone()));
    }
    let roles: Vec<&str> = schedule.seats.iter().map(|seat| seat.role_id.as_str()).collect();
    if roles.len() != roles.iter().collect::<BTreeSet<_>>().len() {
        return Err(refuse("SCHEDULE_DUPLICATE_SEAT", ""));
    }
    if roles != ROLE_ORDER {
        return Err(refuse(
            "SCHEDULE_ROSTER_MISMATCH",
            "a schedule names every role in roster order",
        ));
    }
    for seat in &schedule.seats {
        if !activation_ok(&seat.activation) || !view_ok(&seat.view) {
            return Err(refuse("SCHEDULE_SEAT_INVALID", seat.role_id.clone()));
        }
        if REQUIRED_SEATS.contains(&seat.role_id.as_str())
            && (seat.activation != "always" || seat.view != "chain")
        {
            return Err(refuse(
                "SCHEDULE_REQUIRED_SEAT",
                format!("{} must stay always-on with chain view", seat.role_id),
            ));
        }
    }
    Ok(())
}

/// Every role, always on, chain view. This is what an absent schedule means.
pub fn full_schedule(name: &str) -> Result<RetinueSchedule, Refusal> {
    let schedule = RetinueSchedule {
        schema_version: SCHEMA_SCHEDULE.into(),
        name: name.into(),
        seats: ROLE_ORDER
            .iter()
            .map(|role| SeatPolicy {
                role_id: (*role).into(),
                activation: "always".into(),
                view: "chain".into(),
            })
            .collect(),
        quorum_clean_reviews: 3,
        repair_cohort: "full".into(),
        authority_effect: AUTHORITY_EFFECT.into(),
    };
    check_schedule(&schedule)?;
    Ok(schedule)
}

fn policy_override(value: &Value, role: &str) -> Result<(Option<String>, Option<String>), Refusal> {
    if let Some(activation) = value.as_str() {
        return Ok((Some(activation.to_owned()), None));
    }
    let Some(object) = value.as_object() else {
        return Err(refuse("SCHEDULE_SEAT_INVALID", role));
    };
    let allowed = ["activation", "view"];
    if object.keys().any(|key| !allowed.contains(&key.as_str())) {
        return Err(refuse("SCHEDULE_SEAT_INVALID", role));
    }
    let activation = match object.get("activation") {
        Some(value) => Some(
            value
                .as_str()
                .ok_or_else(|| refuse("SCHEDULE_SEAT_INVALID", role))?
                .to_owned(),
        ),
        None => None,
    };
    let view = match object.get("view") {
        Some(value) => Some(
            value
                .as_str()
                .ok_or_else(|| refuse("SCHEDULE_SEAT_INVALID", role))?
                .to_owned(),
        ),
        None => None,
    };
    Ok((activation, view))
}

/// Build a schedule from the same keys `compile_schedule` accepts in Python.
pub fn compile_schedule(name: &str, spec: &Value) -> Result<RetinueSchedule, Refusal> {
    let Some(object) = spec.as_object() else {
        return Err(refuse("SCHEDULE_SPEC_INVALID", name));
    };
    let allowed = [
        "description",
        "quorum_clean_reviews",
        "repair_cohort",
        "intake_activation",
        "review_activation",
        "review_view",
        "seats",
    ];
    if object.keys().any(|key| !allowed.contains(&key.as_str())) {
        return Err(refuse("SCHEDULE_SPEC_INVALID", name));
    }
    let quorum = match object.get("quorum_clean_reviews") {
        Some(Value::Number(number)) => number
            .as_u64()
            .and_then(|value| u32::try_from(value).ok())
            .ok_or_else(|| refuse("SCHEDULE_SPEC_INVALID", name))?,
        Some(_) => return Err(refuse("SCHEDULE_SPEC_INVALID", name)),
        None => 3,
    };
    let repair_cohort = match object.get("repair_cohort") {
        Some(value) => value
            .as_str()
            .ok_or_else(|| refuse("SCHEDULE_SPEC_INVALID", name))?
            .to_owned(),
        None => "full".into(),
    };
    let intake_activation = match object.get("intake_activation") {
        Some(value) => value
            .as_str()
            .ok_or_else(|| refuse("SCHEDULE_SPEC_INVALID", name))?,
        None => "always",
    };
    let review_activation = match object.get("review_activation") {
        Some(value) => value
            .as_str()
            .ok_or_else(|| refuse("SCHEDULE_SPEC_INVALID", name))?,
        None => "always",
    };
    let review_view = match object.get("review_view") {
        Some(value) => value
            .as_str()
            .ok_or_else(|| refuse("SCHEDULE_SPEC_INVALID", name))?,
        None => "chain",
    };
    let overrides = object.get("seats").cloned().unwrap_or_else(|| json!({}));
    let Some(overrides) = overrides.as_object() else {
        return Err(refuse("SCHEDULE_SEAT_UNKNOWN", name));
    };
    if overrides.keys().any(|role| !ROLE_ORDER.contains(&role.as_str())) {
        return Err(refuse("SCHEDULE_SEAT_UNKNOWN", name));
    }
    let intake: BTreeSet<&str> = ROLE_ORDER[..5].iter().copied().collect();
    let mut seats = Vec::with_capacity(ROLE_ORDER.len());
    for role in ROLE_ORDER {
        let (mut activation, mut view) = if REQUIRED_SEATS.contains(&role) {
            ("always".to_owned(), "chain".to_owned())
        } else if intake.contains(role) {
            (intake_activation.to_owned(), "chain".to_owned())
        } else {
            (review_activation.to_owned(), review_view.to_owned())
        };
        if let Some(override_value) = overrides.get(role) {
            let (activation_override, view_override) = policy_override(override_value, role)?;
            if let Some(value) = activation_override {
                activation = value;
            }
            if let Some(value) = view_override {
                view = value;
            }
        }
        seats.push(SeatPolicy {
            role_id: role.into(),
            activation,
            view,
        });
    }
    let schedule = RetinueSchedule {
        schema_version: SCHEMA_SCHEDULE.into(),
        name: name.into(),
        seats,
        quorum_clean_reviews: quorum,
        repair_cohort,
        authority_effect: AUTHORITY_EFFECT.into(),
    };
    check_schedule(&schedule)?;
    Ok(schedule)
}

/// None means the seat runs. A string is the skip reason.
pub fn seat_decision(
    schedule: &RetinueSchedule,
    role_id: &str,
    clean_streak: u32,
    cohort_has_findings: bool,
    repair_cohort: bool,
    prior_finders: &BTreeSet<String>,
) -> Result<Option<&'static str>, Refusal> {
    check_schedule(schedule)?;
    let Some(policy) = schedule.seats.iter().find(|seat| seat.role_id == role_id) else {
        return Err(refuse("SCHEDULE_SEAT_UNKNOWN", role_id));
    };
    if policy.activation == "always" {
        return Ok(None);
    }
    if policy.activation == "once" {
        return Ok(if repair_cohort && !prior_finders.contains(role_id) {
            Some("REPAIR_COHORT_SCOPE")
        } else {
            None
        });
    }
    if repair_cohort
        && schedule.repair_cohort == "always_and_finders"
        && !prior_finders.contains(role_id)
    {
        return Ok(Some("REPAIR_COHORT_SCOPE"));
    }
    if policy.activation == "off" {
        return Ok(Some("SCHEDULE_OFF"));
    }
    if policy.activation == "until_quorum" {
        return Ok(if clean_streak >= schedule.quorum_clean_reviews {
            Some("QUORUM_REACHED")
        } else {
            None
        });
    }
    Ok(if cohort_has_findings {
        None
    } else {
        Some("NO_COHORT_FINDINGS")
    })
}

fn compile_step(index: usize, role_id: &str, member: &Value) -> Result<RetinueStep, Refusal> {
    let (phase, kind) = stage(index);
    let model_tiers = string_list(member, "model_tiers", role_id)?;
    let default_tier = text_field(member, "default_tier", role_id)?.to_owned();
    if !model_tiers.iter().any(|tier| tier == &default_tier) {
        return Err(refuse("RETINUE_TIER_MISMATCH", role_id));
    }
    let communication = if role_id == "hella" {
        "deterministic"
    } else {
        "pfp"
    };
    if role_id == "hella" {
        if communication != "deterministic" || model_tiers != ["no_llm"] {
            return Err(refuse("HELLA_MUST_BE_DETERMINISTIC", role_id));
        }
    } else if communication != "pfp" || model_tiers.iter().any(|tier| tier == "no_llm") {
        return Err(refuse("RETINUE_PFP_REQUIRED", role_id));
    }
    let sketch = format!("wolands_retinue/{role_id}.md");
    let bytes = sketch_bytes(role_id).ok_or_else(|| refuse("RETINUE_SKETCH_INVALID", &sketch))?;
    if bytes.is_empty() {
        return Err(refuse("RETINUE_SKETCH_INVALID", &sketch));
    }
    Ok(RetinueStep {
        role_id: role_id.into(),
        name: text_field(member, "name", role_id)?.into(),
        role: text_field(member, "role", role_id)?.into(),
        cognitive_operator: text_field(member, "cognitive_operator", role_id)?.into(),
        pipeline_acts: string_list(member, "pipeline_acts", role_id)?,
        model_tiers,
        default_tier,
        phase: phase.into(),
        kind: kind.into(),
        communication: communication.into(),
        sketch,
        sketch_sha256: sha256_hex(bytes),
    })
}

/// Compile the governed YAML into the versioned 22-role plan.
/// `schedule` is absent: the run is the full retinue.
pub fn governed_plan() -> Result<RetinuePlan, Refusal> {
    let parsed: serde_yaml::Value =
        serde_yaml::from_str(GOVERNED_YAML).map_err(|error| refuse("RETINUE_YAML_INVALID", error.to_string()))?;
    let document = serde_json::to_value(parsed).map_err(|error| refuse("RETINUE_YAML_INVALID", error.to_string()))?;
    let ceiling = document.get("authority_effect_ceiling");
    let ceiling_is_none = ceiling.is_some_and(Value::is_null)
        || ceiling.and_then(Value::as_str) == Some("None");
    if !ceiling_is_none {
        return Err(refuse(
            "AUTHORITY_EFFECT_REFUSED",
            "authority_effect_ceiling must be None",
        ));
    }
    let source_version = document
        .get("version")
        .and_then(Value::as_str)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| refuse("RETINUE_YAML_INVALID", "version"))?
        .to_owned();
    let characters = document
        .get("characters")
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("RETINUE_YAML_INVALID", "characters"))?;
    let mut members: BTreeMap<String, &Value> = BTreeMap::new();
    for character in characters {
        let sketch = character
            .get("sketch")
            .and_then(Value::as_str)
            .ok_or_else(|| refuse("RETINUE_SKETCH_INVALID", ""))?;
        let role_id = role_id_of_sketch(sketch)?.to_owned();
        if members.insert(role_id.clone(), character).is_some() {
            return Err(refuse("RETINUE_DUPLICATE_ROLE", role_id));
        }
    }
    let found: BTreeSet<&str> = members.keys().map(String::as_str).collect();
    let required: BTreeSet<&str> = ROLE_ORDER.into_iter().collect();
    if found != required {
        return Err(refuse(
            "RETINUE_TOTALITY_REQUIRED",
            "governed roster must contain exactly 22 members",
        ));
    }
    let mut steps = Vec::with_capacity(ROLE_ORDER.len());
    for (index, role_id) in ROLE_ORDER.iter().enumerate() {
        steps.push(compile_step(index, role_id, members[*role_id])?);
    }
    Ok(RetinuePlan {
        schema_version: SCHEMA_PLAN.into(),
        source_sha256: sha256_hex(GOVERNED_YAML.as_bytes()),
        source_version,
        steps,
        schedule: None,
        authority_effect: AUTHORITY_EFFECT.into(),
    })
}

/// The schedule a plan actually runs. Absent means the full 22.
pub fn effective_schedule(plan: &RetinuePlan) -> Result<RetinueSchedule, Refusal> {
    match &plan.schedule {
        Some(schedule) => {
            check_schedule(schedule)?;
            Ok(schedule.clone())
        }
        None => full_schedule("full-retinue"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_governed_yaml_compiles_to_the_22_role_order() {
        let plan = governed_plan().unwrap();
        assert_eq!(plan.schema_version, SCHEMA_PLAN);
        assert_eq!(plan.authority_effect, "None");
        assert_eq!(plan.source_version, "0.6.0");
        assert_eq!(plan.source_sha256.len(), 64);
        assert!(plan.schedule.is_none());
        let roles: Vec<&str> = plan.steps.iter().map(|step| step.role_id.as_str()).collect();
        assert_eq!(roles, ROLE_ORDER);
        let hella = &plan.steps[0];
        assert_eq!(hella.communication, "deterministic");
        assert_eq!(hella.model_tiers, ["no_llm"]);
        assert_eq!(hella.phase, "intake");
        assert_eq!(plan.steps[5].role_id, "jeremy");
        assert_eq!((plan.steps[5].phase.as_str(), plan.steps[5].kind.as_str()), ("build", "build"));
        assert_eq!(plan.steps[21].role_id, "bezdomny");
        assert_eq!(
            (plan.steps[21].phase.as_str(), plan.steps[21].kind.as_str()),
            ("learning", "learn")
        );
        assert!(plan.steps.iter().all(|step| {
            step.sketch == format!("wolands_retinue/{}.md", step.role_id)
                && step.sketch_sha256.len() == 64
                && step.communication == if step.role_id == "hella" { "deterministic" } else { "pfp" }
        }));
        let ids: BTreeSet<&str> = plan.steps.iter().map(|step| step.role_id.as_str()).collect();
        for outsider in ["berlioz", "nikanor_bosoy", "aloisy_mogarych", "intern", "professor_verdict"] {
            assert!(!ids.contains(outsider), "{outsider}");
        }
    }

    #[test]
    fn no_schedule_is_the_full_retinue_and_a_short_roster_is_refused() {
        let plan = governed_plan().unwrap();
        let schedule = effective_schedule(&plan).unwrap();
        assert_eq!(schedule.authority_effect, "None");
        assert_eq!(schedule.seats.len(), 22);
        assert!(schedule.seats.iter().all(|seat| seat.activation == "always" && seat.view == "chain"));
        let mut dropped = schedule.clone();
        dropped.seats.pop();
        assert_eq!(check_schedule(&dropped).unwrap_err().code, "SCHEDULE_ROSTER_MISMATCH");
        let mut hella_off = schedule.clone();
        hella_off.seats[0].activation = "off".into();
        assert_eq!(check_schedule(&hella_off).unwrap_err().code, "SCHEDULE_REQUIRED_SEAT");
        let compiled = compile_schedule(
            "review-off",
            &json!({"review_activation": "off", "intake_activation": "once", "seats": {"annushka": "until_quorum"}}),
        )
        .unwrap();
        assert_eq!(compiled.seats.iter().find(|seat| seat.role_id == "hella").unwrap().activation, "always");
        assert_eq!(compiled.seats.iter().find(|seat| seat.role_id == "natasha").unwrap().activation, "once");
        assert_eq!(compiled.seats.iter().find(|seat| seat.role_id == "koroviev").unwrap().activation, "always");
        assert_eq!(compiled.seats.iter().find(|seat| seat.role_id == "annushka").unwrap().activation, "until_quorum");
        assert_eq!(compiled.seats.iter().find(|seat| seat.role_id == "polina").unwrap().activation, "off");
    }

    #[test]
    fn seat_decisions_match_the_schedule_rules() {
        let schedule = compile_schedule(
            "mixed",
            &json!({
                "quorum_clean_reviews": 3,
                "repair_cohort": "always_and_finders",
                "seats": {
                    "annushka": "until_quorum",
                    "polina": "on_findings",
                    "bengalsky": "off",
                    "stravinsky": "once"
                }
            }),
        )
        .unwrap();
        let none = BTreeSet::new();
        assert_eq!(seat_decision(&schedule, "hella", 9, false, true, &none).unwrap(), None);
        assert_eq!(
            seat_decision(&schedule, "annushka", 3, false, false, &none).unwrap(),
            Some("QUORUM_REACHED")
        );
        assert_eq!(seat_decision(&schedule, "annushka", 2, false, false, &none).unwrap(), None);
        assert_eq!(
            seat_decision(&schedule, "polina", 0, false, false, &none).unwrap(),
            Some("NO_COHORT_FINDINGS")
        );
        assert_eq!(seat_decision(&schedule, "polina", 0, true, false, &none).unwrap(), None);
        assert_eq!(
            seat_decision(&schedule, "bengalsky", 0, true, false, &none).unwrap(),
            Some("SCHEDULE_OFF")
        );
        assert_eq!(
            seat_decision(&schedule, "stravinsky", 0, true, true, &none).unwrap(),
            Some("REPAIR_COHORT_SCOPE")
        );
        let mut finders = BTreeSet::new();
        finders.insert("stravinsky".into());
        assert_eq!(seat_decision(&schedule, "stravinsky", 0, true, true, &finders).unwrap(), None);
        assert_eq!(
            seat_decision(&schedule, "not-a-seat", 0, false, false, &none)
                .unwrap_err()
                .code,
            "SCHEDULE_SEAT_UNKNOWN"
        );
    }
}
