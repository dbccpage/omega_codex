//! Skill listing budget: description cap and summed listing bytes. AuthorityEffect: None.
//!
//! Moved from `skill_compiler/skill_listing.py::listing_problems`. Python still
//! reads the SKILL.md frontmatter and runs the catalog check; this decides the
//! listing problems. A skill that is not model-invocable is exempt. Sizes are
//! UTF-8 byte counts, as Python measured them with `len(text.encode())`.

use serde::Deserialize;
use serde_json::{json, Value};

pub const DESCRIPTION_CAP_BYTES: usize = 120;
/// Ratchet set from the tree when the gate was added (30,507 B over 232 skills plus headroom).
pub const LISTING_BUDGET_BYTES: usize = 32_000;

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ListedSkill {
    pub name: String,
    pub description: String,
    pub model_invocable: bool,
}

impl ListedSkill {
    pub fn listing_bytes(&self) -> usize {
        self.name.len() + self.description.len()
    }
}

/// Python `str.isspace` for one character.
fn python_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// The problems Python reported, in its order: per skill, then the budget line.
pub fn listing_problems(skills: &[ListedSkill], budget: usize) -> Vec<String> {
    let listed: Vec<&ListedSkill> = skills.iter().filter(|s| s.model_invocable).collect();
    let mut problems = Vec::new();
    for skill in &listed {
        let size = skill.description.len();
        if skill.description.chars().all(python_space) {
            problems.push(format!("{}: empty description", skill.name));
        } else if skill.description.contains('\n') {
            problems.push(format!(
                "{}: description spans more than one line",
                skill.name
            ));
        } else if size > DESCRIPTION_CAP_BYTES {
            problems.push(format!(
                "{}: description is {size} B, cap {DESCRIPTION_CAP_BYTES} B",
                skill.name
            ));
        }
    }
    let total: usize = listed.iter().map(|s| s.listing_bytes()).sum();
    if total > budget {
        problems.push(format!(
            "listing is {total} B over {} skills, budget {budget} B",
            listed.len()
        ));
    }
    problems
}

/// Runtime entry: `{skills: [{name, description, model_invocable}], budget?}`.
pub fn check_request(payload: &Value) -> Result<Value, String> {
    let skills: Vec<ListedSkill> = serde_json::from_value(
        payload
            .get("skills")
            .cloned()
            .ok_or("SKILL_LISTING_REQUEST_INVALID: skills missing")?,
    )
    .map_err(|e| format!("SKILL_LISTING_REQUEST_INVALID: {e}"))?;
    let budget = match payload.get("budget") {
        None => LISTING_BUDGET_BYTES,
        Some(v) => v
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("SKILL_LISTING_REQUEST_INVALID: budget must be a non-negative integer")?,
    };
    let listed: Vec<&ListedSkill> = skills.iter().filter(|s| s.model_invocable).collect();
    Ok(json!({
        "problems": listing_problems(&skills, budget),
        "listed": listed.len(),
        "skills": skills.len(),
        "listing_bytes": listed.iter().map(|s| s.listing_bytes()).sum::<usize>(),
        "budget": budget,
        "description_cap_bytes": DESCRIPTION_CAP_BYTES,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn skill(name: &str, description: &str, model_invocable: bool) -> ListedSkill {
        ListedSkill {
            name: name.into(),
            description: description.into(),
            model_invocable,
        }
    }

    #[test]
    fn problems_in_python_order() {
        let skills = vec![
            skill("a", " ", true),
            skill("b", "x\ny", true),
            skill("c", &"z".repeat(121), true),
            skill("d", "", false),
            skill("e", "ok", true),
        ];
        assert_eq!(
            listing_problems(&skills, 10),
            vec![
                "a: empty description",
                "b: description spans more than one line",
                "c: description is 121 B, cap 120 B",
                "listing is 131 B over 4 skills, budget 10 B",
            ]
        );
        assert!(listing_problems(&skills[4..], LISTING_BUDGET_BYTES).is_empty());
    }

    #[test]
    fn bytes_not_chars() {
        let s = skill("n", &"\u{e9}".repeat(61), true);
        assert_eq!(
            listing_problems(&[s], LISTING_BUDGET_BYTES),
            vec!["n: description is 122 B, cap 120 B"]
        );
    }
}
