//! Hella works the front room. She does not judge the idea.

use crate::prompt_geometry::{self, PromptGeometry};

#[derive(Clone, Debug)]
pub struct Handoff {
    pub prompt: String,
    pub geometry: PromptGeometry,
    pub injection: String,
    pub judges_the_idea: bool,
}

pub fn receive(prompt: &str) -> Handoff {
    Handoff {
        geometry: prompt_geometry::perceive(prompt),
        injection: prompt_geometry::rs_out_prompt(prompt),
        prompt: prompt.to_string(),
        judges_the_idea: false,
    }
}
