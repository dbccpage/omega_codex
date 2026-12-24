//! Stage 2: The Entryway (Hella / Helel).
//!
//! Collects the admitted slip, computes honest `PromptGeometryV2`, parses/packs
//! optional `symbol_wire` packets (enforcing `MAX_LAYERS = 3` and lawful `Shell`
//! wrapping), tags prompt-side antibodies without judging the idea, and assembles
//! the Constructor prompt while enforcing zero `ANTIBODY_LEAK`.

use std::fmt;

use crate::app::barn::AdmittedSlip;
use crate::domain::prompt_geometry_v2::PromptGeometryV2;
use crate::domain::state::RoundState;
use crate::symbol_wire::{
    round_trip_residual, wrap_shell, AntibodyRegistry, Demand, Layered, Packet, Shell, MAX_LAYERS,
};
use crate::white_barn::{rs_out_prompt, PromptClass};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntrywayRefusal {
    AntibodyLeak { antibody_id: String },
}

impl EntrywayRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            EntrywayRefusal::AntibodyLeak { .. } => "ANTIBODY_LEAK",
        }
    }
}

impl fmt::Display for EntrywayRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EntrywayRefusal::AntibodyLeak { antibody_id } => {
                write!(
                    f,
                    "ANTIBODY_LEAK: constructor prompt contains {antibody_id} definition text"
                )
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct EntrywayHandoff {
    pub slip: AdmittedSlip,
    pub geometry: PromptGeometryV2,
    pub injection: String,
    pub packet: Option<Layered>,
    pub shell: Option<Shell>,
    pub round_trip_residual: Option<usize>,
    pub prompt_antibody_tags: Vec<String>,
    pub constructor_prompt: String,
    pub judges_the_idea: bool,
    pub authority_effect: Option<()>,
}

/// Stage 2 front-room handoff. Never judges the idea (`judges_the_idea = false`),
/// but refuses any antibody-definition leak into Begemot's constructor prompt.
pub fn receive_slip(
    slip: AdmittedSlip,
    state: &RoundState,
    demand: Option<&Demand>,
    antibodies: &AntibodyRegistry,
    base_constructor_prompt: &str,
    requested_layer: u8,
) -> Result<EntrywayHandoff, EntrywayRefusal> {
    let geometry = PromptGeometryV2::perceive_with_state(&slip.slip_text, Some(state), demand);
    let injection = rs_out_prompt(&slip.slip_text);

    // Optional Symbol Game wire parse + 3-layer policy (past layer 3 -> English Shell).
    let (packet, shell, residual) = match Packet::parse(&slip.slip_text) {
        Ok(pkt) => {
            let res = round_trip_residual(&pkt);
            let mut layered = Layered::new(pkt.clone());
            let mut wrapped_shell = None;
            let target = requested_layer.max(1);
            for _ in 1..target {
                match layered.clone().deepen(pkt.clone()) {
                    Ok(deeper) => layered = deeper,
                    Err(_) => {
                        wrapped_shell = Some(wrap_shell(
                            format!("English shell wrap past MAX_LAYERS={MAX_LAYERS}"),
                            layered.clone(),
                        ));
                        break;
                    }
                }
            }
            (Some(layered), wrapped_shell, Some(res))
        }
        Err(_) => (None, None, None),
    };

    // Non-blocking prompt-side antibody tags (Hella tags, never judges).
    let mut prompt_antibody_tags = Vec::new();
    if geometry.prompt_class == PromptClass::Hostile {
        prompt_antibody_tags.push("hostile_prompt".to_string());
    }
    if shell.is_some() {
        prompt_antibody_tags.push("layer_limit_shell_wrapped".to_string());
    }
    if let Some(matched) = antibodies.check(&slip.slip_text) {
        prompt_antibody_tags.push(format!("wire_antibody:{}", matched.name));
    }

    // Assemble Begemot's constructor prompt (operons + dead_ends + mutagens; NEVER antibodies).
    let mut ctor = String::new();
    if !base_constructor_prompt.trim().is_empty() {
        ctor.push_str(base_constructor_prompt.trim_end());
        ctor.push_str("\n\n");
    }
    ctor.push_str(&injection);
    ctor.push_str(&format!(
        "\n\n## Round {} prompt\n{}\n",
        state.round_id, state.prompt
    ));
    if !state.operons.is_empty() {
        ctor.push_str("## Operons already checked\n");
        for op in &state.operons {
            ctor.push_str(&format!("- {}: {}\n", op.id, op.text));
        }
    }
    if !state.dead_ends.is_empty() {
        ctor.push_str("## Dead ends (do not repeat)\n");
        for de in &state.dead_ends {
            ctor.push_str(&format!("- {}: {}\n", de.id, de.text));
        }
    }
    if !state.mutagens.is_empty() {
        let names: Vec<&str> = state.mutagens.iter().map(|m| m.as_str()).collect();
        ctor.push_str(&format!("## Active mutagens\n- {}\n", names.join(", ")));
    }

    // Hard anti-leak gate: constructor prompt must contain ZERO antibody definitions.
    for ab in &state.antibodies {
        if !ab.definition.is_empty() && ctor.contains(ab.definition.as_str()) {
            return Err(EntrywayRefusal::AntibodyLeak {
                antibody_id: ab.id.clone(),
            });
        }
    }

    Ok(EntrywayHandoff {
        slip,
        geometry,
        injection,
        packet,
        shell,
        round_trip_residual: residual,
        prompt_antibody_tags,
        constructor_prompt: ctor,
        judges_the_idea: false,
        authority_effect: None,
    })
}
