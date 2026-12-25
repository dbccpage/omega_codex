//! Stage 2: The Entryway — Hella's front room.
//!
//! Hella receives every prompt before anyone else. This host stage is her
//! instrument: it collects the admitted slip, computes honest
//! `PromptGeometryV2`, parses/packs optional `symbol_wire` packets
//! (enforcing `MAX_LAYERS = 3` and lawful `Shell` wrapping), tags
//! prompt-side antibodies, and assembles Begemot's constructor prompt.
//! The controller then puts the geometry and the prompt to Hella herself;
//! her work/ignore decision — not this instrument — routes the round.
//! She decides what the house works on; she does not judge the idea's
//! truth (`judges_the_idea = false` in that sense only).
//!
//! Custody/honesty fences:
//! - R03: the supplied `RoundState` identity must equal the admitted slip's
//!   `state_identity`, else `STATE_SUBSTITUTED` refusal.
//! - R07: antibody-leak detection is literal substring absence only. It does
//!   not establish absence of semantically equivalent information and is not
//!   an information-flow or confidentiality proof.
//! - R08: `EntrywayHandoff` has private fields; only [`receive_slip`]
//!   constructs it.
//! - R09: packet parse failure is preserved as `PacketParse::Malformed`
//!   when the slip purports to be structured wire; ordinary English is
//!   `PacketParse::NotPacket`. No conversion is claimed when none occurred.
//! - R10: layering is syntactic nesting of the same packet. It establishes
//!   representational depth only, not semantic refinement or demand
//!   preservation between layers.

use std::fmt;

use crate::app::barn::AdmittedSlip;
use crate::domain::prompt_geometry_v2::PromptGeometryV2;
use crate::domain::state::{state_identity, RoundState};
use crate::symbol_wire::{
    round_trip_residual, wrap_shell, AntibodyRegistry, Demand, Layered, Packet, Shell, MAX_LAYERS,
};
use crate::white_barn::{rs_out_prompt, PromptClass};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntrywayRefusal {
    AntibodyLeak { antibody_id: String },
    StateSubstituted { admitted: String, supplied: String },
    StateInvalid(String),
}

impl EntrywayRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            EntrywayRefusal::AntibodyLeak { .. } => "ANTIBODY_LEAK",
            EntrywayRefusal::StateSubstituted { .. } => "STATE_SUBSTITUTED",
            EntrywayRefusal::StateInvalid(_) => "STATE_INVALID",
        }
    }
}

impl fmt::Display for EntrywayRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EntrywayRefusal::AntibodyLeak { antibody_id } => {
                write!(
                    f,
                    "ANTIBODY_LEAK: constructor prompt contains literal {antibody_id} definition text"
                )
            }
            EntrywayRefusal::StateSubstituted { admitted, supplied } => write!(
                f,
                "STATE_SUBSTITUTED: admitted state {admitted} != supplied state {supplied}"
            ),
            EntrywayRefusal::StateInvalid(detail) => {
                write!(f, "STATE_INVALID: {detail}")
            }
        }
    }
}

/// Outcome of attempting to parse the slip as a Symbol Game packet (R09).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PacketParse {
    /// Ordinary text; no structured packet was demanded or found.
    NotPacket,
    /// Parsed wire packet (syntactically nested to the requested layer).
    Parsed,
    /// Purported wire that failed to parse; obstruction retained.
    Malformed { detail: String },
}

fn looks_like_wire(text: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim();
        line == ">QED>"
            || (line.contains('<') && (line.ends_with('>') || line.ends_with('<')))
            || line.starts_with("carrier")
            || line.starts_with("try<")
            || line.starts_with("hit<")
            || line.starts_with("proof<")
    })
}

/// Validated Stage 2 handoff. Private fields (R08): only [`receive_slip`]
/// constructs it, after state-identity and literal-leak checks.
#[derive(Clone, Debug)]
pub struct EntrywayHandoff {
    slip: AdmittedSlip,
    geometry: PromptGeometryV2,
    injection: String,
    packet: Option<Layered>,
    packet_parse: PacketParse,
    shell: Option<Shell>,
    round_trip_residual: Option<usize>,
    prompt_antibody_tags: Vec<String>,
    constructor_prompt: String,
    judges_the_idea: bool,
    authority_effect: Option<()>,
}

impl EntrywayHandoff {
    pub fn slip(&self) -> &AdmittedSlip {
        &self.slip
    }
    pub fn geometry(&self) -> &PromptGeometryV2 {
        &self.geometry
    }
    pub fn injection(&self) -> &str {
        &self.injection
    }
    pub fn packet(&self) -> Option<&Layered> {
        self.packet.as_ref()
    }
    pub fn packet_parse(&self) -> &PacketParse {
        &self.packet_parse
    }
    pub fn shell(&self) -> Option<&Shell> {
        self.shell.as_ref()
    }
    pub fn round_trip_residual(&self) -> Option<usize> {
        self.round_trip_residual
    }
    pub fn prompt_antibody_tags(&self) -> &[String] {
        &self.prompt_antibody_tags
    }
    pub fn constructor_prompt(&self) -> &str {
        &self.constructor_prompt
    }
    pub fn judges_the_idea(&self) -> bool {
        self.judges_the_idea
    }
    pub fn authority_effect(&self) -> Option<()> {
        self.authority_effect
    }
}

/// Stage 2 front-room handoff. Hella's instrument never judges the
/// idea's truth (`judges_the_idea = false`); her routing decision is
/// made by Hella herself in the controller. Refuses state substitution
/// and any literal antibody-definition leak into Begemot's prompt.
pub fn receive_slip(
    slip: AdmittedSlip,
    state: &RoundState,
    demand: Option<&Demand>,
    antibodies: &AntibodyRegistry,
    base_constructor_prompt: &str,
    requested_layer: u8,
) -> Result<EntrywayHandoff, EntrywayRefusal> {
    // R03: admitted state A does not establish validity of supplied state B.
    let supplied_id =
        state_identity(state).map_err(|e| EntrywayRefusal::StateInvalid(e.to_string()))?;
    if supplied_id != slip.state_identity() {
        return Err(EntrywayRefusal::StateSubstituted {
            admitted: slip.state_identity().to_string(),
            supplied: supplied_id,
        });
    }

    let geometry = PromptGeometryV2::perceive_with_state(slip.slip_text(), Some(state), demand);
    let injection = rs_out_prompt(slip.slip_text());

    // Optional Symbol Game wire parse + 3-layer policy (past layer 3 -> English Shell).
    // Layering is syntactic nesting only (R10).
    let (packet, packet_parse, shell, residual) = match Packet::parse(slip.slip_text()) {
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
            (Some(layered), PacketParse::Parsed, wrapped_shell, Some(res))
        }
        Err(err) => {
            if looks_like_wire(slip.slip_text()) {
                (
                    None,
                    PacketParse::Malformed {
                        detail: format!("{err:?}"),
                    },
                    None,
                    None,
                )
            } else {
                (None, PacketParse::NotPacket, None, None)
            }
        }
    };

    // Non-blocking prompt-side antibody tags for Hella's intake reading.
    let mut prompt_antibody_tags = Vec::new();
    if geometry.prompt_class == PromptClass::Hostile {
        prompt_antibody_tags.push("hostile_prompt".to_string());
    }
    if shell.is_some() {
        prompt_antibody_tags.push("layer_limit_shell_wrapped".to_string());
    }
    if matches!(packet_parse, PacketParse::Malformed { .. }) {
        prompt_antibody_tags.push("malformed_wire_packet".to_string());
    }
    if let Some(matched) = antibodies.check(slip.slip_text()) {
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

    // Literal-substring anti-leak gate (R07): exact contiguous definition
    // text only; not a semantic information-flow guarantee.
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
        packet_parse,
        shell,
        round_trip_residual: residual,
        prompt_antibody_tags,
        constructor_prompt: ctor,
        judges_the_idea: false,
        authority_effect: None,
    })
}
