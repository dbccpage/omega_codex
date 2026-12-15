//! Begemot, then Koroviev, then Woland.
//!
//! Begemot does not call a model. The immune hint is not enforced.
//! Koroviev names a weakness. He does not hold Born weights.
//! Woland does not remove Φ and does not call an unmeasured Φ zero.

use crate::hella::Handoff;

pub const ORDER: [&str; 3] = ["begemot", "koroviev", "woland"];

pub const IMMUNE_HINT: &str = "SUPPRESS: sorry_used\nENFORCE: verify_arithmetic";

#[derive(Clone, Debug)]
pub struct BegemotTicket {
    pub received_from: &'static str,
    pub model_called: bool,
    pub immune_hint: &'static str,
    pub hint_enforced: bool,
}

#[derive(Clone, Debug)]
pub struct KorovievReading {
    pub weaknesses: Vec<&'static str>,
    pub holds_born_weights: bool,
}

#[derive(Clone, Debug)]
pub struct WolandJudgment {
    pub phi: Option<f64>,
    pub called_phi_zero: bool,
    pub removed_phi: bool,
}

#[derive(Clone, Debug)]
pub struct ForgeRecord {
    pub begemot: BegemotTicket,
    pub koroviev: KorovievReading,
    pub woland: WolandJudgment,
}

pub fn work(handoff: &Handoff) -> ForgeRecord {
    let mut weaknesses = Vec::new();
    if handoff.geometry.prompt_class == crate::prompt_geometry::PromptClass::Hostile {
        weaknesses.push("hostility");
    }
    if handoff.geometry.is_noise() {
        weaknesses.push("noise");
    }
    if !handoff.geometry.geometry_was_measured() {
        weaknesses.push("coherence, decidability, novelty, and intent clarity were not measured");
    }
    ForgeRecord {
        begemot: BegemotTicket {
            received_from: "hella",
            model_called: false,
            immune_hint: IMMUNE_HINT,
            hint_enforced: false,
        },
        koroviev: KorovievReading {
            weaknesses,
            holds_born_weights: false,
        },
        woland: WolandJudgment {
            phi: None,
            called_phi_zero: false,
            removed_phi: false,
        },
    }
}
