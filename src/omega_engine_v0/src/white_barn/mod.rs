//! The Omega Engine is this white barn, in the same crate as the tower index.
//!
//! One wagon-wide wooden bridge, shaped as a parabola, reaches the island.
//! The front door has a slat. A prompt comes through. A person does not.
//! Hella works the front room and hands the slip to Begemot.
//! Koroviev and Woland work in the forge with him.
//! The sieve is next. Then two back doors swing open onto the gardens.
//!
//! AuthorityEffect is None.

mod forge;
mod garden;
mod hella;
mod prompt_geometry;
mod sbe;
mod sieve;
mod site;

pub use forge::{ForgeRecord, IMMUNE_HINT, ORDER as FORGE_ORDER};
pub use garden::Gardens;
pub use hella::Handoff;
pub use prompt_geometry::{perceive, rs_out_prompt, MorphismType, PromptClass, PromptGeometry};
pub use sbe::{compute_crf_tensor, sbe_process, CRFTensor, SBEProcessResult};
pub(crate) use sbe::{DensityMatrix, C64};
pub use sieve::SieveReceipt;
pub use site::{Bridge, Crossing, Load, BRIDGE_RISE, BRIDGE_SPAN, SURROUNDED_BY_WATER, WAGON_WIDTH};

pub const AUTHORITY_EFFECT: Option<&'static str> = None;

/// The six tower files are compiled into this crate. The barn does not build without them.
pub const TOWER_LIVES_HERE: bool = !crate::uros_tower::SOURCE.is_empty()
    && !crate::uros_tower::LEVELS.is_empty()
    && !crate::uros_tower::LAYERS.is_empty()
    && !crate::uros_tower::RANGES.is_empty()
    && !crate::uros_tower::MACHINE.is_empty()
    && !crate::uros_tower::DISAGREEMENTS.is_empty();

pub const ROOMS: [&str; 5] = [
    "front_door",
    "front_room",
    "forge",
    "sieve",
    "back_doors",
];

#[derive(Clone, Debug)]
pub enum Arrival {
    Slip(String),
    Person,
    FromWater,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    PersonNotAdmitted,
    EmptySlat,
    NotTheBridge,
    BridgeUnsound,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refusal::PersonNotAdmitted => write!(f, "a person does not cross the bridge or the slat"),
            Refusal::EmptySlat => write!(f, "the slat is empty"),
            Refusal::NotTheBridge => write!(f, "the island is reached only by the bridge"),
            Refusal::BridgeUnsound => write!(f, "the bridge deck is not the parabola"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Passage {
    pub crossing: Crossing,
    pub handoff: Handoff,
    pub forge: ForgeRecord,
    pub sieve: SieveReceipt,
    pub gardens: Gardens,
}

impl Passage {
    pub fn report(&self) -> String {
        format!(
            "bridge\twood\tspan={}\trise={}\twidth_wagons={}\theights={:?}\nslat\taccepted\nhella\tclass={:?}\tmorphism={:?}\tjudges_the_idea={}\nforge\t{}\nbegemot\treceived_from={}\tmodel_called={}\thint_enforced={}\nkoroviev\tholds_born_weights={}\tweaknesses={:?}\nwoland\tphi={:?}\tcalled_phi_zero={}\tremoved_phi={}\nsieve\tpurity={:.6}\tentropy_bits={:.6}\tsymmetry={}\thilbert_dim={}\tpurity_is_not_correctness={}\ngardens\tleft_open={}\tright_open={}\nauthority_effect=none\n",
            self.crossing.span,
            self.crossing.rise,
            self.crossing.width_wagons,
            self.crossing.heights,
            self.handoff.geometry.prompt_class,
            self.handoff.geometry.morphism_type,
            self.handoff.judges_the_idea,
            FORGE_ORDER.join(","),
            self.forge.begemot.received_from,
            self.forge.begemot.model_called,
            self.forge.begemot.hint_enforced,
            self.forge.koroviev.holds_born_weights,
            self.forge.koroviev.weaknesses,
            self.forge.woland.phi,
            self.forge.woland.called_phi_zero,
            self.forge.woland.removed_phi,
            self.sieve.result.purity,
            self.sieve.result.entropy,
            self.sieve.result.symmetry_group,
            self.sieve.result.hilbert_dim,
            self.sieve.purity_is_not_correctness,
            self.gardens.left_open,
            self.gardens.right_open,
        )
    }
}

pub fn authority_effect() -> Option<&'static str> {
    AUTHORITY_EFFECT
}

/// Walk one arrival from the water to the gardens.
pub fn admit(arrival: Arrival) -> Result<Passage, Refusal> {
    match arrival {
        Arrival::FromWater => Err(Refusal::NotTheBridge),
        Arrival::Person => match Bridge::cross(Load::person()) {
            Err(refusal) => Err(refusal),
            Ok(_) => Err(Refusal::PersonNotAdmitted),
        },
        Arrival::Slip(text) => {
            let crossing = Bridge::cross(Load::slip())?;
            if text.trim().is_empty() {
                return Err(Refusal::EmptySlat);
            }
            let handoff = hella::receive(&text);
            let forge = forge::work(&handoff);
            let sieve = sieve::pass(&text);
            let gardens = garden::open();
            Ok(Passage {
                crossing,
                handoff,
                forge,
                sieve,
                gardens,
            })
        }
    }
}
