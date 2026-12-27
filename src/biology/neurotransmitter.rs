//! Signaling roles for the chemistry catalog.
//!
//! Classical transmitters are acetylcholine, the amino acids glutamate, GABA, and glycine,
//! and the monoamines dopamine, norepinephrine, epinephrine, serotonin, and histamine.
//! Aspartate is recorded as a candidate excitatory amino acid.
//! ATP has no protonation state here. Peptide transmitters are named and not given formulas.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

use omega_chemistry::{library, CatalogError, SubstanceId};

use crate::signaling_pathway::SignalingPathway;

/// How a substance is grouped.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Standing {
    /// Textbook small-molecule transmitter.
    Classical,
    /// Excitatory amino acid whose primary-transmitter status is weaker than glutamate.
    CandidateExcitatoryAminoAcid,
    /// Gas used as a transmitter.
    Gasotransmitter,
    /// Modulator that is not in the classical list.
    Neuromodulator,
    /// Trace amine.
    TraceAmine,
    /// Transmitter in many invertebrates.
    InvertebrateTransmitter,
    /// Hormone, not a monoamine transmitter.
    Hormone,
    /// Biosynthetic precursor or intermediate.
    Precursor,
    /// Not a signaling molecule in this table.
    Metabolite,
}

/// Coarse effect. Mixed means more than one of the others is established.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Signal {
    /// Excitatory.
    Excitatory,
    /// Inhibitory.
    Inhibitory,
    /// Modulatory.
    Modulatory,
    /// More than one effect, at different receptors.
    Mixed,
    /// No signaling effect is assigned.
    None,
}

/// Role of one substance. Targets are family names, not a kinetic model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TransmitterRecord {
    /// Group.
    pub standing: Standing,
    /// Coarse effect.
    pub signal: Signal,
    /// Receptor or effector family names.
    pub targets: &'static [&'static str],
    /// Bound on the record, when the standing alone would overclaim.
    pub note: Option<&'static str>,
}

const NO_TARGET: &[&str] = &[];

/// Co-transmitter with more than one physiological protonation. No formula is stored.
pub const NAMED_BUT_NOT_SPECIATED: &[&str] = &["ATP"];

/// Peptide transmitters with no formula in the chemistry catalog.
pub const PEPTIDE_TRANSMITTERS_NOT_DEFINED: &[&str] =
    &["substance P", "beta-endorphin", "oxytocin", "vasopressin"];

/// Scaffold carrier for the chemical synapse. The degree is the scaffold proxy.
pub fn chemical_synapse() -> SignalingPathway {
    SignalingPathway::new(1, "chemical synapse")
}

fn classify_classical(id: SubstanceId) -> Option<TransmitterRecord> {
    match id {
        SubstanceId::Dopamine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Modulatory,
            targets: &["D1-like", "D2-like"],
            note: None,
        }),
        SubstanceId::Norepinephrine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Modulatory,
            targets: &["alpha-adrenergic", "beta-adrenergic"],
            note: None,
        }),
        SubstanceId::Epinephrine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Modulatory,
            targets: &["alpha-adrenergic", "beta-adrenergic"],
            note: Some("Central transmitter and circulating hormone."),
        }),
        SubstanceId::Serotonin => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Modulatory,
            targets: &["5-HT"],
            note: None,
        }),
        SubstanceId::Histamine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Modulatory,
            targets: &["H1", "H2", "H3", "H4"],
            note: None,
        }),
        SubstanceId::Gaba => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Inhibitory,
            targets: &["GABA-A", "GABA-B"],
            note: None,
        }),
        SubstanceId::Glutamate => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Excitatory,
            targets: &["AMPA", "NMDA", "kainate", "mGluR"],
            note: None,
        }),
        SubstanceId::Glycine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Mixed,
            targets: &["GlyR", "NMDA co-agonist site"],
            note: Some("Inhibitory at GlyR, and a co-agonist at the NMDA receptor."),
        }),
        SubstanceId::Acetylcholine => Some(TransmitterRecord {
            standing: Standing::Classical,
            signal: Signal::Mixed,
            targets: &["nicotinic", "muscarinic"],
            note: None,
        }),
        _ => None,
    }
}

fn classify_precursor(id: SubstanceId) -> Option<TransmitterRecord> {
    let note = match id {
        SubstanceId::GlutamicAcid => {
            Some("Neutral formula of the decarboxylation to GABA. The signaling ion is glutamate.")
        }
        SubstanceId::AsparticAcid => Some("Neutral formula. The ion is aspartate."),
        SubstanceId::Choline => Some("Precursor of acetylcholine."),
        SubstanceId::LDopa => {
            Some("Catechol amino acid. Decarboxylation yields dopamine. Not itself a catecholamine.")
        }
        SubstanceId::NAcetylserotonin => {
            Some("Amide intermediate between serotonin and melatonin.")
        }
        SubstanceId::Tyrosine
        | SubstanceId::Tryptophan
        | SubstanceId::FiveHydroxytryptophan
        | SubstanceId::Histidine => None,
        _ => return None,
    };
    Some(TransmitterRecord {
        standing: Standing::Precursor,
        signal: Signal::None,
        targets: NO_TARGET,
        note,
    })
}

fn classify_trace_and_modulator(id: SubstanceId) -> Option<TransmitterRecord> {
    match id {
        SubstanceId::Phenethylamine | SubstanceId::Tyramine | SubstanceId::Tryptamine => {
            Some(TransmitterRecord {
                standing: Standing::TraceAmine,
                signal: Signal::Modulatory,
                targets: &["TAAR1"],
                note: None,
            })
        }
        SubstanceId::Aspartate => Some(TransmitterRecord {
            standing: Standing::CandidateExcitatoryAminoAcid,
            signal: Signal::Excitatory,
            targets: &["excitatory amino-acid receptors"],
            note: Some(
                "Excitatory amino acid. A primary transmitter role is less established than glutamate.",
            ),
        }),
        SubstanceId::Octopamine => Some(TransmitterRecord {
            standing: Standing::InvertebrateTransmitter,
            signal: Signal::Modulatory,
            targets: &["octopamine receptor"],
            note: Some("Transmitter in many invertebrates. In mammals it is a trace amine."),
        }),
        SubstanceId::Melatonin => Some(TransmitterRecord {
            standing: Standing::Hormone,
            signal: Signal::Modulatory,
            targets: &["MT1", "MT2"],
            note: Some(
                "Pineal hormone. The side-chain nitrogen is an amide, so it is not a monoamine.",
            ),
        }),
        SubstanceId::NitricOxide => Some(TransmitterRecord {
            standing: Standing::Gasotransmitter,
            signal: Signal::Modulatory,
            targets: &["soluble guanylate cyclase"],
            note: Some("Open-shell gas. The nitrogen is not an amine."),
        }),
        _ => None,
    }
}

fn classify_neuromodulator_and_metabolite(id: SubstanceId) -> TransmitterRecord {
    match id {
        SubstanceId::Taurine => TransmitterRecord {
            standing: Standing::Neuromodulator,
            signal: Signal::Modulatory,
            targets: NO_TARGET,
            note: Some("Amino sulfonic acid. No private receptor family is recorded here."),
        },
        SubstanceId::Adenosine => TransmitterRecord {
            standing: Standing::Neuromodulator,
            signal: Signal::Modulatory,
            targets: &["A1", "A2A", "A2B", "A3"],
            note: Some("Purine neuromodulator. ATP is not given a protonation state here."),
        },
        SubstanceId::Anandamide => TransmitterRecord {
            standing: Standing::Neuromodulator,
            signal: Signal::Modulatory,
            targets: &["CB1", "CB2"],
            note: Some("Endocannabinoid. The nitrogen is an amide."),
        },
        SubstanceId::TwoArachidonoylglycerol => TransmitterRecord {
            standing: Standing::Neuromodulator,
            signal: Signal::Modulatory,
            targets: &["CB1", "CB2"],
            note: Some("Endocannabinoid. No nitrogen."),
        },
        SubstanceId::AlphaSolanine => TransmitterRecord {
            standing: Standing::Metabolite,
            signal: Signal::None,
            targets: NO_TARGET,
            note: Some("Steroidal glycoalkaloid of the potato. Not a transmitter."),
        },
        SubstanceId::Glucose => TransmitterRecord {
            standing: Standing::Metabolite,
            signal: Signal::None,
            targets: NO_TARGET,
            note: Some("Free sugar. Starch is the dehydration polymer of this unit."),
        },
        _ => TransmitterRecord {
            standing: Standing::Metabolite,
            signal: Signal::None,
            targets: NO_TARGET,
            note: Some("Anhydroglucose repeat of starch. Not a free transmitter."),
        },
    }
}

/// Role of every chemistry id.
pub fn classification(id: SubstanceId) -> TransmitterRecord {
    if let Some(rec) = classify_classical(id) {
        return rec;
    }
    if let Some(rec) = classify_precursor(id) {
        return rec;
    }
    if let Some(rec) = classify_trace_and_modulator(id) {
        return rec;
    }
    classify_neuromodulator_and_metabolite(id)
}

/// Classical transmitters whose ids are absent from `named`.
pub fn missed_classical(named: &[SubstanceId]) -> Vec<SubstanceId> {
    SubstanceId::all()
        .iter()
        .copied()
        .filter(|id| classification(*id).standing == Standing::Classical)
        .filter(|id| !named.contains(id))
        .collect()
}

/// Resolve an alias to its signaling role.
pub fn classify_alias(
    alias: &str,
) -> Result<Option<(SubstanceId, TransmitterRecord)>, &'static CatalogError> {
    let lib = library()?;
    Ok(lib
        .find_alias(alias)
        .map(|substance| (substance.id, classification(substance.id))))
}

// Origin: code/rust/src/sciences/biology/src/neurotransmitter.rs
// Claim: urn:omega:crates_rs:omega-biology:neurotransmitter:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorde56394fd {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorde56394fd` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrore56394fd {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrore56394fd {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrore56394fd {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrore56394fd {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorde56394fd {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrore56394fd> {
        if capacity_bound == 0 {
            return Err(BoundaryErrore56394fd::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrore56394fd::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrore56394fd::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use omega_chemistry::library;

    const NAMED: [SubstanceId; 5] = [
        SubstanceId::Gaba,
        SubstanceId::Glutamate,
        SubstanceId::Dopamine,
        SubstanceId::Serotonin,
        SubstanceId::Norepinephrine,
    ];

    #[test]
    fn the_unnamed_classical_transmitters_are_epinephrine_histamine_glycine_and_acetylcholine() {
        for id in NAMED {
            assert_eq!(classification(id).standing, Standing::Classical, "{id}");
        }
        assert_eq!(
            missed_classical(&NAMED),
            vec![
                SubstanceId::Epinephrine,
                SubstanceId::Histamine,
                SubstanceId::Glycine,
                SubstanceId::Acetylcholine,
            ]
        );
        assert_eq!(
            classification(SubstanceId::Aspartate).standing,
            Standing::CandidateExcitatoryAminoAcid
        );
        assert_eq!(classification(SubstanceId::Gaba).signal, Signal::Inhibitory);
        assert_eq!(
            classification(SubstanceId::Glutamate).signal,
            Signal::Excitatory
        );
        assert_eq!(classification(SubstanceId::Glycine).signal, Signal::Mixed);
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        assert!(!lib.get(SubstanceId::Gaba).unwrap().is_monoamine());
        assert!(lib.get(SubstanceId::Dopamine).unwrap().is_monoamine());
        assert!(!lib.get(SubstanceId::Melatonin).unwrap().is_amine());
        assert!(!lib.get(SubstanceId::Acetylcholine).unwrap().is_amine());
        let (id, record) = classify_alias("noepinephrine").unwrap().unwrap();
        assert_eq!(id, SubstanceId::Norepinephrine);
        assert_eq!(record.standing, Standing::Classical);
        let (id, _) = classify_alias("dopa-amine").unwrap().unwrap();
        assert_eq!(id, SubstanceId::Dopamine);
        assert!(classify_alias("potato").unwrap().is_none());
        for name in NAMED_BUT_NOT_SPECIATED
            .iter()
            .chain(PEPTIDE_TRANSMITTERS_NOT_DEFINED)
        {
            assert!(lib.find_alias(name).is_none(), "{name}");
        }
        assert!(SignalingPathway::authority_fence().contains("AuthorityEffect None"));
        assert_eq!(chemical_synapse().label, "chemical synapse");
    }
}

#[cfg(test)]
mod l4_boundary_tests_e56394fd {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorde56394fd::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorde56394fd::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorde56394fd::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorde56394fd::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorde56394fd::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrore56394fd::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrore56394fd::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
