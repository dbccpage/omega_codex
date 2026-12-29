//! Finite claim schemas. Uncheckable cosmic claims are refused. Independent
//! reimplementation of `../code/claim_gate.py`; same refusal shape. The reason
//! strings match the Python receipt byte-for-byte.

/// A claim request the engine knows how to grade (or refuse).
#[derive(Clone, Debug)]
pub enum ClaimRequest {
    Conjecture,
    AllRealityDerived,
    ReplayEquality {
        replayed: String,
        claimed: String,
    },
    IntegerPairEquality {
        left: Option<i64>,
        right: Option<i64>,
    },
    /// A request whose container/kind the engine does not recognize.
    Unknown,
}

/// The outcome of grading a claim: a status and a plain-language reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessment {
    pub status: &'static str,
    pub reason: &'static str,
}

/// Grade a claim request. Nothing here certifies anything but the exact finite
/// fact submitted; every schema the engine has no checker for is `REFUSED`.
pub fn assess(request: &ClaimRequest) -> Assessment {
    match request {
        ClaimRequest::Conjecture => Assessment {
            status: "CONJECTURE",
            reason: "No certification requested or inferred.",
        },
        ClaimRequest::AllRealityDerived => Assessment {
            status: "REFUSED",
            reason: "No checker for that claim schema.",
        },
        ClaimRequest::ReplayEquality { replayed, claimed } => {
            if replayed != claimed {
                Assessment {
                    status: "REFUSED",
                    reason: "Replay differs from claimed regime.",
                }
            } else {
                Assessment {
                    status: "CERTIFIED",
                    reason: "Equality of these two submitted regime encodings only.",
                }
            }
        }
        ClaimRequest::IntegerPairEquality { left, right } => match (left, right) {
            (Some(l), Some(r)) if l == r => Assessment {
                status: "CERTIFIED",
                reason: "Equality of these two submitted integers only.",
            },
            (Some(_), Some(_)) => Assessment {
                status: "REFUSED",
                reason: "Integers differ.",
            },
            _ => Assessment {
                status: "REFUSED",
                reason: "Malformed integer payload.",
            },
        },
        ClaimRequest::Unknown => Assessment {
            status: "REFUSED",
            reason: "No checker for this claim schema.",
        },
    }
}

/// The four worked examples the runner emits, by name (sorted at serialization).
pub fn examples() -> Vec<(&'static str, Assessment)> {
    vec![
        ("labelled_uncertainty", assess(&ClaimRequest::Conjecture)),
        (
            "true_finite_claim",
            assess(&ClaimRequest::IntegerPairEquality {
                left: Some(2),
                right: Some(2),
            }),
        ),
        (
            "false_promotion",
            assess(&ClaimRequest::IntegerPairEquality {
                left: Some(1),
                right: Some(2),
            }),
        ),
        (
            "uncheckable_physical_claim",
            assess(&ClaimRequest::AllRealityDerived),
        ),
    ]
}
