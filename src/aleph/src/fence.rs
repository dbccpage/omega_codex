//! Mirrors `AlephCore.AuthorityEffect` and `AlephCore.Fence`.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AuthorityEffect {
    None,
    Claimed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Refused {
    Container,
    Space,
    Time,
    Distance,
    Dimension,
    Metric,
    Object,
    Name,
    Number,
    Set,
    TypeCarrier,
    Category,
    Observer,
    Witness,
    Participant,
    Inside,
    Outside,
    Here,
    There,
    Before,
    After,
    Now,
    Identity,
    Difference,
    Relation,
    Us,
    You,
    I,
    Singleton,
    Totality,
    Substance,
    State,
    UnityOfParts,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Encoding {
    FieldlessCarrier,
    EmptyCarrier,
    NumeralOne,
    Singleton,
    Terminal,
    Totality,
    Substance,
    State,
    UnityOfParts,
    AlephMark,
    TrivialRelation,
    DirectedOnBool,
}

pub const ALL_ENCODINGS: [Encoding; 12] = [
    Encoding::FieldlessCarrier,
    Encoding::EmptyCarrier,
    Encoding::NumeralOne,
    Encoding::Singleton,
    Encoding::Terminal,
    Encoding::Totality,
    Encoding::Substance,
    Encoding::State,
    Encoding::UnityOfParts,
    Encoding::AlephMark,
    Encoding::TrivialRelation,
    Encoding::DirectedOnBool,
];

pub const MIN_EXPOSURE: usize = 2;

pub fn exposed(encoding: Encoding) -> &'static [Refused] {
    match encoding {
        Encoding::FieldlessCarrier => &[
            Refused::TypeCarrier,
            Refused::Name,
            Refused::Object,
            Refused::Identity,
        ],
        Encoding::EmptyCarrier => &[Refused::TypeCarrier, Refused::Name, Refused::Container],
        Encoding::NumeralOne => &[Refused::Number, Refused::Name],
        Encoding::Singleton => &[
            Refused::Set,
            Refused::Singleton,
            Refused::Object,
            Refused::Identity,
        ],
        Encoding::Terminal => &[Refused::Category, Refused::Object, Refused::Identity],
        Encoding::Totality => &[Refused::Totality, Refused::Object],
        Encoding::Substance => &[Refused::Substance, Refused::Object],
        Encoding::State => &[Refused::State, Refused::Object],
        Encoding::UnityOfParts => &[Refused::UnityOfParts, Refused::Object, Refused::Relation],
        Encoding::AlephMark => &[
            Refused::TypeCarrier,
            Refused::Name,
            Refused::Object,
            Refused::Identity,
        ],
        Encoding::TrivialRelation => &[Refused::Relation, Refused::TypeCarrier, Refused::Name],
        Encoding::DirectedOnBool => &[
            Refused::Difference,
            Refused::Relation,
            Refused::TypeCarrier,
            Refused::Name,
        ],
    }
}

pub fn meets_min_exposure(encoding: Encoding) -> bool {
    exposed(encoding).len() >= MIN_EXPOSURE
}

