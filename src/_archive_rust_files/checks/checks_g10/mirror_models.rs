//! Two stipulated mirror models and exhaustive decoders on reachable observations.
//!
//! The models differ in whether two presentations have one referent or two.
//! The accessible interface ([`observe`]) is the same table for both, so no
//! decoder on it answers "same referent?" for both models; [`enumerate_case`]
//! counts the decoders for the base interface and for each of the four
//! Boolean extra channels. Scope: these two models and this interface only.

use crate::pyjson::J;

pub const MODELS: [&str; 2] = ["one_referent", "two_referents"];

/// All pairs over `{false, true}`, first component slowest.
pub const PAIRS: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];

pub const SCOPE: &str = "Two stipulated models, one fixed relational interface, and all four Boolean extra channels. Decoders are enumerated only on reachable observations. No physical sensing or universal observer claim.";

/// The referents of the two presentations; refuses an unknown model.
pub fn referents(model: &str) -> Result<(u8, u8), String> {
    match model {
        "one_referent" => Ok((0, 0)),
        "two_referents" => Ok((0, 1)),
        _ => Err("Unknown model".to_string()),
    }
}

/// Whether the two presentations have the same referent.
pub fn identity_answer(model: &str) -> Result<bool, String> {
    let (a, b) = referents(model)?;
    Ok(a == b)
}

/// The accessible relation table. It validates the model but does not read
/// its referents, so it is the same for every admitted model.
pub fn observe(model: &str) -> Result<[bool; 4], String> {
    referents(model)?;
    Ok(PAIRS.map(|(x, y)| x != y))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodingTable {
    pub reachable_values: usize,
    pub decoders_examined: usize,
    pub correct_decoders: usize,
}

impl DecodingTable {
    fn json_items(&self) -> Vec<(&'static str, J)> {
        vec![
            ("reachable_values", J::Int(self.reachable_values as i64)),
            ("decoders_examined", J::Int(self.decoders_examined as i64)),
            ("correct_decoders", J::Int(self.correct_decoders as i64)),
        ]
    }
}

/// Enumerate every Boolean function on the distinct observations given (one
/// observation per model, in [`MODELS`] order) and count those that return
/// each model's identity answer.
pub fn decoding_table<T: PartialEq + Clone>(observations: &[T]) -> Result<DecodingTable, String> {
    let mut reachable: Vec<T> = Vec::new();
    for observation in observations {
        if !reachable.contains(observation) {
            reachable.push(observation.clone());
        }
    }
    let answers: Vec<bool> = MODELS.iter().map(|m| identity_answer(m)).collect::<Result<_, _>>()?;
    let total = 1usize << reachable.len();
    let mut correct = 0;
    for outputs in 0..total {
        let decode = |observation: &T| {
            let index = reachable.iter().position(|r| r == observation).expect("reachable");
            (outputs >> index) & 1 == 1
        };
        if observations.iter().zip(&answers).all(|(observation, answer)| decode(observation) == *answer) {
            correct += 1;
        }
    }
    Ok(DecodingTable { reachable_values: reachable.len(), decoders_examined: total, correct_decoders: correct })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Completion {
    pub extra_values: [bool; 2],
    pub separates_models: bool,
    pub table: DecodingTable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub base_interface: DecodingTable,
    pub boolean_completions: Vec<Completion>,
}

/// The base interface and all four Boolean extra channels.
pub fn enumerate_case() -> Result<Case, String> {
    let base: Vec<[bool; 4]> = MODELS.iter().map(|m| observe(m)).collect::<Result<_, _>>()?;
    let mut completions = Vec::new();
    for (first, second) in PAIRS {
        let extra = [first, second];
        let combined: Vec<([bool; 4], bool)> = base.iter().copied().zip(extra).collect();
        completions.push(Completion {
            extra_values: extra,
            separates_models: first != second,
            table: decoding_table(&combined)?,
        });
    }
    Ok(Case { base_interface: decoding_table(&base)?, boolean_completions: completions })
}

fn bools(values: &[bool]) -> J {
    J::Arr(values.iter().map(|b| J::Bool(*b)).collect())
}

/// The report the binary prints.
pub fn report() -> Result<J, String> {
    let case = enumerate_case()?;
    let mut models = Vec::new();
    for model in MODELS {
        let (a, b) = referents(model)?;
        models.push(J::obj(vec![
            ("model", J::s(model)),
            ("referents", J::Arr(vec![J::Int(a.into()), J::Int(b.into())])),
            ("accessible_relation", bools(&observe(model)?)),
            ("same_referent", J::Bool(identity_answer(model)?)),
        ]));
    }
    let completions = case
        .boolean_completions
        .iter()
        .map(|c| {
            let mut items = vec![("extra_values", bools(&c.extra_values)), ("separates_models", J::Bool(c.separates_models))];
            items.extend(c.table.json_items());
            J::obj(items)
        })
        .collect();
    Ok(J::obj(vec![
        ("models", J::Arr(models)),
        ("base_interface", J::obj(case.base_interface.json_items())),
        ("boolean_completions", J::Arr(completions)),
        ("scope", J::s(SCOPE)),
    ]))
}
