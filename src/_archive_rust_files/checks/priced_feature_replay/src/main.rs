//! The caller supplies the trusted original task file on the command line. Standard
//! input contains receipts. Each operation resolves against the original instrument
//! table. The NF kernel evaluates the protected need on the actual report at every step.

use normal_forms::ir::{evaluate_nf_kernel_with, NFKernelSpec, Row};
use num_bigint::BigUint;
use serde::{de, Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{json, value::RawValue, Number, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, HashSet},
    env,
    error::Error,
    fs, io,
    str::FromStr,
};

const TASK_FORMAT: &str = "aleph-priced-features-v1";
const FORMAT: &str = "aleph.priced-feature-replay.v1";

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
struct Nat(BigUint);

impl<'de> Deserialize<'de> for Nat {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = Box::<RawValue>::deserialize(deserializer)?;
        let number = raw.get();
        if !number.bytes().all(|b| b.is_ascii_digit()) {
            return Err(de::Error::custom("expected a nonnegative decimal integer"));
        }
        BigUint::from_str(number)
            .map(Self)
            .map_err(de::Error::custom)
    }
}

impl Serialize for Nat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Number::from_str(&self.0.to_string())
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Feature {
    id: String,
    price: Nat,
    bits: Vec<bool>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Task {
    schema: String,
    id: String,
    cases: Vec<String>,
    base: Vec<Nat>,
    need_size: Nat,
    need: Vec<Nat>,
    features: Vec<Feature>,
    budget: Nat,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Reading {
    base: Nat,
    bits: Vec<bool>,
}

type Pair = [usize; 2];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event {
    ordinal: usize,
    instrument: String,
    spent: Nat,
    active: Vec<Pair>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Receipt {
    task: String,
    task_binding: String,
    outcome: String,
    initial: Vec<Pair>,
    selected: Vec<String>,
    trace: Vec<Event>,
    cost: Nat,
    report: Vec<Reading>,
    normal: Vec<usize>,
    witness: Option<Pair>,
    minimum_ties: Option<Vec<Vec<String>>>,
}

#[derive(Deserialize)]
struct Packet {
    format: String,
    receipts: Option<Box<RawValue>>,
    #[serde(flatten)]
    extra: BTreeMap<String, de::IgnoredAny>,
}

#[derive(Clone, Copy)]
enum Failure {
    Input(&'static str),
    Certificate(&'static str),
    Unsupported(&'static str),
}

impl Failure {
    fn json(self) -> Value {
        let (status, reason) = match self {
            Self::Input(reason) => ("InvalidInput", reason),
            Self::Certificate(reason) => ("InvalidCertificate", reason),
            Self::Unsupported(reason) => ("Unsupported", reason),
        };
        json!({"status":status,"reason":reason})
    }
}

fn distinct_names<'a>(names: impl Iterator<Item = &'a str>) -> bool {
    let mut seen = HashSet::new();
    names
        .into_iter()
        .all(|name| !name.is_empty() && seen.insert(name))
}

impl Task {
    fn validate(&self) -> Result<(), Failure> {
        let n = self.cases.len();
        if self.id.is_empty()
            || !distinct_names(self.cases.iter().map(String::as_str))
            || !distinct_names(self.features.iter().map(|f| f.id.as_str()))
        {
            return Err(Failure::Input(
                "case and instrument identifiers must be distinct and nonempty",
            ));
        }
        if self.base.len() != n
            || self.need.len() != n
            || self.need.iter().any(|v| v >= &self.need_size)
            || self
                .features
                .iter()
                .any(|f| f.price == Nat::default() || f.bits.len() != n)
        {
            return Err(Failure::Input(
                "invalid dimensions, demand label, or instrument price",
            ));
        }
        if n > 12 || self.features.len() > 8 {
            return Err(Failure::Unsupported("priced-feature capacity exceeded"));
        }
        Ok(())
    }

    fn binding(&self) -> String {
        let mut canonical =
            serde_json::to_value(self).expect("a typed finite task encodes as JSON");
        canonical.sort_all_objects();
        format!("{:x}", Sha256::digest(canonical.to_string().as_bytes()))
    }

    fn base_report(&self) -> Vec<Reading> {
        self.base
            .iter()
            .map(|base| Reading {
                base: base.clone(),
                bits: vec![],
            })
            .collect()
    }

    fn well_formed_pair(&self, [a, b]: Pair) -> bool {
        a < b && b < self.cases.len()
    }
}

// Ranks are assigned in the order of the last occurrence of each report on this enumeration.
fn labels(rows: &[Reading]) -> Vec<usize> {
    let classes: Vec<_> = rows
        .iter()
        .enumerate()
        .filter(|(i, r)| !rows[i + 1..].contains(r))
        .map(|(_, r)| r)
        .collect();
    rows.iter()
        .map(|r| {
            classes
                .iter()
                .position(|v| *v == r)
                .expect("enumerated report class")
        })
        .collect()
}

fn active(task: &Task, report: &[Reading]) -> Vec<Pair> {
    let rows: Vec<Row> = report
        .iter()
        .zip(&task.need)
        .enumerate()
        .map(|(i, (r, need))| {
            Row::from_iter([
                ("position".into(), json!(i)),
                ("report".into(), json!([r.base.0.to_string(), r.bits])),
                ("need".into(), json!(need.0.to_string())),
            ])
        })
        .collect();
    let mut spec = NFKernelSpec::new(FORMAT, "position", &["position"], &["report"], &["need"]);
    spec.require_support_floor = false;
    evaluate_nf_kernel_with(&spec, &rows, Some(&[]), true)
        .obstructed_collisions
        .into_iter()
        .map(|p| {
            [
                p.left_id.parse().expect("decimal position"),
                p.right_id.parse().expect("decimal position"),
            ]
        })
        .collect()
}

// Bounded by eight predeclared instruments. Exact ties and budget refusals both
// quantify over the full subset language, with strictly increasing table ordinals.
fn cheapest(task: &Task, original: &[Pair]) -> HashSet<Vec<String>> {
    let mut minimum: Option<BigUint> = None;
    let mut winners = HashSet::new();
    for mask in 0..1usize << task.features.len() {
        let selected: Vec<_> = task
            .features
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, f)| f)
            .collect();
        let price: BigUint = selected.iter().map(|f| &f.price.0).sum();
        if price > task.budget.0
            || minimum.as_ref().is_some_and(|best| price > *best)
            || !original
                .iter()
                .all(|&[a, b]| selected.iter().any(|f| f.bits[a] != f.bits[b]))
        {
            continue;
        }
        if minimum.as_ref() != Some(&price) {
            winners.clear();
            minimum = Some(price);
        }
        winners.insert(selected.iter().map(|f| f.id.clone()).collect());
    }
    winners
}

fn replay(task: &Task, binding: &str, receipt: &Receipt) -> Result<(), Failure> {
    use Failure::{Certificate, Input, Unsupported};
    if receipt.task != task.id || receipt.task_binding != binding {
        return Err(Certificate(
            "receipt does not bind the supplied original task",
        ));
    }
    if receipt
        .initial
        .iter()
        .chain(receipt.trace.iter().flat_map(|event| &event.active))
        .chain(receipt.witness.iter())
        .any(|p| !task.well_formed_pair(*p))
    {
        return Err(Input(
            "pair indices must be ordered original case positions",
        ));
    }
    let mut report = task.base_report();
    let original = active(task, &report);
    if receipt.initial != original {
        return Err(Certificate("initial obstruction table differs"));
    }
    if receipt.trace.len() != receipt.selected.len() {
        return Err(Certificate("missing or extra event"));
    }
    let mut previous = None;
    let mut spent = Nat::default();
    let mut residual = original.clone();
    for (event, name) in receipt.trace.iter().zip(&receipt.selected) {
        let f = task
            .features
            .get(event.ordinal)
            .ok_or(Input("instrument ordinal outside table"))?;
        if name != &f.id || event.instrument != f.id || previous.is_some_and(|i| i >= event.ordinal)
        {
            return Err(Certificate(
                "instrument ID, table ordinal or admission order differs",
            ));
        }
        previous = Some(event.ordinal);
        spent.0 += &f.price.0;
        if spent > task.budget || spent != event.spent {
            return Err(Certificate("price or budget differs"));
        }
        for (reading, &bit) in report.iter_mut().zip(&f.bits) {
            reading.bits.push(bit);
        }
        residual = active(task, &report);
        if event.active != residual {
            return Err(Certificate("post-event obstructions differ"));
        }
    }
    if spent != receipt.cost || report != receipt.report || labels(&report) != receipt.normal {
        return Err(Certificate(
            "final price, projected original report, readings or fiber labels differ",
        ));
    }
    let empty = receipt.selected.is_empty();
    match receipt.outcome.as_str() {
        "alreadyAdequate" if empty && original.is_empty() && receipt.witness.is_none() => (),
        "repaired"
            if !empty
                && !original.is_empty()
                && residual.is_empty()
                && receipt.witness.is_none() =>
        {
            ()
        }
        "poolRefused" if empty && receipt.minimum_ties.is_none() => {
            let [a, b] = receipt
                .witness
                .ok_or(Certificate("missing incapable pair"))?;
            if !original.contains(&[a, b]) || task.features.iter().any(|f| f.bits[a] != f.bits[b]) {
                return Err(Certificate(
                    "the witnessed pair is absent or an admitted instrument separates it",
                ));
            }
        }
        "budgetRefused" if empty && receipt.witness.is_none() && receipt.minimum_ties.is_none() => {
            if original
                .iter()
                .any(|&[a, b]| task.features.iter().all(|f| f.bits[a] == f.bits[b]))
                || !cheapest(task, &original).is_empty()
            {
                return Err(Certificate(
                    "budget refusal requires a capable pool and excludes every affordable cover",
                ));
            }
        }
        "unsupported" => return Err(Unsupported("policy supplied no mathematical result")),
        "invalid" => return Err(Input("producer reports an invalid request")),
        "alreadyAdequate" | "repaired" | "poolRefused" | "budgetRefused" => {
            return Err(Certificate("outcome disagrees with replay"))
        }
        _ => return Err(Unsupported("unknown receipt outcome")),
    }
    if let Some(ties) = &receipt.minimum_ties {
        let claimed: HashSet<_> = ties.iter().cloned().collect();
        if claimed.len() != ties.len()
            || !claimed.contains(&receipt.selected)
            || claimed != cheapest(task, &original)
        {
            return Err(Certificate(
                "incomplete or incorrect minimum-cost alternatives",
            ));
        }
    }
    Ok(())
}

#[derive(Deserialize)]
struct Version {
    schema: String,
}

fn check(task_bytes: &[u8], stdin: impl io::Read) -> Value {
    let Ok(version) = serde_json::from_slice::<Version>(task_bytes) else {
        return Failure::Input("invalid task JSON or missing schema").json();
    };
    if version.schema != TASK_FORMAT {
        return Failure::Unsupported("unknown trusted task schema").json();
    }
    let Ok(task) = serde_json::from_slice::<Task>(task_bytes) else {
        return Failure::Input("malformed task fields").json();
    };
    if let Err(error) = task.validate() {
        return error.json();
    }
    let Ok(packet) = serde_json::from_reader::<_, Packet>(stdin) else {
        return Failure::Input("malformed replay packet").json();
    };
    if packet.format != FORMAT {
        return Failure::Unsupported("unknown replay format").json();
    }
    let Some(raw_receipts) = packet.receipts.filter(|_| packet.extra.is_empty()) else {
        return Failure::Input("known replay version requires only format and receipts").json();
    };
    let Ok(receipts) = serde_json::from_str::<Vec<Box<RawValue>>>(raw_receipts.get()) else {
        return Failure::Input("expected an array of receipts").json();
    };
    let binding = task.binding();
    let answers: Vec<_> = receipts
        .iter()
        .map(|raw| {
            let Ok(receipt) = serde_json::from_str::<Receipt>(raw.get()) else {
                return Failure::Input("malformed typed receipt").json();
            };
            match replay(&task, &binding, &receipt) {
                Ok(()) => json!({"status":"Verified","outcome":receipt.outcome}),
                Err(error) => error.json(),
            }
        })
        .collect();
    json!({"status":"Verified","answers":answers})
}

fn main() -> Result<(), Box<dyn Error>> {
    let task = env::args_os()
        .nth(1)
        .ok_or("expected the trusted original task JSON path")?;
    let answer = check(&fs::read(task)?, io::stdin().lock());
    serde_json::to_writer(io::stdout().lock(), &answer)?;
    Ok(())
}
