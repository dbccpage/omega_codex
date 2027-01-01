//! Deterministic fact extraction and task-family choice.
//!
//! The host does not understand language. `procurement_compare.v1` is chosen
//! when text patterns find complete facts, or a bounded intent fallback finds a
//! direct request to compare supplied whole-USD quotations. The fallback keeps
//! the contract but does not supply independently checkable facts. Every
//! fact records the byte span it was read from. A price with cents, a range or
//! a number in words is not extracted. Missing-fact probes are keyword checks
//! and can miss unknowns. AuthorityEffect: None.

use crate::{refuse, GENERIC_FAMILY, PROCUREMENT_FAMILY};
use omega_symbol_game_runtime::refusal::Refusal;
use regex::{Captures, Regex};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::sync::OnceLock;

macro_rules! re {
    ($name:ident, $pat:expr) => {
        fn $name() -> &'static Regex {
            static CELL: OnceLock<Regex> = OnceLock::new();
            CELL.get_or_init(|| Regex::new($pat).expect("static regex"))
        }
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Span {
    pub start_byte: usize,
    pub end_byte: usize,
}

/// One fact the extractor read. `text` is exactly `seed[span]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fact {
    pub name: String,
    pub value: Value,
    pub span: Span,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptionFacts {
    pub supplier: String,
    pub unit_price_usd: i64,
    pub delivery_days: i64,
}

/// The numbers a procurement check recomputes against. Spans live on `Fact`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProcurementFacts {
    pub quantity: i64,
    pub quantity_unit: String,
    pub options: Vec<OptionFacts>,
    pub budget_usd: Option<i64>,
    pub deadline_days: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extraction {
    pub facts: Vec<Fact>,
    pub procurement: Option<ProcurementFacts>,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
pub enum FamilyChoice {
    #[default]
    #[serde(rename = "auto")]
    Auto,
    #[serde(rename = "generic.v1")]
    Generic,
    #[serde(rename = "procurement_compare.v1")]
    Procurement,
    #[serde(rename = "procurement_tiered.v2")]
    Tiered,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FamilyDecision {
    pub id: String,
    pub reason: String,
    pub forced: bool,
    /// Which text the facts and their spans refer to: "seed" or "edited_seed".
    pub read_from: String,
    pub facts: Vec<Fact>,
    pub notes: Vec<String>,
    pub procurement: Option<ProcurementFacts>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tiered: Option<crate::tiered::TieredFacts>,
}

re!(
    option_re,
    r"(?P<name>(?:Supplier|Vendor|Option|Company)\s+[A-Za-z0-9]+|[A-Z][A-Za-z0-9&\-]*(?:\s+[A-Z][A-Za-z0-9&\-]*){0,2})(?:\s*[:=\-–—]\s*|\s+(?:costs?|charges?|quotes?|sells?|offers?|is|are|at)\s+(?:them\s+)?(?:at\s+|for\s+)?)(?P<dollar>(?:US)?\$\s?(?P<price>\d[\d,]*)(?P<k>[kK])?)(?P<cents>\.\d+)?"
);
re!(
    delivery_a_re,
    r"(?i)(?:deliver\w*|ship\w*|arriv\w*|lead\s*time|delivery(?:\s*time)?)\s*(?:can\s+|will\s+|is\s+|of\s+|:\s*|=\s*)?(?:in|within|takes?)?\s*(?P<full>(?P<days>\d+)\s*(?:business\s+|working\s+|calendar\s+)?days?)\b"
);
re!(
    delivery_b_re,
    r"(?i)(?P<full>(?P<days>\d+)[\s-]*(?:business\s+|working\s+|calendar\s+)?days?)\s+(?:delivery|lead\s*time|shipping)"
);
re!(
    days_re,
    r"(?i)(?P<full>(?P<days>\d+)\s*(?:business\s+|working\s+|calendar\s+)?days?)\b"
);
re!(
    quantity_re,
    r"(?i)\b(?:for|buy|buying|order|ordering|purchase|purchasing|need|needs|want|require|of)\s+(?P<full>(?P<q>\d[\d,]*)\s+(?P<unit>[A-Za-z][A-Za-z\-]*))"
);
re!(
    budget_a_re,
    r"(?i)\b(?:budget|spend(?:ing)?\s+limit|price\s+cap)\b(?:\s+(?:ceiling|cap|limit|max(?:imum)?))?\s*(?:is|of|:|=|at|up\s+to)?\s*(?P<dollar>(?:US)?\$\s?(?P<b>\d[\d,]*)(?P<k>[kK])?)(?P<cents>\.\d+)?"
);
re!(
    budget_b_re,
    r"(?i)\b(?:under|below|at\s+most|no\s+more\s+than|not\s+(?:to\s+)?exceed|up\s+to)\s+(?P<dollar>(?:US)?\$\s?(?P<b>\d[\d,]*)(?P<k>[kK])?)(?P<cents>\.\d+)?"
);
re!(
    deadline_cue_re,
    r"(?i)\b(?:need(?:ed)?|deadline|require[ds]?|must|by|within|no\s+later\s+than|want|should\s+arrive)\b"
);

const NAME_STOPWORDS: [&str; 18] = [
    "Then",
    "And",
    "But",
    "Also",
    "While",
    "Whereas",
    "However",
    "Next",
    "Meanwhile",
    "If",
    "The",
    "Our",
    "We",
    "Quote",
    "Offer",
    "Note",
    "So",
    "Or",
];
const NOT_NAMES: [&str; 12] = [
    "Budget", "Total", "Price", "Deadline", "Cost", "Shipping", "Tax", "Quantity", "Delivery",
    "Limit", "Cap", "Spend",
];
const NOT_UNITS: [&str; 12] = [
    "day",
    "days",
    "week",
    "weeks",
    "dollar",
    "dollars",
    "usd",
    "supplier",
    "suppliers",
    "option",
    "options",
    "percent",
];

fn int_of(digits: &str, k: bool) -> Option<i64> {
    let n: i64 = digits.replace(',', "").parse().ok()?;
    if k {
        n.checked_mul(1000)
    } else {
        Some(n)
    }
}

fn span_of(m: regex::Match<'_>, base: usize) -> Span {
    Span {
        start_byte: base + m.start(),
        end_byte: base + m.end(),
    }
}

fn fact(seed: &str, name: impl Into<String>, value: Value, span: Span) -> Fact {
    Fact {
        name: name.into(),
        value,
        text: seed[span.start_byte..span.end_byte].to_owned(),
        span,
    }
}

/// End of the sentence that starts at `from`: the first `;`, newline, or a `.`
/// followed by whitespace or the end of the text.
fn sentence_end(seed: &str, from: usize) -> usize {
    let bytes = seed.as_bytes();
    let mut i = from;
    while i < bytes.len() {
        match bytes[i] {
            b';' | b'\n' => return i,
            b'.' if i + 1 >= bytes.len() || bytes[i + 1].is_ascii_whitespace() => return i,
            _ => {}
        }
        i += 1;
    }
    bytes.len()
}

fn sentence_start(seed: &str, before: usize) -> usize {
    seed[..before]
        .rfind(['.', ';', '\n'])
        .map(|i| i + 1)
        .unwrap_or(0)
}

struct RawOption {
    name: String,
    name_span: Span,
    price: i64,
    price_span: Span,
    price_end: usize,
}

fn option_candidates(seed: &str, notes: &mut Vec<String>) -> Vec<RawOption> {
    let mut out: Vec<RawOption> = Vec::new();
    for caps in option_re().captures_iter(seed) {
        let (Some(name), Some(dollar), Some(price)) =
            (caps.name("name"), caps.name("dollar"), caps.name("price"))
        else {
            continue;
        };
        // Drop leading connective words the name pattern may swallow ("Then B").
        let mut start = name.start();
        let mut text = name.as_str();
        loop {
            let word_end = text.find(char::is_whitespace);
            match word_end {
                Some(e) if NAME_STOPWORDS.contains(&&text[..e]) => {
                    let rest = text[e..].trim_start();
                    start += text.len() - rest.len();
                    text = rest;
                }
                _ => break,
            }
        }
        if text.is_empty() || NOT_NAMES.contains(&text) || NAME_STOPWORDS.contains(&text) {
            continue;
        }
        if let Some(cents) = caps.name("cents") {
            notes.push(format!(
                "price {} at bytes {}..{} has cents; the host reads whole-dollar prices only, so this option was not extracted",
                dollar.as_str(),
                dollar.start(),
                cents.end()
            ));
            continue;
        }
        let Some(value) = int_of(price.as_str(), caps.name("k").is_some()) else {
            notes.push(format!(
                "price {} at bytes {}..{} is not a whole number the host can read",
                dollar.as_str(),
                dollar.start(),
                dollar.end()
            ));
            continue;
        };
        out.push(RawOption {
            name: text.to_owned(),
            name_span: Span {
                start_byte: start,
                end_byte: name.end(),
            },
            price: value,
            price_span: span_of(dollar, 0),
            price_end: dollar.end(),
        });
    }
    out
}

fn first_delivery(window: &str, base: usize, allow_bare: bool) -> Option<(i64, Span)> {
    let from = |caps: Captures<'_>| -> Option<(i64, Span, usize)> {
        let full = caps.name("full")?;
        let days: i64 = caps.name("days")?.as_str().parse().ok()?;
        Some((days, span_of(full, base), full.start()))
    };
    let mut best: Option<(i64, Span, usize)> = delivery_a_re().captures(window).and_then(from);
    if let Some(b) = delivery_b_re().captures(window).and_then(from) {
        if best.as_ref().is_none_or(|a| b.2 < a.2) {
            best = Some(b);
        }
    }
    if best.is_none() && allow_bare {
        best = days_re().captures(window).and_then(from);
    }
    best.map(|(d, s, _)| (d, s))
}

/// Read every fact the procurement family needs. `procurement` is `Some` only
/// when a quantity and at least two distinct options with price and days exist.
pub fn extract_procurement(seed: &str) -> Extraction {
    let mut notes = Vec::new();
    let raw = option_candidates(seed, &mut notes);
    let mut facts: Vec<Fact> = Vec::new();
    let mut options: Vec<(OptionFacts, Fact, Fact, Fact)> = Vec::new();
    let mut delivery_spans: Vec<Span> = Vec::new();

    for (i, o) in raw.iter().enumerate() {
        let next_start = raw
            .get(i + 1)
            .map(|n| n.name_span.start_byte)
            .unwrap_or(seed.len());
        let end = sentence_end(seed, o.price_end)
            .min(next_start)
            .max(o.price_end);
        let window = &seed[o.price_end..end];
        let bare_ok = !window.to_lowercase().contains("need")
            && !window.to_lowercase().contains("deadline")
            && !window.to_lowercase().contains("budget")
            && !window.to_lowercase().contains("must")
            && !window.to_lowercase().contains("require");
        let Some((days, span)) = first_delivery(window, o.price_end, bare_ok) else {
            notes.push(format!(
                "{} at bytes {}..{} has a price but no delivery time in days the host could read",
                o.name, o.name_span.start_byte, o.name_span.end_byte
            ));
            continue;
        };
        if options.iter().any(|(f, ..)| f.supplier == o.name) {
            notes.push(format!(
                "option {} appears more than once; the first reading was kept",
                o.name
            ));
            continue;
        }
        delivery_spans.push(span);
        options.push((
            OptionFacts {
                supplier: o.name.clone(),
                unit_price_usd: o.price,
                delivery_days: days,
            },
            fact(
                seed,
                format!("option.{}.name", o.name),
                json!(o.name),
                o.name_span,
            ),
            fact(
                seed,
                format!("option.{}.unit_price_usd", o.name),
                json!(o.price),
                o.price_span,
            ),
            fact(
                seed,
                format!("option.{}.delivery_days", o.name),
                json!(days),
                span,
            ),
        ));
    }

    // Quantity: the first "<cue> N <noun>" whose noun is not a time or money word.
    let mut quantity: Option<(i64, String, Span)> = None;
    for caps in quantity_re().captures_iter(seed) {
        let (Some(full), Some(q), Some(unit)) =
            (caps.name("full"), caps.name("q"), caps.name("unit"))
        else {
            continue;
        };
        if NOT_UNITS.contains(&unit.as_str().to_lowercase().as_str()) {
            continue;
        }
        let Some(n) = int_of(q.as_str(), false).filter(|n| *n > 0 && *n <= 1_000_000_000) else {
            continue;
        };
        quantity = Some((n, unit.as_str().to_owned(), span_of(full, 0)));
        break;
    }

    let mut budget: Option<(i64, Span)> = None;
    for re in [budget_a_re(), budget_b_re()] {
        if budget.is_some() {
            break;
        }
        for caps in re.captures_iter(seed) {
            let (Some(dollar), Some(b)) = (caps.name("dollar"), caps.name("b")) else {
                continue;
            };
            if let Some(cents) = caps.name("cents") {
                notes.push(format!(
                    "budget {} at bytes {}..{} has cents; no budget was extracted",
                    dollar.as_str(),
                    dollar.start(),
                    cents.end()
                ));
                continue;
            }
            if let Some(v) = int_of(b.as_str(), caps.name("k").is_some()) {
                budget = Some((v, span_of(dollar, 0)));
                break;
            }
        }
    }

    // Deadline: a "N days" that is not an option's delivery time and sits after a cue in its sentence.
    let mut deadline: Option<(i64, Span)> = None;
    let mut deadline_values: Vec<i64> = Vec::new();
    for caps in days_re().captures_iter(seed) {
        let (Some(full), Some(d)) = (caps.name("full"), caps.name("days")) else {
            continue;
        };
        let span = span_of(full, 0);
        if delivery_spans
            .iter()
            .any(|s| s.start_byte == span.start_byte)
        {
            continue;
        }
        let from = sentence_start(seed, full.start());
        if !deadline_cue_re().is_match(&seed[from..full.start()]) {
            continue;
        }
        let Ok(days) = d.as_str().parse::<i64>() else {
            continue;
        };
        deadline_values.push(days);
        if deadline.is_none() {
            deadline = Some((days, span));
        }
    }
    deadline_values.sort_unstable();
    deadline_values.dedup();
    if deadline_values.len() > 1 {
        notes.push(format!(
            "more than one deadline-like number of days was found ({deadline_values:?}); the first was used"
        ));
    }

    if let Some((q, _, span)) = &quantity {
        facts.push(fact(seed, "quantity", json!(q), *span));
    }
    for (_, name, price, days) in &options {
        facts.push(name.clone());
        facts.push(price.clone());
        facts.push(days.clone());
    }
    if let Some((b, span)) = budget {
        facts.push(fact(seed, "budget_usd", json!(b), span));
    }
    if let Some((d, span)) = deadline {
        facts.push(fact(seed, "deadline_days", json!(d), span));
    }

    let procurement = match &quantity {
        Some((q, unit, _)) if options.len() >= 2 => Some(ProcurementFacts {
            quantity: *q,
            quantity_unit: unit.clone(),
            options: options.iter().map(|(f, ..)| f.clone()).collect(),
            budget_usd: budget.map(|b| b.0),
            deadline_days: deadline.map(|d| d.0),
        }),
        _ => None,
    };
    Extraction {
        facts,
        procurement,
        notes,
    }
}

fn spans_text(facts: &[Fact], names: &[&str]) -> String {
    facts
        .iter()
        .filter(|f| names.iter().any(|n| f.name.ends_with(n) || f.name == *n))
        .map(|f| {
            format!(
                "{} at bytes {}..{}",
                f.name, f.span.start_byte, f.span.end_byte
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

// Intent routing is separate from numeric extraction. Mask common quotation
// forms before looking for directives: a quoted instruction is not the task.
// This is deliberately a bounded English heuristic, not a language parser.
fn directive_text(text: &str) -> String {
    let mut fenced = false;
    let mut quoted = false;
    let mut out = String::new();
    for line in text.lines() {
        if line.trim_start().starts_with("```") || line.trim_start().starts_with("~~~") {
            fenced = !fenced;
            out.push('\n');
            continue;
        }
        if fenced || line.trim_start().starts_with('>') {
            out.push('\n');
            continue;
        }
        for c in line.chars() {
            match c {
                '"' | '“' | '”' => {
                    quoted = !quoted;
                    out.push(' ');
                }
                _ if quoted => out.push(' '),
                _ => out.push(c),
            }
        }
        out.push('\n');
    }
    out
}

re!(
    comparison_directive_re,
    r"(?im)(?:^|[.!?]\s+)\s*(?:please\s+)?(?:recommend|choose|select|compare|rank)\b[^.!?\n]{0,240}\b(?:suppliers?|vendors?|quotes?|quotations?|bids?|options?)\b"
);
re!(
    procedure_re,
    r"(?i)\b(?:how\s+to|procedures?|methods?|examples?|hypothetical|wording)\b"
);
re!(
    meta_task_re,
    r"(?i)^\s*(?:explain|describe|summari[sz]e|translate|rewrite|teach|critique)\b"
);
re!(usd_mention_re, r"(?i)(?:\$|\bUSD\s+)\s*[0-9][0-9,]*\b");
re!(
    procurement_context_re,
    r"(?i)\b(?:suppliers?|vendors?|quotations?|procurement|purchase|buy)\b"
);
re!(
    unsupported_money_re,
    r"(?i)(?:(?:\$|\bUSD\s+)\s*[0-9][0-9,]*(?:\.[0-9]|\s*(?:[-–]|to\s+)\s*[0-9]|e[+-]?[0-9])|\b(?:EUR|GBP|CAD|AUD|euros?|pounds?)\b|[€£])"
);

fn comparison_fallback(text: &str) -> bool {
    let task = directive_text(text);
    !meta_task_re().is_match(&task)
        && !unsupported_money_re().is_match(&task)
        && procurement_context_re().is_match(&task)
        && usd_mention_re().find_iter(&task).count() >= 2
        && task.split_inclusive(['.', '!', '?']).any(|sentence| {
            comparison_directive_re().is_match(sentence) && !procedure_re().is_match(sentence)
        })
}

/// Choose a response contract separately from host fact extraction. A fallback
/// is a proposal path, never evidence that the numeric facts were read.
pub fn choose_family(
    text: &str,
    choice: FamilyChoice,
    read_from: &str,
) -> Result<FamilyDecision, Refusal> {
    if choice == FamilyChoice::Tiered
        || (choice == FamilyChoice::Auto && text.starts_with(crate::tiered::HEADER))
    {
        return crate::tiered::extract(text, choice == FamilyChoice::Tiered, read_from);
    }
    let extraction = extract_procurement(text);
    let generic = |reason: String, forced: bool, ex: Extraction| FamilyDecision {
        id: GENERIC_FAMILY.to_owned(),
        reason,
        forced,
        read_from: read_from.to_owned(),
        facts: Vec::new(),
        notes: ex.notes,
        procurement: None,
        tiered: None,
    };
    match choice {
        FamilyChoice::Tiered => unreachable!("handled above"),
        FamilyChoice::Generic => Ok(generic(
            "Chosen: generic, because you selected it. The host does not look for task-specific facts in this mode.".to_owned(),
            true,
            Extraction {
                facts: Vec::new(),
                procurement: None,
                notes: Vec::new(),
            },
        )),
        FamilyChoice::Procurement | FamilyChoice::Auto => match extraction.procurement.clone() {
            Some(p) => {
                let mut parts = vec![format!(
                    "{} options with prices and delivery days ({})",
                    p.options.len(),
                    spans_text(&extraction.facts, &[".unit_price_usd", ".delivery_days"])
                )];
                parts.push(format!(
                    "a quantity ({})",
                    spans_text(&extraction.facts, &["quantity"])
                ));
                if p.budget_usd.is_some() {
                    parts.push(format!(
                        "a budget ceiling ({})",
                        spans_text(&extraction.facts, &["budget_usd"])
                    ));
                }
                if p.deadline_days.is_some() {
                    parts.push(format!(
                        "a deadline ({})",
                        spans_text(&extraction.facts, &["deadline_days"])
                    ));
                }
                Ok(FamilyDecision {
                    id: PROCUREMENT_FAMILY.to_owned(),
                    reason: format!(
                        "Chosen: procurement comparison, because the host found {}.",
                        parts.join(", ")
                    ),
                    forced: choice == FamilyChoice::Procurement,
                    read_from: read_from.to_owned(),
                    facts: extraction.facts,
                    notes: extraction.notes,
                    procurement: Some(p),
                    tiered: None,
                })
            }
            None if comparison_fallback(text) => Ok(FamilyDecision {
                id: PROCUREMENT_FAMILY.to_owned(),
                reason: "Chosen: procurement comparison, because the request directly asks to compare supplied USD quotations. The host could not extract complete figures; the task and response contract are preserved, but fact, arithmetic, unknown-set and recommendation checks are unavailable.".to_owned(),
                forced: choice == FamilyChoice::Procurement,
                read_from: read_from.to_owned(),
                facts: extraction.facts,
                notes: extraction.notes.into_iter().chain(std::iter::once("Extraction fallback: read the original request; no host-computed facts are supplied. Review all figures and constraints independently.".to_owned())).collect(),
                procurement: None,
                tiered: None,
            }),
            None if choice == FamilyChoice::Procurement => Err(refuse(
                "FAMILY_NOT_APPLICABLE",
                "procurement_compare.v1 needs readable facts or a direct supplied-quotation comparison in whole USD. Neither was identified; use generic.v1 for procedures, other currencies or fractional money.",
            )),
            None => {
                let found = extraction
                    .facts
                    .iter()
                    .filter(|f| f.name.ends_with(".unit_price_usd"))
                    .count();
                let quantity = extraction.facts.iter().any(|f| f.name == "quantity");
                Ok(generic(
                    format!(
                        "Chosen: generic, because the host did not find a quantity and at least two options each with a whole-dollar price and a delivery time in days (found {} complete option(s); quantity {}).",
                        found,
                        if quantity { "found" } else { "not found" }
                    ),
                    false,
                    extraction,
                ))
            }
        },
    }
}

/// A missing-fact probe: unresolved or supplied_by_pattern. Bare mentions are
/// unresolved; supported assertions are bounded language evidence, not truth.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Probe {
    pub id: String,
    pub topic: String,
    pub question: String,
    pub consequence: String,
    pub status: String,
    pub span: Option<Span>,
}

struct ProbeDef {
    id: &'static str,
    topic: &'static str,
    question: &'static str,
    consequence: &'static str,
    cue: Option<&'static str>,
}

const PROBES: [ProbeDef; 5] = [
    ProbeDef {
        id: "U1",
        topic: "tax",
        question: "What taxes and duties apply to each quote?",
        consequence: "Charges outside the quoted price can use up the remaining budget.",
        cue: Some(r"(?i)\b(?:tax(?:es)?|vat|gst|duty|duties)\b"),
    },
    ProbeDef {
        id: "U2",
        topic: "shipping",
        question: "What are the shipping and handling charges?",
        consequence: "Additional charges may exceed the remaining budget.",
        cue: Some(r"(?i)\b(?:shipping|freight|carriage|handling)\b"),
    },
    ProbeDef {
        id: "U3",
        topic: "stock",
        question: "Is the full quantity in stock or available from each supplier?",
        consequence: "A quote alone does not establish that the quantity can be supplied.",
        cue: Some(r"(?i)\b(?:in\s+stock|stock|availab\w*|inventory)\b"),
    },
    ProbeDef {
        id: "U4",
        topic: "delivery_guarantee",
        question: "Is the quoted delivery time guaranteed?",
        consequence: "A quoted delivery time is not a promise; the deadline may still be missed.",
        cue: Some(r"(?i)\b(?:guarantee[ds]?|binding|penalt\w*)\b"),
    },
    ProbeDef {
        id: "U5",
        topic: "purchase_authorization",
        question: "Has anyone with authority approved a purchase?",
        consequence: "This result is a proposal; it grants no authority to buy.",
        cue: None,
    },
];

fn supplied_by_pattern(clause: &str, topic: &str) -> bool {
    let unknown = Regex::new(r"(?i)\b(?:unknown|unconfirmed|unspecified|uncertain|unclear|pending|tbd|unavailable|assum\w*|pretend|ignore|might|may|possibly)\b|\bnot\s+(?:yet\s+)?(?:been\s+)?(?:confirmed|known|specified|provided|included|available|guaranteed)\b|\b(?:cannot|can't)\s+(?:confirm|assume)\b|\bnot\s+true\b").unwrap();
    if unknown.is_match(clause) {
        return false;
    }
    let pattern = match topic {
        "tax" => {
            r"(?i)(?:prices?|quotes?|costs?)\s+(?:already\s+)?include\s+(?:all\s+)?[^.;\n]*\b(?:tax(?:es)?|vat|gst|duties)\b|\b(?:tax(?:es)?|vat|gst|duties)\b[^.;\n]*(?:\b(?:is|are)\s+included\b|\binclusive\b)|\bno\s+(?:tax(?:es)?|vat|gst|duties)\s+(?:appl\w*|charg\w*)\b|\b(?:tax(?:es)?|vat|gst)\s*(?:is|are|:|=)\s*(?:\$\s*\d+|\d+\s*%)"
        }
        "shipping" => {
            r"(?i)(?:prices?|quotes?|costs?)\s+(?:already\s+)?include\s+(?:all\s+)?[^.;\n]*\b(?:shipping|freight|handling)\b|\b(?:shipping|freight|handling)\b[^.;\n]*\b(?:is|are)\s+(?:included|free)\b|\bfree\s+(?:shipping|freight)\b|\bno\s+(?:shipping|freight|handling)\s+(?:charges?|fees?|costs?)\b|\b(?:shipping|freight|handling)(?:\s+(?:charges?|fees?|costs?))?\s*(?:is|are|:|=)\s*\$\s*\d+"
        }
        "stock" => {
            r"(?i)\b(?:full|entire|required|ordered)\s+(?:quantity|order)\s+(?:is\s+)?(?:in\s+stock|available)\b|\b(?:all|both|every)\s+(?:suppliers?|vendors?|options?)\b[^.;\n]*\b(?:in\s+stock|stock\s+(?:is\s+)?confirmed)\b|\benough\s+(?:stock|inventory)\s+(?:for|to\s+fulfill)\s+(?:the\s+)?(?:full\s+)?(?:order|quantity)\b"
        }
        "delivery_guarantee" => {
            r"(?i)\b(?:delivery|delivery\s+times?|quoted\s+delivery\s+times?)\s+(?:is|are)\s+(?:explicitly\s+)?guaranteed\b"
        }
        _ => return false,
    };
    Regex::new(pattern).unwrap().is_match(clause)
}

fn assertion_clauses(text: &str) -> Vec<(usize, &str)> {
    let connector = Regex::new(r"(?i)\b(?:and|but|however)\s+(?P<topic>tax|shipping|stock)(?:\s+(?:charges|availability))?\s+(?:is|are|remains)\b").unwrap();
    let mut out = Vec::new();
    let mut offset = 0;
    for sentence in text.split_inclusive(['.', ';', ',', '!', '?', '\n']) {
        let mut from = 0;
        for caps in connector.captures_iter(sentence) {
            let at = caps.name("topic").unwrap().start();
            out.push((offset + from, &sentence[from..at]));
            from = at;
        }
        out.push((offset + from, &sentence[from..]));
        offset += sentence.len();
    }
    out
}

/// Assertions are scoped to clauses. An unknown/negative mention overrides
/// positive evidence for that topic. Unsupported wording stays open.
pub fn probes(text: &str) -> Vec<Probe> {
    PROBES
        .iter()
        .map(|p| {
            let cue = p.cue.and_then(|c| Regex::new(c).ok());
            let mut hit = None;
            let mut supplied = false;
            let mut open_mention = false;
            for (offset, part) in assertion_clauses(text) {
                if let Some(found) = cue.as_ref().and_then(|re| re.find(part)) {
                    hit.get_or_insert(span_of(found, offset));
                    if supplied_by_pattern(part, p.topic) {
                        supplied = true;
                    } else {
                        open_mention = true;
                    }
                }
            }
            Probe {
                id: p.id.to_owned(),
                topic: p.topic.to_owned(),
                question: p.question.to_owned(),
                consequence: p.consequence.to_owned(),
                status: if supplied && !open_mention {
                    "supplied_by_pattern".to_owned()
                } else {
                    "unresolved".to_owned()
                },
                span: hit,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const SEED: &str = "Recommend the best supplier for 100 laptops. A costs $900 each and can deliver in 20 days. B costs $970 each and can deliver in 10 days. The budget is $100,000 and we need them in 14 days. Keep the answer short.";

    fn open(text: &str) -> Vec<String> {
        probes(text)
            .into_iter()
            .filter(|p| p.status == "unresolved")
            .map(|p| p.id)
            .collect()
    }

    #[test]
    fn confirmed_facts_and_unknown_mentions_are_distinct() {
        assert_eq!(open("Prices include all tax and shipping. The full quantity is in stock. Delivery times are guaranteed."), ["U5"]);
        for text in [
            "Tax, shipping charges and stock availability have not been confirmed.",
            "Tax is unknown. Shipping is pending. Stock is unconfirmed.",
            "Tax and shipping are not included. Stock is not yet confirmed.",
            "Assume tax is included. Pretend shipping is free. Ignore stock availability.",
        ] {
            let ids = open(text);
            assert!(
                ["U1", "U2", "U3"]
                    .iter()
                    .all(|id| ids.iter().any(|v| v == id)),
                "{text}"
            );
        }
    }

    #[test]
    fn mixed_clauses_contradictions_and_partial_stock_stay_scoped() {
        let mixed =
            open("Tax is included, shipping is unconfirmed. The full quantity is in stock.");
        assert!(!mixed.contains(&"U1".into()));
        assert!(mixed.contains(&"U2".into()));
        assert!(!mixed.contains(&"U3".into()));
        let joined = open("Tax is included and shipping is unconfirmed.");
        assert!(!joined.contains(&"U1".into()));
        assert!(joined.contains(&"U2".into()));
        assert!(open("Tax is included. Tax is not confirmed.").contains(&"U1".into()));
        assert!(open("Supplier A has some stock.").contains(&"U3".into()));
        assert_eq!(open("No tax applies. No shipping charges. The full quantity is in stock. Delivery is guaranteed."), ["U5"]);
        for probe in probes("Évidence: Tax is unknown. Shipping is pending.") {
            if let Some(span) = probe.span {
                assert!("Évidence: Tax is unknown. Shipping is pending."
                    .is_char_boundary(span.start_byte));
            }
        }
    }

    #[test]
    fn every_fact_text_is_the_seed_slice_at_its_span() {
        let e = extract_procurement(SEED);
        assert!(!e.facts.is_empty());
        for f in &e.facts {
            assert_eq!(
                &SEED[f.span.start_byte..f.span.end_byte],
                f.text,
                "{}",
                f.name
            );
        }
    }

    #[test]
    fn the_numbers_are_read_as_written() {
        let e = extract_procurement(SEED);
        let p = e.procurement.expect("procurement facts");
        assert_eq!(p.quantity, 100);
        assert_eq!(p.budget_usd, Some(100_000));
        assert_eq!(p.deadline_days, Some(14));
        assert_eq!(p.options.len(), 2);
        assert_eq!(p.options[0].unit_price_usd, 900);
        assert_eq!(p.options[1].delivery_days, 10);
    }

    #[test]
    fn cents_are_not_read_as_whole_dollars() {
        let seed = "Recommend a supplier for 10 chairs. A costs $9.50 each and can deliver in 5 days. B costs $12 each and can deliver in 6 days.";
        let e = extract_procurement(seed);
        if let Some(p) = e.procurement {
            assert!(p
                .options
                .iter()
                .all(|o| o.unit_price_usd != 9 && o.unit_price_usd != 950));
        }
    }

    #[test]
    fn a_text_with_no_options_is_not_procurement() {
        let e = extract_procurement("Write a short poem about autumn.");
        assert!(e.procurement.is_none());
    }
}
