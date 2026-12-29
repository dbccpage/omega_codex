//! Bounded, line-oriented quotation contract. USD decimals are parsed exactly
//! into cents; thresholds are all-units, never marginal or an invitation to
//! order extra stock. Unsupported/duplicate lines refuse rather than guessing.
use crate::extract::{Fact, FamilyDecision, Span};
use crate::{refuse, Refusal};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

pub const FAMILY: &str = "procurement_tiered.v2";
pub const HEADER: &str = "Tiered quotation comparison v2.";
pub const CONTRACT_RULES: &str = "\nTiered calculation rules (apply to every arm):\n- effective_hard_latest_days = minimum of ALL Hard latest delivery days. Ignore every Preferred latest delivery when computing this minimum.\n- deadline_met_by_quote = (quoted_delivery_days <= effective_hard_latest_days). Equality meets the deadline.\n- Convert the budget and selected unit price from dollars to exact integer US cents; quoted_subtotal_cents = quantity * unit_price_cents.\n- subtotal_within_budget = (quoted_subtotal_cents <= budget_cents). Equality meets the budget; even one cent above does not.\n- Both flags must be true for a feasible quote. Infer no missing financial facts.\n";
pub const POLICY: &str = "Order exactly the requested quantity; do not buy extra. All-units tiers: use the price at the largest minimum quantity not exceeding the order, for every unit. Every hard latest delivery binds; preferred dates are soft and cannot override hard limits. Recommend the cheapest feasible supplier; ties are allowed. Quoted subtotal excludes unresolved tax and shipping. No purchase is authorized. In every JSON supplier field, copy the entire label before | verbatim, including the word Supplier and its suffix.";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tier {
    pub minimum_quantity: i64,
    pub unit_price_cents: i64,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Quote {
    pub supplier: String,
    pub tiers: Vec<Tier>,
    pub delivery_days: i64,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TieredFacts {
    pub quantity: i64,
    pub budget_cents: i64,
    pub hard_latest_days: Vec<i64>,
    pub preferred_latest_days: Vec<i64>,
    pub options: Vec<Quote>,
}

/// Unit-neutral checker view; never serialized as whole dollars.
pub(crate) struct Comparison {
    pub quantity: i64,
    pub budget: Option<i64>,
    pub deadline_days: Option<i64>,
    pub options: Vec<ComparedOption>,
    pub price_key: &'static str,
    pub subtotal_key: &'static str,
}
pub(crate) struct ComparedOption {
    pub supplier: String,
    pub unit_price: i64,
    pub delivery_days: i64,
    pub tier: Option<i64>,
}
impl FamilyDecision {
    pub(crate) fn comparison(&self) -> Option<Comparison> {
        if let Some(t) = &self.tiered {
            // Stored values can be malformed even though extraction validates
            // the seed. Fail closed instead of panicking on a missing tier.
            if t.quantity <= 0
                || t.budget_cents < 0
                || !(2..=8).contains(&t.options.len())
                || t.hard_latest_days.is_empty()
                || t.hard_latest_days.iter().any(|d| *d <= 0)
            {
                return None;
            }
            let mut options = Vec::new();
            let mut names = std::collections::BTreeSet::new();
            for q in &t.options {
                let thresholds: std::collections::BTreeSet<_> =
                    q.tiers.iter().map(|x| x.minimum_quantity).collect();
                if q.tiers.len() > 10
                    || q.supplier.trim().is_empty()
                    || !names.insert(&q.supplier)
                    || q.delivery_days <= 0
                    || thresholds.len() != q.tiers.len()
                    || q.tiers
                        .iter()
                        .any(|x| x.minimum_quantity <= 0 || x.unit_price_cents < 0)
                {
                    return None;
                }
                let tier = q
                    .tiers
                    .iter()
                    .filter(|x| x.minimum_quantity <= t.quantity)
                    .max_by_key(|x| x.minimum_quantity)?;
                options.push(ComparedOption {
                    supplier: q.supplier.clone(),
                    unit_price: tier.unit_price_cents,
                    delivery_days: q.delivery_days,
                    tier: Some(tier.minimum_quantity),
                });
            }
            return Some(Comparison {
                quantity: t.quantity,
                budget: Some(t.budget_cents),
                deadline_days: t.hard_latest_days.iter().copied().min(),
                options,
                price_key: "unit_price_cents",
                subtotal_key: "quoted_subtotal_cents",
            });
        }
        self.procurement.as_ref().map(|p| Comparison {
            quantity: p.quantity,
            budget: p.budget_usd,
            deadline_days: p.deadline_days,
            options: p
                .options
                .iter()
                .map(|q| ComparedOption {
                    supplier: q.supplier.clone(),
                    unit_price: q.unit_price_usd,
                    delivery_days: q.delivery_days,
                    tier: None,
                })
                .collect(),
            price_key: "unit_price_usd",
            subtotal_key: "quoted_subtotal_usd",
        })
    }
}

fn integer(s: &str) -> Option<i64> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    s.parse::<i64>().ok().filter(|v| *v > 0)
}
fn dollars(s: &str) -> Option<i64> {
    let (whole, fraction) = s.strip_prefix('$')?.split_once('.')?;
    if whole.is_empty()
        || !whole.bytes().all(|c| c.is_ascii_digit())
        || fraction.len() != 2
        || !fraction.bytes().all(|c| c.is_ascii_digit())
    {
        return None;
    }
    whole
        .parse::<i64>()
        .ok()?
        .checked_mul(100)?
        .checked_add(fraction.parse().ok()?)
}
fn days(line: &str, prefix: &str) -> Option<i64> {
    integer(line.strip_prefix(prefix)?.strip_suffix(" days.")?)
}

pub fn extract(text: &str, forced: bool, read_from: &str) -> Result<FamilyDecision, Refusal> {
    let invalid = || {
        refuse("TIERED_INPUT_UNSUPPORTED", "Tiered v2 requires its exact line grammar, policy, positive quantity, one cent-denominated budget, unique suppliers and tiers, and at least one hard deadline. Unsupported or duplicate input was not interpreted.")
    };
    if !text.starts_with(&format!("{HEADER}\n")) {
        return Err(invalid());
    }
    let mut quantity = None;
    let mut budget = None;
    let mut hard = Vec::new();
    let mut preferred = Vec::new();
    let mut options = Vec::<Quote>::new();
    let mut facts = Vec::new();
    let mut policy = false;
    let mut uncertainty = false;
    let mut offset = 0;
    for (index, line) in text.split_inclusive('\n').enumerate() {
        let clean = line.trim_end_matches('\n');
        let value: Value = if index == 0 {
            json!(HEADER)
        } else if clean == POLICY {
            if policy {
                return Err(invalid());
            }
            policy = true;
            json!(POLICY)
        } else if let Some(q) = clean
            .strip_prefix("Order quantity: ")
            .and_then(|s| s.strip_suffix(" units."))
        {
            if quantity.is_some() {
                return Err(invalid());
            }
            quantity = Some(integer(q).ok_or_else(invalid)?);
            json!({"quantity":quantity})
        } else if let Some(b) = clean
            .strip_prefix("Budget ceiling: ")
            .and_then(|s| s.strip_suffix('.'))
        {
            if budget.is_some() {
                return Err(invalid());
            }
            budget = Some(dollars(b).ok_or_else(invalid)?);
            json!({"budget_cents":budget})
        } else if let Some(d) = days(clean, "Hard latest delivery: ") {
            hard.push(d);
            json!({"hard_latest_days":d})
        } else if let Some(d) = days(clean, "Preferred latest delivery: ") {
            preferred.push(d);
            json!({"preferred_latest_days":d})
        } else if clean.starts_with("Supplier ") {
            let (name, rest) = clean
                .split_once(" | all-units tiers: ")
                .ok_or_else(invalid)?;
            if name.len() <= "Supplier ".len()
                || name.trim_end() != name
                || name.len() > 60
                || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b' ')
                || options.iter().any(|q| q.supplier == name)
            {
                return Err(invalid());
            }
            let (tiers, delivery) = rest.split_once(" | delivery: ").ok_or_else(invalid)?;
            let mut parsed = Vec::<Tier>::new();
            for pair in tiers.split(", ") {
                let (minimum, price) = pair.split_once('@').ok_or_else(invalid)?;
                let minimum_quantity = integer(minimum).ok_or_else(invalid)?;
                if parsed
                    .iter()
                    .any(|t| t.minimum_quantity == minimum_quantity)
                {
                    return Err(invalid());
                }
                parsed.push(Tier {
                    minimum_quantity,
                    unit_price_cents: dollars(price).ok_or_else(invalid)?,
                });
            }
            let delivery_days = integer(delivery.strip_suffix(" days.").ok_or_else(invalid)?)
                .ok_or_else(invalid)?;
            if parsed.is_empty() || parsed.len() > 10 {
                return Err(invalid());
            }
            let quote = Quote {
                supplier: name.to_owned(),
                tiers: parsed,
                delivery_days,
            };
            let v = json!(quote);
            options.push(quote);
            v
        } else if ["Tax is included.", "Tax is unresolved."]
            .iter()
            .any(|s| clean.starts_with(s))
        {
            if uncertainty || !["Tax is included. Shipping is included. The full quantity is in stock. Delivery times are guaranteed.", "Tax is unresolved. Shipping is included. The full quantity is in stock. Delivery times are guaranteed.", "Tax is included. Shipping is unresolved. The full quantity is in stock. Delivery times are guaranteed.", "Tax is unresolved. Shipping is unresolved. The full quantity is in stock. Delivery times are guaranteed."].contains(&clean) { return Err(invalid()); }
            uncertainty = true;
            json!(clean)
        } else {
            return Err(invalid());
        };
        facts.push(Fact {
            name: format!("tiered.line.{index}"),
            value,
            span: Span {
                start_byte: offset,
                end_byte: offset + clean.len(),
            },
            text: clean.to_owned(),
        });
        offset += line.len();
    }
    let quantity = quantity.ok_or_else(invalid)?;
    if !policy
        || !uncertainty
        || hard.is_empty()
        || hard.len() > 8
        || preferred.len() > 8
        || !(2..=8).contains(&options.len())
        || options
            .iter()
            .any(|q| !q.tiers.iter().any(|t| t.minimum_quantity <= quantity))
    {
        return Err(invalid());
    }
    Ok(FamilyDecision { id:FAMILY.into(), reason:"Exact tiered USD grammar: cents, all-units thresholds and binding deadline intersection read with byte spans. Other wording remains unsupported.".into(),
        forced, read_from:read_from.into(), facts, notes:vec!["Bounded extraction, not general language understanding. Tier selection is a deterministic normalization of supplied facts; no recommendation is supplied.".into()], procurement:None,
        tiered:Some(TieredFacts { quantity, budget_cents:budget.ok_or_else(invalid)?, hard_latest_days:hard, preferred_latest_days:preferred, options }) })
}

pub fn facts_block(
    t: &TieredFacts,
    unresolved: &[crate::prompts::Unresolved],
) -> Result<String, Refusal> {
    let family = FamilyDecision {
        id: FAMILY.into(),
        reason: String::new(),
        forced: false,
        read_from: String::new(),
        facts: vec![],
        notes: vec![],
        procurement: None,
        tiered: Some(t.clone()),
    };
    let p = family.comparison().ok_or_else(|| {
        refuse(
            "TIERED_INPUT_UNSUPPORTED",
            "invalid tier facts were not normalized",
        )
    })?;
    Ok(format!("\nHost normalization of supplied facts (not an answer; independently review the source spans):\n{}\nUnresolved IDs, exactly once each: {}.\nCompute subtotals, flags and the recommendation yourself.\n", json!({"quantity":p.quantity,"budget_cents":p.budget,"effective_hard_latest_days":p.deadline_days,"options":p.options.iter().map(|o| json!({"supplier":o.supplier,"unit_price_cents":o.unit_price,"applied_tier_min_quantity":o.tier,"quoted_delivery_days":o.delivery_days})).collect::<Vec<_>>()}), unresolved.iter().map(|u|u.id.as_str()).collect::<Vec<_>>().join(", ")))
}

/// Read only the validated assertion line: policy references to unresolved fees
/// do not assert that a fee is missing. Correct spans back to the original seed.
pub fn probes(text: &str) -> Vec<crate::extract::Probe> {
    let at = text.rfind("\nTax ").expect("validated assertion line") + 1;
    let assertion = text[at..].lines().next().expect("assertion line");
    let mut probes = crate::extract::probes(assertion);
    for p in &mut probes {
        if let Some(span) = &mut p.span {
            span.start_byte += at;
            span.end_byte += at;
        }
    }
    probes
}
