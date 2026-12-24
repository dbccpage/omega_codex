//! Symbol Game wire + renormalization + antibodies: thin glue only.
//!
//! [PROGRAM] Jeremy's framing: lift + Symbol Game wire + renormalization +
//! antibodies — the original "field theory over epistemic fiber bundles" /
//! symmetry breaking engine. A demand, potentially a report; find a primitive
//! difference, then remove the obstruction or build structure.
//!
//! No mathematics is implemented here. Canonical owners already exist in-tree
//! and are referenced, not copied or depended on (this crate is standalone,
//! no dependencies, MIT OR Apache-2.0; `src/omega_engine` is a 50-member
//! PolyForm-Noncommercial workspace):
//! - Symbol Game: `src/omega_engine/symbol_game` (+ `symbol_game_runtime`)
//! - Antibodies / immune: `src/omega_engine/epistemic_immune_system`,
//!   `src/omega_engine/pfp_immune`
//! - Lift: `src/omega_engine/lifts`
//! - Homology / category / higher category / linear algebra / quantum:
//!   `src/omega_engine/{homology,category_theory,higher_category_theory,
//!   linear_algebra,quantum_physics}`
//! - DDC tape: `code/rust/wdp/ddc` (single owner `omega_types::ddc_op::DdcOp`)
//! - Python host-checked rounds: PR #1598 `experiments/nvidia/omega_engine`
//!
//! Gap named: no owner inside `src/omega_engine_v0` for the packet wire,
//! the 3-layer discipline, demand-residual renormalization of model output,
//! or a failure-pattern antibody registry. That glue is this module.
//! [SYNTHETIC] Fake provider only. No live model call, no research claim.
//! AuthorityEffect is None. Synthetic closure never implies live research.

use std::collections::BTreeMap;

/// Maximum symbol layers before coherence is lost. [PROGRAM] Jeremy's
/// bound (derivative-of-derivative noise rationale), enforced as policy,
/// not proved here. Past it, the lawful route is the English shell.
pub const MAX_LAYERS: u8 = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Layer 4+ symbol rewriting. Route: English shell wrapper.
    LayerLimit { attempted: u8 },
    /// Residual on the protected demand did not close.
    ResidualOpen { missing: Vec<String>, mismatched: Vec<String> },
    /// A registered antibody matched. Never silent retry.
    Antibody { name: String, route: Route },
    Malformed { line: String },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Refuse,
    Repair,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub args: String,
}

/// One wire edge. `A4>B3`: relation symbol is already a graph edge;
/// weights are exact integers. Semantics of `>`/`!=`/`->` is a choice
/// declared by the packet, not ontology.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edge {
    pub from: String,
    pub from_w: Option<i64>,
    pub rel: String,
    pub to: String,
    pub to_w: Option<i64>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Packet {
    pub fields: Vec<Field>,
    pub edges: Vec<Edge>,
    /// Demand tokens such as `>QED>` or `P`, nested in the wire.
    pub demands: Vec<String>,
}

fn parse_node(s: &str) -> (String, Option<i64>) {
    let cut = s.find(|c: char| c.is_ascii_digit() || c == '-');
    match cut {
        Some(i) if i > 0 => match s[i..].parse::<i64>() {
            Ok(w) => (s[..i].to_string(), Some(w)),
            Err(_) => (s.to_string(), None),
        },
        _ => (s.to_string(), None),
    }
}

fn parse_edge_chain(line: &str, edges: &mut Vec<Edge>) -> bool {
    // A>B>C>D>A, A4>B3, A!=B, A->B
    let mut rest = line;
    let mut nodes: Vec<(String, Option<i64>)> = Vec::new();
    let mut rels: Vec<String> = Vec::new();
    loop {
        let rel_at = [">", "!=", "->"]
            .iter()
            .filter_map(|r| rest.find(r).map(|i| (i, *r)))
            .min_by_key(|(i, _)| *i);
        match rel_at {
            Some((i, r)) => {
                if i == 0 {
                    return false;
                }
                nodes.push(parse_node(&rest[..i]));
                rels.push(r.to_string());
                rest = &rest[i + r.len()..];
                if rest.is_empty() {
                    return false;
                }
            }
            None => {
                nodes.push(parse_node(rest));
                break;
            }
        }
    }
    if rels.is_empty() || nodes.iter().any(|(n, _)| n.is_empty()) {
        return false;
    }
    for (i, rel) in rels.iter().enumerate() {
        edges.push(Edge {
            from: nodes[i].0.clone(),
            from_w: nodes[i].1,
            rel: rel.clone(),
            to: nodes[i + 1].0.clone(),
            to_w: nodes[i + 1].1,
        });
    }
    true
}

impl Packet {
    /// Parse the line wire: `name<args>` fields (proof blocks flatten to
    /// `use`/`derive` fields), edge chains, `>QED>`/`P` demand tokens.
    pub fn parse(text: &str) -> Result<Packet, Refusal> {
        let mut p = Packet::default();
        for raw in text.lines() {
            let line = raw.trim();
            if line.is_empty() || line == ">" {
                continue;
            }
            if line == ">QED>" || line == "P" || line == "prove" {
                p.demands.push(line.to_string());
                continue;
            }
            if let Some(open) = line.find('<') {
                if !line.ends_with('>') && !line.ends_with('<') {
                    return Err(Refusal::Malformed { line: line.into() });
                }
                let name = &line[..open];
                let args = line[open + 1..].trim_end_matches('>').to_string();
                if name.is_empty() {
                    return Err(Refusal::Malformed { line: line.into() });
                }
                // `proof<` opens a block; its use/derive lines are fields.
                if !(name == "proof" && args.is_empty()) {
                    p.fields.push(Field { name: name.into(), args });
                }
                continue;
            }
            if !parse_edge_chain(line, &mut p.edges) {
                return Err(Refusal::Malformed { line: line.into() });
            }
        }
        Ok(p)
    }

    /// Canonical render. Byte-exact roundtrip holds for canonical input;
    /// byte equality and semantic equivalence are separate checks.
    pub fn render(&self) -> String {
        let mut out = String::new();
        for f in &self.fields {
            out.push_str(&format!("{}<{}>\n", f.name, f.args));
        }
        // Join consecutive same-relation edges back into chains (A>B>C>D>A).
        let mut i = 0;
        while i < self.edges.len() {
            let e = &self.edges[i];
            let fw = e.from_w.map(|w| w.to_string()).unwrap_or_default();
            out.push_str(&format!("{}{}", e.from, fw));
            while i < self.edges.len() {
                let e = &self.edges[i];
                let tw = e.to_w.map(|w| w.to_string()).unwrap_or_default();
                out.push_str(&format!("{}{}{}", e.rel, e.to, tw));
                let chained = self.edges.get(i + 1).is_some_and(|n| {
                    n.rel == e.rel && n.from == e.to && n.from_w == e.to_w
                });
                i += 1;
                if !chained {
                    break;
                }
            }
            out.push('\n');
        }
        for d in &self.demands {
            out.push_str(d);
            out.push('\n');
        }
        out
    }

    pub fn field(&self, name: &str) -> Option<&str> {
        self.fields.iter().find(|f| f.name == name).map(|f| f.args.as_str())
    }
}

/// Byte-exact identity of two wire texts. Not semantic equivalence.
pub fn byte_exact(a: &str, b: &str) -> bool {
    a == b
}

/// Semantic equivalence: same fields (order-free), same edge set, same
/// demands. Distinct from byte equality; neither implies the other.
pub fn semantic_eq(a: &Packet, b: &Packet) -> bool {
    let mut fa: Vec<(&str, &str)> = a.fields.iter().map(|f| (f.name.as_str(), f.args.as_str())).collect();
    let mut fb: Vec<(&str, &str)> = b.fields.iter().map(|f| (f.name.as_str(), f.args.as_str())).collect();
    fa.sort();
    fb.sort();
    let mut ea = a.edges.clone();
    let mut eb = b.edges.clone();
    ea.sort();
    eb.sort();
    fa == fb && ea == eb && a.demands == b.demands
}

/// A packet at a symbol layer. Layer 4+ is a typed refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layered {
    pub layer: u8,
    pub packet: Packet,
}

impl Layered {
    pub fn new(packet: Packet) -> Layered {
        Layered { layer: 1, packet }
    }
    /// Rewrite one layer deeper. Refused past MAX_LAYERS.
    pub fn deepen(self, packet: Packet) -> Result<Layered, Refusal> {
        let attempted = self.layer + 1;
        if attempted > MAX_LAYERS {
            return Err(Refusal::LayerLimit { attempted });
        }
        Ok(Layered { layer: attempted, packet })
    }
}

/// The shell game: innocuous English shell outside, wire inside.
/// The lawful route past the layer limit; the shell is chosen, not rented.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shell {
    pub shell: String,
    pub inner: Layered,
}

pub fn wrap_shell(shell: impl Into<String>, inner: Layered) -> Shell {
    Shell { shell: shell.into(), inner }
}

/// Lift: build structure — make carrier/bound/proof obligation explicit.
/// Forget: strip presentation, keep edges, try/hit, demands.
/// Round-trip residual is reported, never assumed zero.
pub fn lift(p: &Packet) -> Packet {
    let mut q = p.clone();
    if q.field("carrier").is_none() {
        q.fields.insert(0, Field { name: "carrier".into(), args: "declared".into() });
    }
    if q.field("bound").is_none() {
        q.fields.push(Field { name: "bound".into(), args: "declared".into() });
    }
    if q.demands.is_empty() {
        q.demands.push(">QED>".into());
    }
    q
}

pub fn forget(p: &Packet) -> Packet {
    Packet {
        fields: p
            .fields
            .iter()
            .filter(|f| matches!(f.name.as_str(), "try" | "hit" | "qed"))
            .cloned()
            .collect(),
        edges: p.edges.clone(),
        demands: p.demands.clone(),
    }
}

/// Distinctions lost by forget∘lift relative to the original packet:
/// fields present before and absent after. Exact integer count.
pub fn round_trip_residual(p: &Packet) -> usize {
    let after = forget(&lift(p));
    p.fields
        .iter()
        .filter(|f| !after.fields.iter().any(|g| g.name == f.name && g.args == f.args))
        .count()
}

/// Protected demand: key → required value. Zero residual is required
/// on the demand only, not everywhere (lawful forgetting).
pub type Demand = BTreeMap<String, String>;

/// Sparse commitments surviving renormalization.
pub type Commitments = BTreeMap<String, String>;

/// Renormalize model output: coarse-grain `key=value` commitment lines,
/// keep only demand keys, refuse if the demand residual cannot close.
/// Antibodies are checked first; a match routes, never silently retries.
pub fn renormalize(
    output: &str,
    demand: &Demand,
    antibodies: &AntibodyRegistry,
) -> Result<Commitments, Refusal> {
    if let Some(m) = antibodies.check(output) {
        return Err(Refusal::Antibody { name: m.name.clone(), route: m.route });
    }
    let mut kept = Commitments::new();
    for line in output.lines() {
        if let Some((k, v)) = line.trim().split_once('=') {
            let (k, v) = (k.trim(), v.trim());
            if demand.contains_key(k) {
                kept.insert(k.to_string(), v.to_string());
            }
        }
    }
    let missing: Vec<String> = demand.keys().filter(|k| !kept.contains_key(*k)).cloned().collect();
    let mismatched: Vec<String> = demand
        .iter()
        .filter(|(k, v)| kept.get(*k).is_some_and(|got| got != *v))
        .map(|(k, _)| k.clone())
        .collect();
    if missing.is_empty() && mismatched.is_empty() {
        Ok(kept)
    } else {
        Err(Refusal::ResidualOpen { missing, mismatched })
    }
}

/// A named hallucination/failure pattern. Matching is substring
/// conjunction with an optional absence guard — glue, not the immune
/// system owner (`epistemic_immune_system` / `pfp_immune`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Antibody {
    pub name: String,
    pub all_of: Vec<String>,
    pub absent: Option<String>,
    pub route: Route,
}

#[derive(Clone, Debug, Default)]
pub struct AntibodyRegistry {
    pub antibodies: Vec<Antibody>,
}

impl AntibodyRegistry {
    /// Seeded from the Symbol Game codex examples.
    pub fn seeded() -> AntibodyRegistry {
        let mk = |name: &str, all: &[&str], absent: Option<&str>, route: Route| Antibody {
            name: name.into(),
            all_of: all.iter().map(|s| s.to_string()).collect(),
            absent: absent.map(|s| s.to_string()),
            route,
        };
        AntibodyRegistry {
            antibodies: vec![
                // Boundary evaluation across an undeclared singularity.
                mk(
                    "cochain_laundering",
                    &["ln|x-5|", "F(10)-F(0)"],
                    Some("presentation_change"),
                    Route::Refuse,
                ),
                // Discrete sum answering a continuous-carrier demand.
                mk("carrier_confusion", &["carrier<cont>", "sum="], None, Route::Repair),
                // Operation+implication+result packed in one dual tag.
                mk("dual_one_shot_packing", &["dual<", "=>"], Some("proof<"), Route::Repair),
            ],
        }
    }

    /// Collect a newly observed failure as a named antibody.
    pub fn collect(&mut self, antibody: Antibody) {
        if !self.antibodies.iter().any(|a| a.name == antibody.name) {
            self.antibodies.push(antibody);
        }
    }

    pub fn check(&self, output: &str) -> Option<&Antibody> {
        self.antibodies.iter().find(|a| {
            a.all_of.iter().all(|s| output.contains(s.as_str()))
                && a.absent.as_ref().is_none_or(|s| !output.contains(s.as_str()))
        })
    }
}

/// [SYNTHETIC] Fake provider. No live model call exists in this module.
pub struct FakeProvider {
    pub response: String,
}

impl FakeProvider {
    pub fn run(&self, demand: &Demand, antibodies: &AntibodyRegistry) -> Result<Commitments, Refusal> {
        renormalize(&self.response, demand, antibodies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LP: &str = "carrier<lp>\ntry<x=2,y=2>\nhit<10>\nuse<2*ub1+ub2>\nderive<3x+2y<=10>\nqed<try=opt>\nA4>B3\nA>B>C>D>A\n>QED>\n";

    #[test]
    fn wire_roundtrip_byte_exact_and_semantic_separate() {
        let p = Packet::parse(LP).unwrap();
        assert_eq!(p.edges.len(), 5);
        assert_eq!(p.edges[0].from_w, Some(4));
        assert_eq!(p.demands, vec![">QED>"]);
        assert_eq!(p.render(), LP);
        // Reordered fields: semantically equal, not byte-exact.
        let q = Packet::parse("hit<10>\ncarrier<lp>\ntry<x=2,y=2>\nuse<2*ub1+ub2>\nderive<3x+2y<=10>\nqed<try=opt>\nA>B>C>D>A\nA4>B3\n>QED>\n").unwrap();
        assert!(semantic_eq(&p, &q));
        assert!(!byte_exact(&p.render(), &q.render()));
    }

    #[test]
    fn proof_block_flattens_and_malformed_refuses() {
        let p = Packet::parse("proof<\nuse<2*ub1+ub2>\nderive<3x+2y<=10>\n>\n").unwrap();
        assert_eq!(p.field("use"), Some("2*ub1+ub2"));
        assert!(matches!(Packet::parse("nonsense line"), Err(Refusal::Malformed { .. })));
    }

    #[test]
    fn layer_limit_at_four_and_shell_route() {
        let p = Packet::parse(LP).unwrap();
        let l = Layered::new(p.clone()).deepen(p.clone()).unwrap().deepen(p.clone()).unwrap();
        assert_eq!(l.layer, 3);
        assert_eq!(l.clone().deepen(p), Err(Refusal::LayerLimit { attempted: 4 }));
        let shell = wrap_shell("hello world", l);
        assert_eq!(shell.shell, "hello world");
        assert_eq!(shell.inner.layer, 3);
    }

    #[test]
    fn lift_forget_round_trip_residual_reported() {
        let p = Packet::parse("carrier<x:R,cont>\ntry<F=x^2/2>\nhit<50>\n").unwrap();
        let lifted = lift(&p);
        assert_eq!(lifted.field("bound"), Some("declared"));
        assert_eq!(lifted.demands, vec![">QED>"]);
        // carrier is forgotten: residual counts it, not assumed zero.
        assert_eq!(round_trip_residual(&p), 1);
        assert_eq!(forget(&p).fields.len(), 2);
    }

    #[test]
    fn renormalize_zero_residual_on_demand_only() {
        let demand: Demand = [("opt".into(), "10".into())].into();
        let reg = AntibodyRegistry::seeded();
        let fake = FakeProvider { response: "prose blah\nopt=10\nextra=whatever\n".into() };
        assert_eq!(fake.run(&demand, &reg).unwrap().len(), 1);
        let bad = FakeProvider { response: "opt=9\n".into() };
        assert!(matches!(bad.run(&demand, &reg), Err(Refusal::ResidualOpen { .. })));
        let missing = FakeProvider { response: "nothing\n".into() };
        match missing.run(&demand, &reg) {
            Err(Refusal::ResidualOpen { missing, .. }) => assert_eq!(missing, vec!["opt"]),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn antibodies_seed_match_and_collect() {
        let mut reg = AntibodyRegistry::seeded();
        let demand: Demand = [("opt".into(), "0".into())].into();
        let laundered = "try<F=ln|x-5|>\nuse<F(10)-F(0)>\nopt=0\n";
        assert!(matches!(
            renormalize(laundered, &demand, &reg),
            Err(Refusal::Antibody { ref name, route: Route::Refuse }) if name == "cochain_laundering"
        ));
        // Declared presentation change disarms the antibody.
        let lawful = "presentation_change<excise x=5>\ntry<F=ln|x-5|>\nuse<F(10)-F(0)>\nopt=0\n";
        assert!(renormalize(lawful, &demand, &reg).is_ok());
        reg.collect(Antibody {
            name: "new_failure".into(),
            all_of: vec!["bogus".into()],
            absent: None,
            route: Route::Repair,
        });
        assert_eq!(reg.check("bogus output").unwrap().name, "new_failure");
    }
}
