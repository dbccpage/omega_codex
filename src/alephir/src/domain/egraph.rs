//! Bounded typed e-graph over ExportIR statements, rewriting only with
//! Lean theorems (ALEPHIR_REFACTOR_009, TARGET 009 prototype).
//!
//! AuthorityEffect: None.
//!
//! Rules are not written by hand: each one is the exported type of a Lean
//! theorem (`∀ xs, lhs = rhs` or `∀ xs, lhs ↔ rhs`), read from an
//! `export-ir-v2` record. A rule is a rule-candidate: this module checks the
//! record's shape and variable occurrence only. It does not check that the
//! cited theorem exists in the current Lean environment with this statement,
//! and it does not discharge the instantiation or the dependent congruence
//! premises. Every union records the rule-candidate it instantiates (or the
//! congruence that propagated it); nothing else can merge two classes, and no
//! union is evidence above search authority.
//!
//! Admissibility of a rule (checked, else refused):
//! * no universe parameters (monomorphic rules only in this prototype);
//! * the conclusion is `@Eq T l r` or `Iff l r`, binder-free on both sides;
//! * every theorem variable occurs in the source side, never as an
//!   application head, and the source side is not a bare variable.
//!
//! Why a match is a well-typed instance: the source side is a fully
//! elaborated kernel term (explicit type and instance arguments). A
//! syntactic match `t = lhs[σ]` against a subterm of a well-typed statement
//! assigns each variable a subterm in an argument position whose expected
//! type is the theorem's binder type under σ, so `thm σ` proves `t = rhs[σ]`.
//!
//! Context safety: a bound variable is a leaf whose e-node carries the hash
//! of the binder types enclosing it (outermost first, through its own
//! binder), so `#0 : Nat` in one statement and `#0 : Bool` in another are
//! different nodes and a union under one binder context cannot leak into
//! another.
//!
//! Termination: saturation stops at a node budget or an iteration cap and
//! says which. AC rewriting cannot loop: e-graphs never re-add an existing
//! node, and the budget bounds growth.
//!
//! Congruence through `pi`/`lam` bodies is propositional (`forall_congr'` /
//! `funext`, `propext` for `Iff`); the report names those principles.

use super::schema_mine::{check_tree, loose_bound};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub type Id = usize;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ENode {
    pub op: String,
    pub children: Vec<Id>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum Relation {
    Eq,
    Iff,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Rule {
    /// Lean theorem name, with `.symm` when used right to left.
    pub name: String,
    pub relation: Relation,
    pub vars: usize,
    pub lhs: Value,
    pub rhs: Value,
    /// SHA-256 of the canonical JSON of the theorem's exported type.
    pub type_sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RuleRefusal {
    pub theorem: String,
    pub code: &'static str,
}

fn tag(v: &Value) -> Option<&str> {
    v.as_array().and_then(|a| a.first()).and_then(Value::as_str)
}

fn sha(s: &str) -> String {
    let d = Sha256::digest(s.as_bytes());
    d.iter().map(|b| format!("{b:02x}")).collect()
}

fn binder_free(t: &Value) -> bool {
    match tag(t) {
        Some("lam" | "pi" | "let") => false,
        Some("@") => t.as_array().is_some_and(|a| binder_free(&a[1]) && binder_free(&a[2])),
        Some("proj") => t.as_array().is_some_and(|a| binder_free(&a[3])),
        _ => true,
    }
}

fn vars_in(t: &Value, out: &mut BTreeSet<u64>, head_var: &mut bool) {
    match tag(t) {
        Some("v") => {
            if let Some(i) = t[1].as_u64() {
                out.insert(i);
            }
        }
        Some("@") => {
            if tag(&t[1]) == Some("v") {
                *head_var = true;
            }
            vars_in(&t[1], out, head_var);
            vars_in(&t[2], out, head_var);
        }
        Some("proj") => vars_in(&t[3], out, head_var),
        _ => {}
    }
}

fn eq_parts(t: &Value) -> Option<(Relation, &Value, &Value)> {
    // @Eq.{u} T l r  =  ["@",["@",["@",["c",Eq,[u]],T],l],r]
    let a = t.as_array()?;
    if tag(t) != Some("@") {
        return None;
    }
    let (f1, r) = (&a[1], &a[2]);
    let b = f1.as_array()?;
    if tag(f1) != Some("@") {
        return None;
    }
    let (f2, l) = (&b[1], &b[2]);
    let head_of = |x: &Value| -> Option<String> {
        if tag(x) == Some("c") {
            Some(x[1].to_string())
        } else {
            None
        }
    };
    if head_of(f2).as_deref() == Some(r#"[null,"Iff"]"#) {
        return Some((Relation::Iff, l, r));
    }
    let c = f2.as_array()?;
    if tag(f2) == Some("@") && head_of(&c[1]).as_deref() == Some(r#"[null,"Eq"]"#) {
        return Some((Relation::Eq, l, r));
    }
    None
}

/// Build the rules (both directions where admissible) a theorem record gives.
pub fn rules_from_record(rec: &Value) -> Result<Vec<Rule>, RuleRefusal> {
    let name = rec.get("name").and_then(Value::as_str).unwrap_or("").to_owned();
    let refuse = |code| RuleRefusal { theorem: name.clone(), code };
    if rec.get("kind").and_then(Value::as_str) != Some("theorem") {
        return Err(refuse("not-a-theorem"));
    }
    let levels = rec.get("level_params").and_then(Value::as_array).map_or(1, Vec::len);
    if levels != 0 {
        return Err(refuse("universe-polymorphic-rule"));
    }
    let ty = rec.get("type_tree").ok_or_else(|| refuse("no-type"))?;
    check_tree(ty, 0, 0).map_err(|_| refuse("malformed-type"))?;
    let mut body = ty;
    let mut n = 0usize;
    while tag(body) == Some("pi") {
        body = &body[3];
        n += 1;
    }
    let (relation, l, r) = eq_parts(body).ok_or_else(|| refuse("not-eq-or-iff"))?;
    if !binder_free(l) || !binder_free(r) {
        return Err(refuse("binder-in-pattern"));
    }
    let type_sha256 = sha(&ty.to_string());
    let mut out = vec![];
    for (src, dst, suffix) in [(l, r, ""), (r, l, ".symm")] {
        let (mut sv, mut dv) = (BTreeSet::new(), BTreeSet::new());
        let (mut sh, mut dh) = (false, false);
        vars_in(src, &mut sv, &mut sh);
        vars_in(dst, &mut dv, &mut dh);
        let all = sv.len() == n && sv.iter().all(|i| (*i as usize) < n);
        if tag(src) == Some("v") || sh || dh || !all || !dv.is_subset(&sv) {
            continue;
        }
        out.push(Rule {
            name: format!("{name}{suffix}"),
            relation: relation.clone(),
            vars: n,
            lhs: src.clone(),
            rhs: dst.clone(),
            type_sha256: type_sha256.clone(),
        });
    }
    if out.is_empty() {
        return Err(refuse("variables-not-determined"));
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub enum Reason {
    Rule(String),
    Congruence(String),
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct UnionLog {
    pub left: Id,
    pub right: Id,
    pub reason: Reason,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stop {
    Saturated,
    NodeBudget,
    IterationCap,
}

pub struct EGraph {
    uf: Vec<Id>,
    memo: HashMap<ENode, Id>,
    pub unions: Vec<UnionLog>,
    pub node_budget: usize,
}

impl EGraph {
    pub fn new(node_budget: usize) -> Self {
        Self { uf: vec![], memo: HashMap::new(), unions: vec![], node_budget }
    }

    pub fn find(&self, mut x: Id) -> Id {
        while self.uf[x] != x {
            x = self.uf[x];
        }
        x
    }

    pub fn node_count(&self) -> usize {
        self.memo.len()
    }

    fn canon(&self, n: &ENode) -> ENode {
        ENode { op: n.op.clone(), children: n.children.iter().map(|c| self.find(*c)).collect() }
    }

    fn add_node(&mut self, n: ENode) -> Id {
        let n = self.canon(&n);
        if let Some(&id) = self.memo.get(&n) {
            return self.find(id);
        }
        let id = self.uf.len();
        self.uf.push(id);
        self.memo.insert(n, id);
        id
    }

    fn union(&mut self, a: Id, b: Id, reason: Reason) -> bool {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return false;
        }
        let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.uf[hi] = lo;
        self.unions.push(UnionLog { left: a, right: b, reason });
        true
    }

    /// Add a validated closed statement; returns its class.
    pub fn add_term(&mut self, t: &Value) -> Result<Id, String> {
        check_tree(t, 0, u64::MAX).map_err(|e| e.detail)?;
        let mut ctx: Vec<String> = vec![];
        Ok(self.add_rec(t, &mut ctx))
    }

    fn add_rec(&mut self, t: &Value, ctx: &mut Vec<String>) -> Id {
        let a = t.as_array().expect("validated");
        let node = match tag(t) {
            Some("v") => {
                let i = a[1].as_u64().expect("validated") as usize;
                let at = ctx.len() - 1 - i;
                ENode { op: format!("v:{i}:{}", ctx[at]), children: vec![] }
            }
            Some("@") => {
                let f = self.add_rec(&a[1], ctx);
                let x = self.add_rec(&a[2], ctx);
                ENode { op: "@".into(), children: vec![f, x] }
            }
            Some(tg @ ("lam" | "pi")) => {
                let ty = self.add_rec(&a[2], ctx);
                let h = sha(&format!("{}|{}", ctx.last().map_or("", String::as_str), a[2]));
                ctx.push(h);
                let body = self.add_rec(&a[3], ctx);
                ctx.pop();
                ENode { op: format!("{tg}:{}", a[1]), children: vec![ty, body] }
            }
            Some("let") => {
                let ty = self.add_rec(&a[2], ctx);
                let val = self.add_rec(&a[3], ctx);
                let h = sha(&format!("{}|let|{}|{}", ctx.last().map_or("", String::as_str), a[2], a[3]));
                ctx.push(h);
                let body = self.add_rec(&a[4], ctx);
                ctx.pop();
                ENode { op: format!("let:{}", a[1]), children: vec![ty, val, body] }
            }
            Some("proj") => {
                let s = self.add_rec(&a[3], ctx);
                ENode { op: format!("proj:{}:{}", a[1], a[2]), children: vec![s] }
            }
            _ => ENode { op: t.to_string(), children: vec![] },
        };
        self.add_node(node)
    }

    /// Restore congruence closure (full rebuild until stable).
    fn rebuild(&mut self) {
        loop {
            let mut fresh: HashMap<ENode, Id> = HashMap::with_capacity(self.memo.len());
            let mut pending = vec![];
            let mut entries: Vec<(ENode, Id)> = self.memo.drain().collect();
            entries.sort();
            for (n, id) in entries {
                let cn = self.canon(&n);
                let cid = self.find(id);
                match fresh.get(&cn) {
                    Some(&other) if self.find(other) != cid => pending.push((other, cid, cn.op.clone())),
                    Some(_) => {}
                    None => {
                        fresh.insert(cn, cid);
                    }
                }
            }
            self.memo = fresh;
            if pending.is_empty() {
                return;
            }
            for (a, b, op) in pending {
                self.union(a, b, Reason::Congruence(op));
            }
        }
    }

    fn classes(&self) -> BTreeMap<Id, Vec<ENode>> {
        let mut m: BTreeMap<Id, Vec<ENode>> = BTreeMap::new();
        for (n, id) in &self.memo {
            m.entry(self.find(*id)).or_default().push(self.canon(n));
        }
        for v in m.values_mut() {
            v.sort();
        }
        m
    }

    fn ematch(&self, p: &Value, class: Id, cls: &BTreeMap<Id, Vec<ENode>>, sub: &[Option<Id>], out: &mut Vec<Vec<Option<Id>>>, vars: usize) {
        let class = self.find(class);
        if tag(p) == Some("v") {
            // pattern variable j refers to theorem binder vars-1-j
            let j = p[1].as_u64().unwrap_or(0) as usize;
            let slot = vars - 1 - j;
            match sub[slot] {
                Some(c) if self.find(c) != class => {}
                _ => {
                    let mut s = sub.to_vec();
                    s[slot] = Some(class);
                    out.push(s);
                }
            }
            return;
        }
        let Some(nodes) = cls.get(&class) else { return };
        match tag(p) {
            Some("@") => {
                for n in nodes.iter().filter(|n| n.op == "@") {
                    let mut left = vec![];
                    self.ematch(&p[1], n.children[0], cls, sub, &mut left, vars);
                    for s in left {
                        self.ematch(&p[2], n.children[1], cls, &s, out, vars);
                    }
                }
            }
            Some("proj") => {
                let op = format!("proj:{}:{}", p[1], p[2]);
                for n in nodes.iter().filter(|n| n.op == op) {
                    self.ematch(&p[3], n.children[0], cls, sub, out, vars);
                }
            }
            _ => {
                let op = p.to_string();
                if nodes.iter().any(|n| n.op == op) {
                    out.push(sub.to_vec());
                }
            }
        }
    }

    fn instantiate(&mut self, p: &Value, sub: &[Id], vars: usize) -> Id {
        match tag(p) {
            Some("v") => sub[vars - 1 - p[1].as_u64().unwrap_or(0) as usize],
            Some("@") => {
                let f = self.instantiate(&p[1], sub, vars);
                let x = self.instantiate(&p[2], sub, vars);
                self.add_node(ENode { op: "@".into(), children: vec![f, x] })
            }
            Some("proj") => {
                let s = self.instantiate(&p[3], sub, vars);
                self.add_node(ENode { op: format!("proj:{}:{}", p[1], p[2]), children: vec![s] })
            }
            _ => self.add_node(ENode { op: p.to_string(), children: vec![] }),
        }
    }

    /// Equality saturation with the given rules.
    pub fn saturate(&mut self, rules: &[Rule], max_iters: usize) -> (Stop, usize) {
        self.rebuild();
        for it in 0..max_iters {
            if self.node_count() >= self.node_budget {
                return (Stop::NodeBudget, it);
            }
            let cls = self.classes();
            let mut work: Vec<(usize, Id, Vec<Id>)> = vec![];
            for (ri, r) in rules.iter().enumerate() {
                for &c in cls.keys() {
                    let mut out = vec![];
                    self.ematch(&r.lhs, c, &cls, &vec![None; r.vars], &mut out, r.vars);
                    for s in out {
                        if let Some(full) = s.into_iter().collect::<Option<Vec<Id>>>() {
                            work.push((ri, c, full));
                        }
                    }
                }
            }
            let mut changed = false;
            for (ri, c, s) in work {
                if self.node_count() >= self.node_budget {
                    self.rebuild();
                    return (Stop::NodeBudget, it + 1);
                }
                let rhs = self.instantiate(&rules[ri].rhs, &s, rules[ri].vars);
                changed |= self.union(c, rhs, Reason::Rule(rules[ri].name.clone()));
            }
            self.rebuild();
            if !changed {
                return (Stop::Saturated, it + 1);
            }
        }
        (Stop::IterationCap, max_iters)
    }
}

/// One cluster of declarations whose statements fall in one e-class.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EClassCluster {
    pub members: Vec<String>,
    /// True when some members are not syntactically identical statements.
    pub modulo_rewrites: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EGraphReport {
    pub stop: Stop,
    pub iterations: usize,
    pub nodes: usize,
    pub statements: usize,
    pub refused_statements: usize,
    pub rule_unions: BTreeMap<String, usize>,
    pub congruence_unions: usize,
    pub clusters_modulo_rewrites: usize,
    pub clusters: Vec<EClassCluster>,
    pub congruence_principles: Vec<&'static str>,
    pub non_claims: Vec<&'static str>,
}

/// Saturate a corpus of `(name, statement)` pairs and report the e-classes
/// that hold more than one declaration.
pub fn cluster_statements(stmts: &[(String, Value)], rules: &[Rule], node_budget: usize, max_iters: usize, limit: usize) -> EGraphReport {
    let mut g = EGraph::new(node_budget);
    let mut roots = vec![];
    let mut refused = 0;
    for (n, t) in stmts {
        if loose_bound(t) != 0 {
            refused += 1;
            continue;
        }
        match g.add_term(t) {
            Ok(id) => roots.push((n.clone(), t, id)),
            Err(_) => refused += 1,
        }
    }
    let (stop, iterations) = g.saturate(rules, max_iters);
    let mut by: BTreeMap<Id, Vec<(String, &Value)>> = BTreeMap::new();
    for (n, t, id) in &roots {
        by.entry(g.find(*id)).or_default().push((n.clone(), *t));
    }
    let mut clusters = vec![];
    for ms in by.values().filter(|m| m.len() > 1) {
        let first = ms[0].1;
        clusters.push(EClassCluster {
            members: ms.iter().map(|m| m.0.clone()).collect(),
            modulo_rewrites: ms.iter().any(|m| m.1 != first),
        });
    }
    let modulo = clusters.iter().filter(|c| c.modulo_rewrites).count();
    clusters.sort_by_key(|c| (!c.modulo_rewrites, std::cmp::Reverse(c.members.len())));
    clusters.truncate(limit);
    let mut rule_unions = BTreeMap::new();
    let mut congruence_unions = 0;
    for u in &g.unions {
        match &u.reason {
            Reason::Rule(r) => *rule_unions.entry(r.clone()).or_insert(0) += 1,
            Reason::Congruence(_) => congruence_unions += 1,
        }
    }
    EGraphReport {
        stop,
        iterations,
        nodes: g.node_count(),
        statements: roots.len(),
        refused_statements: refused,
        rule_unions,
        congruence_unions,
        clusters_modulo_rewrites: modulo,
        clusters,
        congruence_principles: vec![
            "application: congrArg / congrFun (no axiom)",
            "pi body: forall_congr' (Iff), propext to Eq",
            "lam body: funext (from Quot.sound)",
            "Iff rule to Eq of Props: propext",
        ],
        non_claims: vec![
            "a cluster is a candidate: no Lean term transporting one statement to the other was built or checked",
            "each rule is a rule-candidate read from a theorem-shaped export record: the cited theorem is not re-checked against the current Lean environment, and neither its instantiation nor the congruence steps (with their typing premises) are replayed in Lean",
            "unions carry search authority only; no union promotes a rule, a statement or a consolidation",
            "only monomorphic, binder-free Eq/Iff rules are admitted",
        ],
    }
}

/// Closed `@HAdd.hAdd Nat Nat Nat inst a b` style application, for tests.
pub fn app_spine(head: Value, args: Vec<Value>) -> Value {
    args.into_iter().fold(head, |f, x| json!(["@", f, x]))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(n: &str) -> Value {
        json!(["c", [null, n], []])
    }
    fn nat() -> Value {
        c("Nat")
    }
    fn op(name: &str, a: Value, b: Value) -> Value {
        app_spine(json!(["c", [[null, name], "op"], []]), vec![nat(), a, b])
    }
    fn eq(l: Value, r: Value) -> Value {
        app_spine(json!(["c", [null, "Eq"], [["s", ["0"]]]]), vec![nat(), l, r])
    }
    fn v(i: u64) -> Value {
        json!(["v", i])
    }
    fn pis(n: usize, body: Value) -> Value {
        (0..n).fold(body, |b, _| json!(["pi", 0, nat(), b]))
    }
    fn thm(name: &str, n: usize, body: Value) -> Value {
        json!({"name": name, "kind": "theorem", "level_params": [], "type_tree": pis(n, body)})
    }
    fn ac_rules(opname: &str) -> Vec<Rule> {
        let comm = thm(&format!("{opname}_comm"), 2, eq(op(opname, v(1), v(0)), op(opname, v(0), v(1))));
        let assoc = thm(
            &format!("{opname}_assoc"),
            3,
            eq(op(opname, op(opname, v(2), v(1)), v(0)), op(opname, v(2), op(opname, v(1), v(0)))),
        );
        let mut r = rules_from_record(&comm).unwrap();
        r.extend(rules_from_record(&assoc).unwrap());
        r
    }

    #[test]
    fn ac_merges_and_cites_theorems() {
        let rules = ac_rules("Add");
        let (a, b) = (c("a"), c("b"));
        let s1 = eq(op("Add", a.clone(), b.clone()), c("z"));
        let s2 = eq(op("Add", b.clone(), a.clone()), c("z"));
        let rep = cluster_statements(&[("s1".into(), s1), ("s2".into(), s2)], &rules, 10_000, 20, 10);
        assert_eq!(rep.stop, Stop::Saturated);
        assert_eq!(rep.clusters_modulo_rewrites, 1);
        assert!(rep.rule_unions.keys().all(|k| k.starts_with("Add_")));
    }

    #[test]
    fn non_ac_operators_stay_distinct() {
        let mut rules = ac_rules("Add");
        rules.extend(ac_rules("Mul"));
        let (a, b) = (c("a"), c("b"));
        let s = vec![
            ("sub1".to_owned(), eq(op("Sub", a.clone(), b.clone()), c("z"))),
            ("sub2".to_owned(), eq(op("Sub", b.clone(), a.clone()), c("z"))),
            ("add".to_owned(), eq(op("Add", a.clone(), b.clone()), c("z"))),
            ("mul".to_owned(), eq(op("Mul", a.clone(), b.clone()), c("z"))),
        ];
        let rep = cluster_statements(&s, &rules, 10_000, 20, 10);
        assert_eq!(rep.stop, Stop::Saturated);
        assert!(rep.clusters.is_empty(), "{:?}", rep.clusters);
    }

    #[test]
    fn ac_blowup_is_bounded() {
        let rules = ac_rules("Add");
        let mut t = c("x0");
        for i in 1..12 {
            t = op("Add", t, c(&format!("x{i}")));
        }
        let rep = cluster_statements(&[("big".into(), eq(t, c("z")))], &rules, 5_000, 50, 10);
        assert_eq!(rep.stop, Stop::NodeBudget);
        assert!(rep.nodes < 5_000 + 64);
    }

    #[test]
    fn bound_variables_from_different_contexts_do_not_merge() {
        let rules = ac_rules("Add");
        // ∀ x:Nat, x+x = x  vs  ∀ x:Bool, P x  share the leaf ["v",0] textually only
        let s1 = json!(["pi", 0, nat(), eq(op("Add", v(0), v(0)), v(0))]);
        let s2 = json!(["pi", 0, c("Bool"), app_spine(c("P"), vec![v(0)])]);
        let mut g = EGraph::new(10_000);
        g.add_term(&s1).unwrap();
        g.add_term(&s2).unwrap();
        let vars: BTreeSet<String> = g.memo.keys().filter(|n| n.op.starts_with("v:")).map(|n| n.op.clone()).collect();
        assert_eq!(vars.len(), 2);
        g.saturate(&rules, 10);
    }

    #[test]
    fn inadmissible_rules_are_refused() {
        // variable only on the right
        let r = thm("bad", 2, eq(op("Add", v(1), v(1)), op("Add", v(0), v(1))));
        let ok = rules_from_record(&r).unwrap();
        assert_eq!(ok.len(), 1, "only the direction whose variables are determined");
        assert_eq!(ok[0].name, "bad.symm");
        // variable as application head
        let h = thm("head", 2, eq(app_spine(v(1), vec![v(0)]), v(0)));
        assert!(rules_from_record(&h).is_err());
        // polymorphic
        let mut p = thm("poly", 1, eq(v(0), v(0)));
        p["level_params"] = json!(["u"]);
        assert_eq!(rules_from_record(&p).unwrap_err().code, "universe-polymorphic-rule");
        // binder inside pattern
        let b = thm("bind", 1, eq(json!(["lam", 0, nat(), v(0)]), v(0)));
        assert_eq!(rules_from_record(&b).unwrap_err().code, "binder-in-pattern");
        // not a theorem
        let mut d = thm("d", 1, eq(v(0), v(0)));
        d["kind"] = json!("def");
        assert_eq!(rules_from_record(&d).unwrap_err().code, "not-a-theorem");
    }
}
