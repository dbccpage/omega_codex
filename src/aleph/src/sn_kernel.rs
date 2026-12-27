//! Finite `S(n)` kernel, stages `S0..S6`, realizations, RGB firewall,
//! `S(n)` wire/packet codecs, WIR/chromaticity, and mirror checks
//! (`atlas/ANA-000-ALEPH/code/sn_single.py` port).
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use crate::grammar_codec::{is_gamma38, is_sigma36, MssnGlyph};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// 1. Core Stages S(0) through S(6)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct S0Ground {
    pub s_0: usize,
    pub v_0: BTreeSet<String>,
    pub w_0_active: BTreeSet<String>,
}

impl S0Ground {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn verify_inertia(&self) -> bool {
        self.s_0 == 0 && self.v_0.is_empty() && self.w_0_active.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct S1Supply {
    pub s_1: usize,
    pub w_1_active: BTreeSet<String>,
}

impl Default for S1Supply {
    fn default() -> Self {
        Self {
            s_1: 1,
            w_1_active: BTreeSet::from(["obs_unconsumed_mark".to_string()]),
        }
    }
}

impl S1Supply {
    pub fn supply_mark(_token: &str) -> BTreeSet<String> {
        BTreeSet::new()
    }

    pub fn admit_mark(token: &str) -> BTreeSet<String> {
        BTreeSet::from([token.to_string()])
    }

    pub fn verify_subsingleton(&self, token: &str) -> bool {
        Self::admit_mark(token).len() == 1 && self.s_1 == 1
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S2Collapse {
    pub s_2: usize,
}

impl Default for S2Collapse {
    fn default() -> Self {
        Self { s_2: 1 }
    }
}

impl S2Collapse {
    pub fn permute_pair<'a>(pair: (&'a str, &'a str)) -> (&'a str, &'a str) {
        (pair.1, pair.0)
    }

    pub fn verify_set_equivalence(a: &str, b: &str) -> bool {
        BTreeSet::from([a, b]) == BTreeSet::from([b, a])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S3Separation {
    pub s_3: usize,
    pub cost_floor: usize,
}

impl Default for S3Separation {
    fn default() -> Self {
        Self {
            s_3: 1,
            cost_floor: 2,
        }
    }
}

impl S3Separation {
    pub fn directed_edge<'a>(u: &'a str, v: &'a str) -> (&'a str, &'a str) {
        (u, v)
    }

    pub fn coboundary_delta(u: i64, v: i64) -> i64 {
        v - u
    }

    pub fn verify_separation(&self, u: &str, v: &str) -> bool {
        if u == v {
            return false;
        }
        Self::directed_edge(u, v) != Self::directed_edge(v, u)
            && self.cost_floor == 2
            && self.s_3 == 1
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct S4Orbit {
    pub s_4: usize,
}

impl S4Orbit {
    pub fn complete_edges(vertices: &[&str]) -> Result<BTreeSet<(String, String)>, AlephError> {
        let unique: BTreeSet<&str> = vertices.iter().copied().collect();
        if unique.len() != vertices.len() {
            return Err(AlephError::MalformedInput(
                "vertex labels must be distinct".to_string(),
            ));
        }
        let mut edges = BTreeSet::new();
        for i in 0..vertices.len() {
            for j in (i + 1)..vertices.len() {
                edges.insert((vertices[i].to_string(), vertices[j].to_string()));
            }
        }
        Ok(edges)
    }

    pub fn verify_orbit_closure(&self, vertices: &[&str]) -> Result<bool, AlephError> {
        let n = vertices.len();
        let expected = n * n.saturating_sub(1) / 2;
        let edges = Self::complete_edges(vertices)?;
        Ok(edges.len() == expected && self.s_4 == 0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S5Continuation {
    pub s_5: usize,
    pub ob_1_active: bool,
}

impl Default for S5Continuation {
    fn default() -> Self {
        Self {
            s_5: 1,
            ob_1_active: true,
        }
    }
}

impl S5Continuation {
    pub fn assert_endogenous_inertia(state: &BTreeSet<String>) -> bool {
        let new_state = state.clone();
        &new_state == state
    }

    pub fn verify_continuation_demand(&self) -> bool {
        self.s_5 == 1 && self.ob_1_active
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S6Descent {
    pub s_6: usize,
    pub delta_n: usize,
}

impl Default for S6Descent {
    fn default() -> Self {
        Self { s_6: 1, delta_n: 1 }
    }
}

impl S6Descent {
    pub fn section_lift(x: i64) -> (i64, i64) {
        (x, 0)
    }

    pub fn retraction_down(pair: (i64, i64)) -> Option<i64> {
        if pair.1 == 0 {
            Some(pair.0)
        } else {
            None
        }
    }

    pub fn verify_retraction_identity(&self, test_values: &[i64]) -> bool {
        test_values
            .iter()
            .all(|&x| Self::retraction_down(Self::section_lift(x)) == Some(x))
    }

    pub fn descent_status(&self, pair: (i64, i64)) -> &'static str {
        if Self::retraction_down(pair).is_none() {
            "NON_DESCENT"
        } else {
            "DESCENT"
        }
    }
}

// ============================================================================
// 2. Mathematical Realizations
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Simplex1 {
    pub u: String,
    pub v: String,
}

impl Simplex1 {
    pub fn try_new(u: &str, v: &str) -> Result<Self, AlephError> {
        if u == v {
            return Err(AlephError::InvalidGeometry(
                "a nondegenerate 1-simplex needs distinct vertices".to_string(),
            ));
        }
        Ok(Self {
            u: u.to_string(),
            v: v.to_string(),
        })
    }

    pub fn boundary(&self) -> BTreeMap<String, i64> {
        BTreeMap::from([(self.v.clone(), 1), (self.u.clone(), -1)])
    }

    pub fn reverse(&self) -> Self {
        Self {
            u: self.v.clone(),
            v: self.u.clone(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Simplicial1Skeleton {
    pub n: usize,
}

impl Simplicial1Skeleton {
    pub fn generate_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for i in 0..self.n {
            for j in (i + 1)..self.n {
                edges.push((i, j));
            }
        }
        edges
    }

    pub fn verify_edge_count(&self) -> bool {
        let expected = self.n * self.n.saturating_sub(1) / 2;
        self.generate_edges().len() == expected
    }
}

pub fn irreflexive_cut(a: &str, b: &str) -> Result<bool, AlephError> {
    if a == b {
        return Err(AlephError::InvalidGeometry(
            "irreflexive violation: points conflated".to_string(),
        ));
    }
    Ok(true)
}

pub fn bounded_forall<T>(carrier: &[T], pred: impl Fn(&T) -> bool) -> bool {
    carrier.iter().all(pred)
}

pub fn bounded_exists<T>(carrier: &[T], pred: impl Fn(&T) -> bool) -> bool {
    carrier.iter().any(pred)
}

pub fn polygraph2_normal_form(term: &str) -> String {
    let mut cur = term.to_string();
    while cur.contains("<><>") {
        cur = cur.replace("<><>", "<>");
    }
    cur
}

pub struct AdjunctionCochain;

impl AdjunctionCochain {
    pub fn f_lift(x: i64) -> [i64; 2] {
        [x, 0]
    }

    pub fn g_retract(pair: [i64; 2]) -> i64 {
        pair[0]
    }

    pub fn verify_counit(test_values: &[i64]) -> bool {
        test_values
            .iter()
            .all(|&val| Self::g_retract(Self::f_lift(val)) == val)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DaggerArrow {
    pub src: String,
    pub tgt: String,
    pub label: String,
    pub reversed: bool,
}

impl DaggerArrow {
    pub fn new(src: &str, tgt: &str, label: &str) -> Self {
        Self {
            src: src.to_string(),
            tgt: tgt.to_string(),
            label: label.to_string(),
            reversed: false,
        }
    }

    pub fn dagger(&self) -> Self {
        Self {
            src: self.tgt.clone(),
            tgt: self.src.clone(),
            label: self.label.clone(),
            reversed: !self.reversed,
        }
    }

    pub fn verify_double_dagger(&self) -> bool {
        &self.dagger().dagger() == self
    }
}

pub fn debruijn_shift(node: &str, symbol: &str) -> String {
    let mut chars = node.chars();
    let _ = chars.next();
    let mut out: String = chars.collect();
    out.push_str(symbol);
    out
}

pub fn authority_filter(stage: &str) -> Result<&'static str, AlephError> {
    match stage {
        "proposal" => Ok("RED"),
        "verified_solver" => Ok("BLUE"),
        "human_signoff" => Ok("GREEN"),
        other => Err(AlephError::MalformedInput(format!("unknown stage: {other}"))),
    }
}

#[derive(Debug, Default)]
pub struct RGBChannel {
    pub red: BTreeSet<String>,
    pub blue: BTreeMap<String, bool>,
    pub green: BTreeSet<String>,
}

impl RGBChannel {
    pub fn propose_red(&mut self, prop_id: &str) {
        self.red.insert(prop_id.to_string());
        self.blue.remove(prop_id);
        self.green.remove(prop_id);
    }

    pub fn verify_blue(
        &mut self,
        prop_id: &str,
        verifier: impl FnOnce() -> bool,
    ) -> Result<bool, AlephError> {
        if !self.red.contains(prop_id) {
            return Err(AlephError::MalformedInput(
                "proposition not in Red channel".to_string(),
            ));
        }
        self.green.remove(prop_id);
        self.blue.remove(prop_id);
        let passed = verifier();
        self.blue.insert(prop_id.to_string(), passed);
        Ok(passed)
    }

    pub fn authorize_green(
        &mut self,
        prop_id: &str,
        policy: impl FnOnce() -> bool,
    ) -> Result<bool, AlephError> {
        self.green.remove(prop_id);
        if self.blue.get(prop_id) != Some(&true) {
            return Err(AlephError::MalformedInput(
                "a current passing check is required".to_string(),
            ));
        }
        let allowed = policy();
        if allowed {
            self.green.insert(prop_id.to_string());
        }
        Ok(allowed)
    }

    pub fn is_promoted_to_genesis(&self, _prop_id: &str) -> bool {
        false
    }
}

pub fn verify_finite_filtration(carriers: &[BTreeSet<usize>], max_cardinality: usize) -> bool {
    if carriers.iter().any(|c| c.len() > max_cardinality) {
        return false;
    }
    for i in 0..carriers.len().saturating_sub(1) {
        if !carriers[i].is_subset(&carriers[i + 1]) {
            return false;
        }
    }
    true
}

pub fn discrete_hodge_dimension_sum(
    dim_exact: isize,
    dim_coexact: isize,
    dim_harmonic: isize,
    dim_total: isize,
) -> bool {
    dim_exact >= 0
        && dim_coexact >= 0
        && dim_harmonic >= 0
        && dim_total >= 0
        && dim_exact + dim_coexact + dim_harmonic == dim_total
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HashimotoGraph {
    pub num_vertices: usize,
    pub num_undirected_edges: usize,
}

impl HashimotoGraph {
    pub fn num_directed_edges(&self) -> usize {
        2 * self.num_undirected_edges
    }
}

// ============================================================================
// 3. Downstream Applications & Verification Machinery
// ============================================================================

pub fn topological_relational_join(
    table_a: &[(String, String)],
    table_b: &[(String, String)],
) -> BTreeSet<(String, String, String)> {
    let mut out = BTreeSet::new();
    for (name, dept) in table_a {
        for (d2, bldg) in table_b {
            if dept == d2 {
                out.insert((name.clone(), dept.clone(), bldg.clone()));
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionState {
    Init,
    Sent,
    Closed,
}

#[derive(Debug, Clone)]
pub struct SessionChannel {
    pub state: SessionState,
}

impl Default for SessionChannel {
    fn default() -> Self {
        Self {
            state: SessionState::Init,
        }
    }
}

impl SessionChannel {
    pub fn send(&mut self, _msg: &str) -> Result<(), AlephError> {
        if self.state != SessionState::Init {
            return Err(AlephError::MalformedInput(format!(
                "linear violation: cannot send in state {:?}",
                self.state
            )));
        }
        self.state = SessionState::Sent;
        Ok(())
    }

    pub fn recv(&mut self) -> Result<&'static str, AlephError> {
        if self.state != SessionState::Sent {
            return Err(AlephError::MalformedInput(format!(
                "linear violation: cannot recv in state {:?}",
                self.state
            )));
        }
        self.state = SessionState::Closed;
        Ok("ACK")
    }

    pub fn is_closed(&self) -> bool {
        self.state == SessionState::Closed
    }
}

#[derive(Debug, Clone)]
pub struct DownstreamApplication {
    pub name: String,
    pub domain: String,
    pub layer: usize,
    pub authority_effect: String,
    pub genesis_effect: String,
}

impl DownstreamApplication {
    pub fn new(name: &str, domain: &str) -> Self {
        Self {
            name: name.to_string(),
            domain: domain.to_string(),
            layer: 3,
            authority_effect: "None".to_string(),
            genesis_effect: "None".to_string(),
        }
    }

    pub fn verify_fences(&self) -> bool {
        self.authority_effect == "None" && self.genesis_effect == "None" && self.layer == 3
    }
}

pub struct AlternationMonitor {
    pub max_depth: usize,
    pub history: Vec<(String, i64)>,
}

impl AlternationMonitor {
    pub const CANONICAL_ROUTES: [&'static str; 11] = [
        "ROUTE_REPAIR",
        "ROUTE_LIFT",
        "ROUTE_REFUSE",
        "ROUTE_HALT",
        "ROUTE_EXPAND",
        "ROUTE_COLLAPSE",
        "ROUTE_SEPARATE",
        "ROUTE_ORBIT",
        "ROUTE_CONTINUE",
        "ROUTE_DESCENT",
        "ROUTE_QUARANTINE",
    ];

    pub fn new(max_depth: usize) -> Self {
        Self {
            max_depth,
            history: Vec::new(),
        }
    }

    pub fn evaluate_step(&mut self, depth: usize, state: &str, progress: i64) -> &'static str {
        if depth > self.max_depth {
            return "ROUTE_REFUSE";
        }
        for (prev_state, prev_progress) in &self.history {
            if prev_state == state && progress <= *prev_progress {
                return "ROUTE_REPAIR";
            }
        }
        self.history.push((state.to_string(), progress));
        "ROUTE_CONTINUE"
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DDAEventRecord {
    pub budget: i64,
    pub c_in: i64,
    pub s_in: i64,
    pub op: String,
    pub cost: i64,
    pub c_out: i64,
    pub s_out: i64,
    pub d_in: i64,
    pub d_out: i64,
    pub obs_in: i64,
    pub obs_out: i64,
    pub delta: i64,
}

impl DDAEventRecord {
    pub fn fuel_conserved(&self) -> bool {
        self.budget >= 0
            && self.cost >= 0
            && self.c_in >= 0
            && self.c_out >= 0
            && self.budget >= self.cost
            && self.c_out == self.c_in + self.delta
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kleene3 {
    False,
    True,
    Unknown,
}

impl Kleene3 {
    pub fn and(a: Self, b: Self) -> Self {
        if a == Self::False || b == Self::False {
            Self::False
        } else if a == Self::True && b == Self::True {
            Self::True
        } else {
            Self::Unknown
        }
    }

    pub fn or(a: Self, b: Self) -> Self {
        if a == Self::True || b == Self::True {
            Self::True
        } else if a == Self::False && b == Self::False {
            Self::False
        } else {
            Self::Unknown
        }
    }

    pub fn kleene_not(a: Self) -> Self {
        match a {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
        }
    }

    pub fn evaluate_fuel_status(record: &DDAEventRecord) -> Self {
        if record.fuel_conserved() {
            Self::True
        } else {
            Self::Unknown
        }
    }
}

// ============================================================================
// 4. S(n) AST Codec + Wire Profiles + Tagged Packet Codec
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InnerBody {
    Arrow(MssnGlyph, MssnGlyph),
    Pair(MssnGlyph, MssnGlyph),
    Glyphs(Vec<MssnGlyph>),
}

impl InnerBody {
    pub fn to_wire(&self) -> String {
        match self {
            Self::Arrow(s, t) => format!("{}->{}", s.0, t.0),
            Self::Pair(a, b) => format!("{},{}", a.0, b.0),
            Self::Glyphs(gs) => gs.iter().map(|g| g.0).collect(),
        }
    }

    pub fn parse(text: &str) -> Result<Self, AlephError> {
        if let Some((a, b)) = text.split_once("->") {
            let mut ac = a.chars();
            let mut bc = b.chars();
            if let (Some(c1), None, Some(c2), None) =
                (ac.next(), ac.next(), bc.next(), bc.next())
            {
                return Ok(Self::Arrow(MssnGlyph::try_new(c1)?, MssnGlyph::try_new(c2)?));
            }
            return Err(AlephError::MalformedInput(format!(
                "invalid inner arrow body: {text:?}"
            )));
        }
        if let Some((a, b)) = text.split_once(',') {
            let mut ac = a.chars();
            let mut bc = b.chars();
            if let (Some(c1), None, Some(c2), None) =
                (ac.next(), ac.next(), bc.next(), bc.next())
            {
                return Ok(Self::Pair(MssnGlyph::try_new(c1)?, MssnGlyph::try_new(c2)?));
            }
            return Err(AlephError::MalformedInput(format!(
                "invalid inner pair body: {text:?}"
            )));
        }
        let glyphs: Result<Vec<_>, _> = text.chars().map(MssnGlyph::try_new).collect();
        Ok(Self::Glyphs(glyphs?))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnNode {
    GroundToken,
    SuppliedToken(MssnGlyph),
    RetainedPair(MssnGlyph, MssnGlyph),
    DirectedCut(MssnGlyph, MssnGlyph),
    SimplexCut(MssnGlyph, MssnGlyph),
    SectionLift { stage: u64, body: InnerBody },
    RetractionMap { stage: u64, body: InnerBody },
    NonDescent,
}

pub fn serialize_sn(node: &SnNode) -> String {
    match node {
        SnNode::GroundToken => "<>".to_string(),
        SnNode::SuppliedToken(m) => format!("<{}>", m.0),
        SnNode::RetainedPair(a, b) => format!("<{}{}>", a.0, b.0),
        SnNode::DirectedCut(s, t) => format!("<{}->{}>", s.0, t.0),
        SnNode::SimplexCut(v0, v1) => format!("[{},{}]", v0.0, v1.0),
        SnNode::SectionLift { stage, body } => format!("u_{stage}<{}>", body.to_wire()),
        SnNode::RetractionMap { stage, body } => format!("r_{stage}<{}>", body.to_wire()),
        SnNode::NonDescent => "NON_DESCENT".to_string(),
    }
}

pub fn deserialize_sn(wire: &str) -> Result<SnNode, AlephError> {
    if wire == "<>" {
        return Ok(SnNode::GroundToken);
    }
    if wire == "NON_DESCENT" {
        return Ok(SnNode::NonDescent);
    }
    if let Some(inner) = wire.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((a, b)) = inner.split_once(',') {
            let mut ac = a.chars();
            let mut bc = b.chars();
            if let (Some(c1), None, Some(c2), None) =
                (ac.next(), ac.next(), bc.next(), bc.next())
            {
                return Ok(SnNode::SimplexCut(
                    MssnGlyph::try_new(c1)?,
                    MssnGlyph::try_new(c2)?,
                ));
            }
        }
        return Err(AlephError::MalformedInput(format!(
            "invalid simplex cut: {wire:?}"
        )));
    }
    if let Some(rest) = wire.strip_prefix("u_") {
        if let Some((stage_s, body_s)) = rest.split_once('<').and_then(|(st, b)| {
            b.strip_suffix('>').map(|inner| (st, inner))
        }) {
            if !stage_s.is_empty() && stage_s.chars().all(|c| c.is_ascii_digit()) {
                let stage: u64 = stage_s.parse().map_err(|_| {
                    AlephError::MalformedInput(format!("invalid stage: {stage_s:?}"))
                })?;
                return Ok(SnNode::SectionLift {
                    stage,
                    body: InnerBody::parse(body_s)?,
                });
            }
        }
        return Err(AlephError::MalformedInput(format!(
            "invalid section lift: {wire:?}"
        )));
    }
    if let Some(rest) = wire.strip_prefix("r_") {
        if let Some((stage_s, body_s)) = rest.split_once('<').and_then(|(st, b)| {
            b.strip_suffix('>').map(|inner| (st, inner))
        }) {
            if !stage_s.is_empty() && stage_s.chars().all(|c| c.is_ascii_digit()) {
                let stage: u64 = stage_s.parse().map_err(|_| {
                    AlephError::MalformedInput(format!("invalid stage: {stage_s:?}"))
                })?;
                return Ok(SnNode::RetractionMap {
                    stage,
                    body: InnerBody::parse(body_s)?,
                });
            }
        }
        return Err(AlephError::MalformedInput(format!(
            "invalid retraction map: {wire:?}"
        )));
    }
    if let Some(inner) = wire.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        if let Some((a, b)) = inner.split_once("->") {
            let mut ac = a.chars();
            let mut bc = b.chars();
            if let (Some(c1), None, Some(c2), None) =
                (ac.next(), ac.next(), bc.next(), bc.next())
            {
                return Ok(SnNode::DirectedCut(
                    MssnGlyph::try_new(c1)?,
                    MssnGlyph::try_new(c2)?,
                ));
            }
            return Err(AlephError::MalformedInput(format!(
                "invalid directed cut: {wire:?}"
            )));
        }
        let chars: Vec<char> = inner.chars().collect();
        if chars.len() == 1 {
            return Ok(SnNode::SuppliedToken(MssnGlyph::try_new(chars[0])?));
        }
        if chars.len() == 2 {
            return Ok(SnNode::RetainedPair(
                MssnGlyph::try_new(chars[0])?,
                MssnGlyph::try_new(chars[1])?,
            ));
        }
    }
    Err(AlephError::MalformedInput(format!(
        "unrecognized S(n) wire token: {wire:?}"
    )))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnAst {
    Ground,
    NonDescent,
    Mark(String),
    Pair(String, String),
    Cut(String, String),
    Simplex(String, String),
    LegacyBody(String),
    U(String, Box<SnAst>),
    R(String, Box<SnAst>),
}

pub fn parse_sn(text: &str, profile: &str, max_depth: usize) -> Result<SnAst, AlephError> {
    if profile != "sn-wire-v1" && profile != "sn-wire-v2" {
        return Err(AlephError::MalformedInput(
            "declare sn-wire-v1 or sn-wire-v2".to_string(),
        ));
    }

    fn inner(s: &str, profile: &str, depth: usize, max_depth: usize) -> Result<SnAst, AlephError> {
        if depth > max_depth {
            return Err(AlephError::MalformedInput(
                "declared parse-depth budget exceeded".to_string(),
            ));
        }
        if s == "<>" {
            return Ok(SnAst::Ground);
        }
        if s == "NON_DESCENT" {
            return Ok(SnAst::NonDescent);
        }
        if let Some(body) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
            if let Some((a, b)) = body.split_once(',') {
                if a.len() == 1
                    && b.len() == 1
                    && a.chars().all(is_sigma36)
                    && b.chars().all(is_sigma36)
                {
                    return Ok(SnAst::Simplex(a.to_string(), b.to_string()));
                }
            }
        }
        if let Some(body) = s.strip_prefix('<').and_then(|x| x.strip_suffix('>')) {
            if let Some((a, b)) = body.split_once("->") {
                if a.len() == 1
                    && b.len() == 1
                    && a.chars().all(is_sigma36)
                    && b.chars().all(is_sigma36)
                {
                    return Ok(SnAst::Cut(a.to_string(), b.to_string()));
                }
            } else if body.len() == 1 && body.chars().all(is_sigma36) {
                return Ok(SnAst::Mark(body.to_string()));
            } else if body.len() == 2 && body.chars().all(is_sigma36) {
                return Ok(SnAst::Pair(body[..1].to_string(), body[1..].to_string()));
            }
        }
        if (s.starts_with("u_") || s.starts_with("r_")) && s.ends_with('>') {
            let op = &s[..1];
            if let Some((idx, body)) = s[2..s.len() - 1].split_once('<') {
                if !idx.is_empty() && idx.chars().all(|c| c.is_ascii_digit()) {
                    let parsed_body = if profile == "sn-wire-v1" {
                        let valid_legacy = body.chars().all(is_sigma36)
                            || body
                                .split_once("->")
                                .is_some_and(|(a, b)| {
                                    a.len() == 1
                                        && b.len() == 1
                                        && a.chars().all(is_sigma36)
                                        && b.chars().all(is_sigma36)
                                })
                            || body.split_once(',').is_some_and(|(a, b)| {
                                a.len() == 1
                                    && b.len() == 1
                                    && a.chars().all(is_sigma36)
                                    && b.chars().all(is_sigma36)
                            });
                        if !valid_legacy {
                            return Err(AlephError::MalformedInput(format!(
                                "Outside {profile}: {s:?}"
                            )));
                        }
                        SnAst::LegacyBody(body.to_string())
                    } else {
                        inner(body, profile, depth + 1, max_depth)?
                    };
                    return Ok(if op == "u" {
                        SnAst::U(idx.to_string(), Box::new(parsed_body))
                    } else {
                        SnAst::R(idx.to_string(), Box::new(parsed_body))
                    });
                }
            }
        }
        Err(AlephError::MalformedInput(format!(
            "Outside {profile}: {s:?}"
        )))
    }

    inner(text, profile, 0, max_depth)
}

pub fn render_sn(node: &SnAst, profile: &str) -> Result<String, AlephError> {
    if profile != "sn-wire-v1" && profile != "sn-wire-v2" {
        return Err(AlephError::MalformedInput(
            "declare sn-wire-v1 or sn-wire-v2".to_string(),
        ));
    }
    match node {
        SnAst::Ground => Ok("<>".to_string()),
        SnAst::NonDescent => Ok("NON_DESCENT".to_string()),
        SnAst::Mark(a) => Ok(format!("<{a}>")),
        SnAst::Pair(a, b) => Ok(format!("<{a}{b}>")),
        SnAst::Cut(a, b) => Ok(format!("<{a}->{b}>")),
        SnAst::Simplex(a, b) => Ok(format!("[{a},{b}]")),
        SnAst::LegacyBody(_) => Err(AlephError::MalformedInput(
            "cannot render standalone legacy_body".to_string(),
        )),
        SnAst::U(idx, body) | SnAst::R(idx, body) => {
            let op = if matches!(node, SnAst::U(_, _)) {
                "u"
            } else {
                "r"
            };
            let payload = if profile == "sn-wire-v1" {
                match &**body {
                    SnAst::LegacyBody(b) => b.clone(),
                    _ => {
                        return Err(AlephError::MalformedInput(
                            "v1 requires a legacy body".to_string(),
                        ))
                    }
                }
            } else {
                render_sn(body, profile)?
            };
            Ok(format!("{op}_{idx}<{payload}>"))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Packet {
    Ground,
    Atom(String),
    Composite(Vec<Packet>),
}

pub fn parse_packet(text: &str, max_depth: usize) -> Result<Packet, AlephError> {
    if text.is_empty() || !text.chars().all(is_gamma38) {
        return Err(AlephError::MalformedInput(
            "outside the declared Gamma38 alphabet".to_string(),
        ));
    }
    let chars: Vec<char> = text.chars().collect();

    fn parse_at(
        chars: &[char],
        mut pos: usize,
        depth: usize,
        max_depth: usize,
    ) -> Result<(Packet, usize), AlephError> {
        if depth > max_depth {
            return Err(AlephError::MalformedInput(
                "declared parse-depth budget exceeded".to_string(),
            ));
        }
        if pos >= chars.len() || chars[pos] != '<' {
            return Err(AlephError::MalformedInput(format!("expected '<' at {pos}")));
        }
        pos += 1;
        if pos >= chars.len() {
            return Err(AlephError::MalformedInput("unclosed packet".to_string()));
        }
        if chars[pos] == '>' {
            return Ok((Packet::Ground, pos + 1));
        }
        if chars[pos] == '<' {
            let mut children = Vec::new();
            while pos < chars.len() && chars[pos] == '<' {
                let (child, np) = parse_at(chars, pos, depth + 1, max_depth)?;
                children.push(child);
                pos = np;
            }
            if pos >= chars.len() || chars[pos] != '>' {
                return Err(AlephError::MalformedInput(
                    "composite must contain packets only and close".to_string(),
                ));
            }
            return Ok((Packet::Composite(children), pos + 1));
        }
        let begin = pos;
        while pos < chars.len() && is_sigma36(chars[pos]) {
            pos += 1;
        }
        if pos == begin || pos >= chars.len() || chars[pos] != '>' {
            return Err(AlephError::MalformedInput(
                "atom must contain one or more Sigma36 glyphs".to_string(),
            ));
        }
        let val: String = chars[begin..pos].iter().collect();
        Ok((Packet::Atom(val), pos + 1))
    }

    let (pkt, end) = parse_at(&chars, 0, 0, max_depth)?;
    if end != chars.len() {
        return Err(AlephError::MalformedInput(format!(
            "unconsumed characters at {end}"
        )));
    }
    Ok(pkt)
}

pub fn render_packet(packet: &Packet) -> String {
    match packet {
        Packet::Ground => "<>".to_string(),
        Packet::Atom(v) => format!("<{v}>"),
        Packet::Composite(children) => {
            let inner: String = children.iter().map(render_packet).collect();
            format!("<{inner}>")
        }
    }
}

pub fn packet_atom(text: &str) -> Result<Packet, AlephError> {
    if text.is_empty() || !text.chars().all(is_sigma36) {
        return Err(AlephError::MalformedInput(
            "atom payload must be a nonempty Sigma36 word".to_string(),
        ));
    }
    Ok(Packet::Atom(text.to_string()))
}

pub fn packet_term(head: &str, args: Vec<Packet>) -> Result<Packet, AlephError> {
    let mut children = Vec::with_capacity(1 + args.len());
    children.push(packet_atom(head)?);
    children.extend(args);
    Ok(Packet::Composite(children))
}

pub fn encode_sn(node: &SnAst) -> Result<Packet, AlephError> {
    match node {
        SnAst::Ground => Ok(Packet::Ground),
        SnAst::NonDescent => packet_atom("nondescent"),
        SnAst::Mark(a) => packet_term("mark", vec![packet_atom(a)?]),
        SnAst::Pair(a, b) => packet_term("pair", vec![packet_atom(a)?, packet_atom(b)?]),
        SnAst::Cut(a, b) => packet_term("cut", vec![packet_atom(a)?, packet_atom(b)?]),
        SnAst::Simplex(a, b) => packet_term("simplex", vec![packet_atom(a)?, packet_atom(b)?]),
        SnAst::LegacyBody(body) => {
            if let Some((a, b)) = body.split_once("->") {
                packet_term("bodycut", vec![packet_atom(a)?, packet_atom(b)?])
            } else if let Some((a, b)) = body.split_once(',') {
                packet_term("bodypair", vec![packet_atom(a)?, packet_atom(b)?])
            } else if body.is_empty() {
                packet_term("bodyword", vec![Packet::Ground])
            } else {
                packet_term("bodyword", vec![packet_atom(body)?])
            }
        }
        SnAst::U(idx, body) => packet_term("u", vec![packet_atom(idx)?, encode_sn(body)?]),
        SnAst::R(idx, body) => packet_term("r", vec![packet_atom(idx)?, encode_sn(body)?]),
    }
}

pub fn decode_sn(packet: &Packet, profile: &str, max_depth: usize) -> Result<SnAst, AlephError> {
    fn decode(p: &Packet, depth: usize, max_depth: usize) -> Result<SnAst, AlephError> {
        if depth > max_depth {
            return Err(AlephError::MalformedInput(
                "declared decode-depth budget exceeded".to_string(),
            ));
        }
        match p {
            Packet::Ground => Ok(SnAst::Ground),
            Packet::Atom(v) if v == "nondescent" => Ok(SnAst::NonDescent),
            Packet::Composite(children) if !children.is_empty() => {
                let Packet::Atom(head) = &children[0] else {
                    return Err(AlephError::MalformedInput(
                        "missing declared constructor tag".to_string(),
                    ));
                };
                let args = &children[1..];
                match head.as_str() {
                    "mark" => {
                        if args.len() != 1 {
                            return Err(AlephError::MalformedInput("wrong arity".to_string()));
                        }
                        let Packet::Atom(v) = &args[0] else {
                            return Err(AlephError::MalformedInput("expected atom".to_string()));
                        };
                        Ok(SnAst::Mark(v.clone()))
                    }
                    "pair" | "cut" | "simplex" => {
                        if args.len() != 2 {
                            return Err(AlephError::MalformedInput("wrong arity".to_string()));
                        }
                        let (Packet::Atom(a), Packet::Atom(b)) = (&args[0], &args[1]) else {
                            return Err(AlephError::MalformedInput("expected atoms".to_string()));
                        };
                        Ok(match head.as_str() {
                            "pair" => SnAst::Pair(a.clone(), b.clone()),
                            "cut" => SnAst::Cut(a.clone(), b.clone()),
                            _ => SnAst::Simplex(a.clone(), b.clone()),
                        })
                    }
                    "bodyword" if args.len() == 1 => match &args[0] {
                        Packet::Ground => Ok(SnAst::LegacyBody(String::new())),
                        Packet::Atom(v) => Ok(SnAst::LegacyBody(v.clone())),
                        _ => Err(AlephError::MalformedInput(
                            "invalid legacy word body".to_string(),
                        )),
                    },
                    "bodycut" | "bodypair" if args.len() == 2 => {
                        let (Packet::Atom(a), Packet::Atom(b)) = (&args[0], &args[1]) else {
                            return Err(AlephError::MalformedInput(
                                "invalid legacy pair body".to_string(),
                            ));
                        };
                        let sep = if head == "bodycut" { "->" } else { "," };
                        Ok(SnAst::LegacyBody(format!("{a}{sep}{b}")))
                    }
                    "u" | "r" if args.len() == 2 => {
                        let Packet::Atom(idx) = &args[0] else {
                            return Err(AlephError::MalformedInput(
                                "expected index atom".to_string(),
                            ));
                        };
                        let body = decode(&args[1], depth + 1, max_depth)?;
                        Ok(if head == "u" {
                            SnAst::U(idx.clone(), Box::new(body))
                        } else {
                            SnAst::R(idx.clone(), Box::new(body))
                        })
                    }
                    _ => Err(AlephError::MalformedInput(
                        "unknown tag or constructor arity".to_string(),
                    )),
                }
            }
            _ => Err(AlephError::MalformedInput(
                "missing declared constructor tag".to_string(),
            )),
        }
    }

    let node = decode(packet, 0, max_depth)?;
    let rendered = render_sn(&node, profile)?;
    if parse_sn(&rendered, profile, max_depth)? != node {
        return Err(AlephError::MalformedInput(
            "decoded value is not in selected S(n) profile".to_string(),
        ));
    }
    if &encode_sn(&node)? != packet {
        return Err(AlephError::MalformedInput(
            "noncanonical or undeclared codec shape".to_string(),
        ));
    }
    Ok(node)
}

pub fn wire_issue(text: &str, profile: &str, max_depth: usize) -> Option<String> {
    if !matches!(profile, "sn-wire-v1" | "sn-wire-v2" | "mss-boundary-v1") {
        return Some(format!("Unknown explicit profile: {profile}"));
    }
    if profile == "mss-boundary-v1" {
        match parse_packet(text, max_depth) {
            Ok(p) if render_packet(&p) == text => None,
            Ok(_) => Some("Exact spelling round trip failed".to_string()),
            Err(e) => Some(e.to_string()),
        }
    } else {
        match parse_sn(text, profile, max_depth).and_then(|n| render_sn(&n, profile)) {
            Ok(r) if r == text => None,
            Ok(_) => Some("Exact spelling round trip failed".to_string()),
            Err(e) => Some(e.to_string()),
        }
    }
}

// ============================================================================
// 5. WIR, Chromaticity & Mirror Witness Checks
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WirReport {
    pub carrier_size: usize,
    pub primitive_endpoint_arity: usize,
    pub asserted_pair_count: usize,
    pub witness_occurrence_count: usize,
}

pub fn verify_wir(
    carrier: &[&str],
    counts: &BTreeMap<(&str, &str), usize>,
    require_inhabited: bool,
) -> Result<WirReport, AlephError> {
    let vertices: BTreeSet<&str> = carrier.iter().copied().collect();
    if vertices.len() != carrier.len() {
        return Err(AlephError::MalformedInput(
            "carrier identities must be unique".to_string(),
        ));
    }
    let mut edges = Vec::new();
    let mut total_occ = 0usize;
    for (&(a, b), &count) in counts {
        if !vertices.contains(a) || !vertices.contains(b) {
            return Err(AlephError::MalformedInput("undeclared endpoint".to_string()));
        }
        if count > 0 {
            if a == b {
                return Err(AlephError::InvalidGeometry(
                    "irreflexivity violated".to_string(),
                ));
            }
            edges.push((a, b));
        }
        total_occ = total_occ
            .checked_add(count)
            .ok_or_else(|| AlephError::ArithmeticOverflow("witness count overflow".to_string()))?;
    }
    if require_inhabited && edges.is_empty() {
        return Err(AlephError::MalformedInput(
            "no inhabited primitive distinction".to_string(),
        ));
    }
    Ok(WirReport {
        carrier_size: carrier.len(),
        primitive_endpoint_arity: 2,
        asserted_pair_count: edges.len(),
        witness_occurrence_count: total_occ,
    })
}

pub fn minimum_tag_values(
    vertices: &[&str],
    edges: &[(&str, &str)],
    max_vertices: usize,
) -> Result<usize, AlephError> {
    let mut index = BTreeMap::new();
    for (i, &v) in vertices.iter().enumerate() {
        if index.insert(v, i).is_some() {
            return Err(AlephError::MalformedInput(
                "repeated vertex identity".to_string(),
            ));
        }
    }
    if vertices.len() > max_vertices {
        return Err(AlephError::OutOfRange {
            field: "vertices".to_string(),
            detail: "declared finite search budget exceeded".to_string(),
        });
    }
    let mut indexed = Vec::with_capacity(edges.len());
    for &(a, b) in edges {
        let &ia = index.get(a).ok_or_else(|| {
            AlephError::MalformedInput("edge endpoint not in vertices".to_string())
        })?;
        let &ib = index.get(b).ok_or_else(|| {
            AlephError::MalformedInput("edge endpoint not in vertices".to_string())
        })?;
        if ia == ib {
            return Err(AlephError::InvalidGeometry(
                "edges must have distinct endpoints".to_string(),
            ));
        }
        indexed.push((ia, ib));
    }
    if vertices.is_empty() {
        return Ok(0);
    }
    let n = vertices.len();
    for k in 1..=n {
        let total = k.pow(n as u32);
        let mut tags = vec![0usize; n];
        for idx in 0..total {
            let mut tmp = idx;
            for slot in tags.iter_mut().rev() {
                *slot = tmp % k;
                tmp /= k;
            }
            if indexed.iter().all(|&(a, b)| tags[a] != tags[b]) {
                return Ok(k);
            }
        }
    }
    Err(AlephError::InternalInvariant(
        "unique labels always color a finite loop-free graph".to_string(),
    ))
}

pub fn run_mirror_checks() -> Result<(), AlephError> {
    const UNITS: [usize; 4] = [1, 5, 7, 11];
    const SWAP: [usize; 4] = [1, 0, 3, 2];
    const REPORTS: [usize; 4] = [1, 1, 3, 3];

    let descends = |values: &[i64; 4]| -> bool {
        (0..4).all(|i| (0..4).all(|j| REPORTS[i] != REPORTS[j] || values[i] == values[j]))
    };
    let has_uniform_law = |values: &[i64; 4], coeff: i64| -> bool {
        (0..4).all(|i| values[SWAP[i]] == coeff * values[i])
    };
    let is_character = |values: &[i64; 4]| -> bool {
        values[0] == 1
            && (0..4).all(|i| {
                (0..4).all(|j| {
                    let prod = (UNITS[i] * UNITS[j]) % 12;
                    UNITS
                        .iter()
                        .position(|&u| u == prod)
                        .is_some_and(|k| values[k] == values[i] * values[j])
                })
            })
    };

    let mut tables = Vec::with_capacity(16);
    for mask in 0..16usize {
        let t = [
            if (mask & 8) == 0 { 1 } else { -1 },
            if (mask & 4) == 0 { 1 } else { -1 },
            if (mask & 2) == 0 { 1 } else { -1 },
            if (mask & 1) == 0 { 1 } else { -1 },
        ];
        tables.push(t);
    }

    let local_agreement: Vec<[i64; 4]> = tables
        .iter()
        .copied()
        .filter(|v| v[0] == v[1])
        .collect();
    if local_agreement.len() != 8 || local_agreement.iter().filter(|v| descends(v)).count() != 4 {
        return Err(AlephError::InternalInvariant(
            "mirror local agreement check failed".to_string(),
        ));
    }
    for v in &tables {
        for coeff in [1, -1] {
            if has_uniform_law(v, coeff)
                && ((v[0] == v[1]) != (v[2] == v[3]) || descends(v) != (coeff == 1))
            {
                return Err(AlephError::InternalInvariant(
                    "mirror uniform law check failed".to_string(),
                ));
            }
        }
    }
    let characters: Vec<[i64; 4]> = tables.iter().copied().filter(is_character).collect();
    if characters
        != vec![
            [1, 1, 1, 1],
            [1, 1, -1, -1],
            [1, -1, 1, -1],
            [1, -1, -1, 1],
        ]
    {
        return Err(AlephError::InternalInvariant(
            "mirror character set mismatch".to_string(),
        ));
    }

    // Exact rational reflection variance check
    let q1_4 = ExactRational::try_new(1, 4)?;
    let q3_4 = ExactRational::try_new(3, 4)?;
    let half = ExactRational::try_new(1, 2)?;
    let mean = q1_4.checked_add(q3_4)?.checked_mul(half)?;
    let d0 = q1_4.checked_sub(mean)?;
    let d1 = q3_4.checked_sub(mean)?;
    let var = d0
        .checked_mul(d0)?
        .checked_add(d1.checked_mul(d1)?)?
        .checked_mul(half)?;
    if var != ExactRational::try_new(1, 16)? {
        return Err(AlephError::InternalInvariant(
            "reflection variance mismatch".to_string(),
        ));
    }

    // Unimodular shear check
    for shear in [0i64, 1, 2, 10, 1_000_000] {
        let basis = [[1i64, shear], [0, 1]];
        let inv = [[1i64, -shear], [0, 1]];
        let p00 = basis[0][0] * inv[0][0] + basis[0][1] * inv[1][0];
        let p01 = basis[0][0] * inv[0][1] + basis[0][1] * inv[1][1];
        let p10 = basis[1][0] * inv[0][0] + basis[1][1] * inv[1][0];
        let p11 = basis[1][0] * inv[0][1] + basis[1][1] * inv[1][1];
        if [[p00, p01], [p10, p11]] != [[1, 0], [0, 1]] {
            return Err(AlephError::InternalInvariant(
                "unimodular shear inverse mismatch".to_string(),
            ));
        }
    }
    Ok(())
}
