//! Host-declared seat cover.
//!
//! AuthorityEffect: None.
//!
//! NoGlue is a seat-section result and not an instance obstruction.
//! This sprint does not deploy or wire an entrypoint.
//! Proposed WO-014 owns deployment.
//! No bench file is part of this module.

use std::collections::{BTreeMap, BTreeSet};

use omega_homology::graph_f2::{GraphCohomologyF2, GraphF2Error};
use omega_number_theory::gf2::F2Vector;
use omega_sheaf_theory::finite_report_gluing::{
    FunctionCover, FunctionGlueDecision, GluingRefusal,
};
use omega_symbol_game_runtime::f2::{F2Matrix, GaugeBoard, GaugeVerdict};
use omega_symbol_game_runtime::strict_json::parse_with_limit;
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::{Map, Value};

use crate::evidence::sha256_ref;
use crate::stage::ports::Refusal;
use crate::wire_json::python_ascii_json;

pub const SEAT_REPLY_SCHEMA: &str = "omega.woland.seat-reply.v1";
pub const SEAT_GLUING_SCHEMA: &str = "omega.woland.seat-cover-gluing.v1";
pub const SEAT_REPLY_MAX_BYTES: usize = 65_536;
pub const LOCUS: &str = "omega_woland::seat_cover";

pub const SEAT_REFUSAL_CODES: [&str; 18] = [
    "SEAT_REPLY_NOT_JSON",
    "SEAT_REPLY_SHAPE",
    "SEAT_REPLY_SCHEMA_VERSION",
    "SEAT_REPLY_AUTHORITY",
    "SEAT_REPLY_KIND_MISMATCH",
    "SEAT_REPLY_VALUE_NOT_BIT",
    "SEAT_REPLY_VALUE_OUTSIDE_ALPHABET",
    "SEAT_REPLY_DUPLICATE_POINT",
    "SEAT_REPLY_POINT_OUTSIDE_CONTEXT",
    "SEAT_REPLY_POINT_MISSING",
    "SEAT_UNKNOWN",
    "SEAT_DUPLICATE_REPLY",
    "SEAT_REPLY_MISSING",
    "SEAT_COVER_EMPTY_CONTEXT",
    "SEAT_COVER_DECLARATION_INVALID",
    "SEAT_COVER_TOO_LARGE",
    "SEAT_COVER_KERNEL_INCONSISTENT",
    "SEAT_GLUING_REPLAY_MISMATCH",
];

const BUDGET_VERTICES: usize = 4096;
const BUDGET_EDGES: usize = 4096;
const BUDGET_PRODUCT: usize = 1 << 22;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SectionKind {
    Function,
    GaugeF2,
}

impl SectionKind {
    fn wire(self) -> &'static str {
        match self {
            SectionKind::Function => "FUNCTION",
            SectionKind::GaugeF2 => "GAUGE_F2",
        }
    }

    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "FUNCTION" => Some(SectionKind::Function),
            "GAUGE_F2" => Some(SectionKind::GaugeF2),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatCoverDeclaration {
    kind: SectionKind,
    target: BTreeSet<String>,
    contexts: BTreeMap<String, BTreeSet<String>>,
    alphabet: BTreeSet<String>,
}

impl SeatCoverDeclaration {
    pub fn function(
        target: &[&str],
        contexts: &[(&str, &[&str])],
        alphabet: &[&str],
    ) -> Result<Self, Refusal> {
        Self::build(SectionKind::Function, target, contexts, alphabet)
    }

    pub fn gauge(target: &[&str], contexts: &[(&str, &[&str])]) -> Result<Self, Refusal> {
        Self::build(SectionKind::GaugeF2, target, contexts, &[])
    }

    /// Test seam. Leaks the returned slices for the duration of the process.
    #[doc(hidden)]
    pub fn contexts_for_test<'a>(&'a self, ids: &[&str]) -> Vec<(&'a str, &'a [&'a str])> {
        ids.iter()
            .filter_map(|id| {
                let points = self.contexts.get(*id)?;
                let leaked_points: Vec<&'static str> = points
                    .iter()
                    .map(|point| &*Box::leak(point.clone().into_boxed_str()))
                    .collect();
                let leaked_points: &'static [&'static str] =
                    Box::leak(leaked_points.into_boxed_slice());
                let seat: &'static str = Box::leak((*id).to_string().into_boxed_str());
                Some((seat, leaked_points))
            })
            .collect()
    }

    fn build(
        kind: SectionKind,
        target: &[&str],
        contexts: &[(&str, &[&str])],
        alphabet: &[&str],
    ) -> Result<Self, Refusal> {
        if contexts.iter().any(|(_, points)| points.is_empty()) {
            return Err(refuse(
                "SEAT_COVER_EMPTY_CONTEXT",
                "a declared context is empty",
            ));
        }
        let mut target_set = BTreeSet::new();
        for point in target {
            if !target_set.insert((*point).to_string()) {
                return Err(refuse(
                    "SEAT_COVER_DECLARATION_INVALID",
                    "duplicate target point",
                ));
            }
        }
        let mut alphabet_set = BTreeSet::new();
        for value in alphabet {
            if !alphabet_set.insert((*value).to_string()) {
                return Err(refuse(
                    "SEAT_COVER_DECLARATION_INVALID",
                    "duplicate alphabet value",
                ));
            }
        }
        let mut context_map = BTreeMap::new();
        for (seat, points) in contexts {
            if context_map.contains_key(*seat) {
                return Err(refuse(
                    "SEAT_COVER_DECLARATION_INVALID",
                    "duplicate seat",
                ));
            }
            let mut domain = BTreeSet::new();
            for point in *points {
                if !target_set.contains(*point) {
                    return Err(refuse(
                        "SEAT_COVER_DECLARATION_INVALID",
                        "context point is outside the target",
                    ));
                }
                if !domain.insert((*point).to_string()) {
                    return Err(refuse(
                        "SEAT_COVER_DECLARATION_INVALID",
                        "duplicate context point",
                    ));
                }
            }
            context_map.insert((*seat).to_string(), domain);
        }
        if kind == SectionKind::GaugeF2 {
            let seats: Vec<&String> = context_map.keys().collect();
            let mut edges = 0usize;
            for left in 0..seats.len() {
                for right in (left + 1)..seats.len() {
                    if context_map[seats[left]]
                        .intersection(&context_map[seats[right]])
                        .next()
                        .is_some()
                    {
                        edges += 1;
                    }
                }
            }
            let vertices = seats.len();
            if vertices > BUDGET_VERTICES
                || edges > BUDGET_EDGES
                || vertices.saturating_mul(edges) > BUDGET_PRODUCT
            {
                return Err(refuse(
                    "SEAT_COVER_TOO_LARGE",
                    "the nerve exceeds the graph budget",
                ));
            }
        }
        Ok(Self {
            kind,
            target: target_set,
            contexts: context_map,
            alphabet: alphabet_set,
        })
    }

    fn uncovered(&self) -> Vec<String> {
        let covered: BTreeSet<&String> = self.contexts.values().flatten().collect();
        self.target
            .iter()
            .filter(|point| !covered.contains(*point))
            .cloned()
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeatValues {
    Function(BTreeMap<String, String>),
    GaugeF2(BTreeMap<String, bool>),
}

impl SeatValues {
    fn kind(&self) -> SectionKind {
        match self {
            SeatValues::Function(_) => SectionKind::Function,
            SeatValues::GaugeF2(_) => SectionKind::GaugeF2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatReply {
    pub seat_id: String,
    pub values: SeatValues,
}

impl SeatReply {
    pub fn parse(raw: &[u8], decl: &SeatCoverDeclaration) -> Result<Self, Refusal> {
        let value = parse_with_limit(raw, SEAT_REPLY_MAX_BYTES)
            .map_err(|_| refuse("SEAT_REPLY_NOT_JSON", "seat reply is not JSON"))?;
        let object = value.as_object().ok_or_else(|| {
            refuse("SEAT_REPLY_SHAPE", "seat reply is not an object")
        })?;
        require_keys(
            object,
            &[
                "schema_version",
                "seat_id",
                "kind",
                "values",
                "authority_effect",
            ],
        )?;
        let schema = expect_string(object, "schema_version")?;
        if schema != SEAT_REPLY_SCHEMA {
            return Err(refuse(
                "SEAT_REPLY_SCHEMA_VERSION",
                "seat reply schema version",
            ));
        }
        let authority = expect_string(object, "authority_effect")?;
        if authority != "None" {
            return Err(refuse(
                "SEAT_REPLY_AUTHORITY",
                "seat reply authority effect",
            ));
        }
        let kind_raw = expect_string(object, "kind")?;
        let kind = SectionKind::parse(kind_raw).ok_or_else(|| {
            refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind")
        })?;
        if kind != decl.kind {
            return Err(refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind"));
        }
        let seat_id = expect_string(object, "seat_id")?.to_string();
        let context = decl.contexts.get(&seat_id).ok_or_else(|| {
            refuse("SEAT_UNKNOWN", "seat is not in the declaration")
        })?;
        let rows = object.get("values").and_then(Value::as_array).ok_or_else(|| {
            refuse("SEAT_REPLY_SHAPE", "seat reply values")
        })?;
        let mut seen = BTreeSet::new();
        let mut function = BTreeMap::new();
        let mut gauge = BTreeMap::new();
        let lexemes = if kind == SectionKind::GaugeF2 {
            Some(gauge_value_lexemes(raw)?)
        } else {
            None
        };
        for (index, row) in rows.iter().enumerate() {
            let row = row.as_object().ok_or_else(|| {
                refuse("SEAT_REPLY_SHAPE", "seat reply value row")
            })?;
            require_keys(row, &["point", "value"])?;
            let point = expect_string(row, "point")?.to_string();
            if !seen.insert(point.clone()) {
                return Err(refuse(
                    "SEAT_REPLY_DUPLICATE_POINT",
                    "duplicate point in a seat reply",
                ));
            }
            if !context.contains(&point) {
                return Err(refuse(
                    "SEAT_REPLY_POINT_OUTSIDE_CONTEXT",
                    "point is outside the declared context",
                ));
            }
            match kind {
                SectionKind::GaugeF2 => {
                    let lexeme = lexemes
                        .as_ref()
                        .and_then(|items| items.get(index))
                        .map(|item| item.get())
                        .ok_or_else(|| refuse("SEAT_REPLY_SHAPE", "seat reply value row"))?;
                    gauge.insert(point, gauge_bit_lexeme(lexeme)?);
                }
                SectionKind::Function => {
                    let raw_value = row.get("value").ok_or_else(|| {
                        refuse("SEAT_REPLY_SHAPE", "missing function value")
                    })?;
                    let text = raw_value.as_str().ok_or_else(|| {
                        refuse(
                            "SEAT_REPLY_VALUE_OUTSIDE_ALPHABET",
                            "function value is outside the alphabet",
                        )
                    })?;
                    if !decl.alphabet.contains(text) {
                        return Err(refuse(
                            "SEAT_REPLY_VALUE_OUTSIDE_ALPHABET",
                            "function value is outside the alphabet",
                        ));
                    }
                    function.insert(point, text.to_string());
                }
            }
        }
        for point in context {
            let present = match kind {
                SectionKind::GaugeF2 => gauge.contains_key(point),
                SectionKind::Function => function.contains_key(point),
            };
            if !present {
                return Err(refuse(
                    "SEAT_REPLY_POINT_MISSING",
                    "a declared point has no value",
                ));
            }
        }
        let values = match kind {
            SectionKind::Function => SeatValues::Function(function),
            SectionKind::GaugeF2 => SeatValues::GaugeF2(gauge),
        };
        Ok(Self { seat_id, values })
    }

    pub fn gauge(
        seat_id: &str,
        bits: &BTreeMap<String, u8>,
        decl: &SeatCoverDeclaration,
    ) -> Result<Self, Refusal> {
        if decl.kind != SectionKind::GaugeF2 {
            return Err(refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind"));
        }
        let context = decl.contexts.get(seat_id).ok_or_else(|| {
            refuse("SEAT_UNKNOWN", "seat is not in the declaration")
        })?;
        let mut values = BTreeMap::new();
        for (point, bit) in bits {
            if !context.contains(point) {
                return Err(refuse(
                    "SEAT_REPLY_POINT_OUTSIDE_CONTEXT",
                    "point is outside the declared context",
                ));
            }
            let flag = match bit {
                0 => false,
                1 => true,
                _ => {
                    return Err(refuse(
                        "SEAT_REPLY_VALUE_NOT_BIT",
                        "gauge value is not 0 or 1",
                    ))
                }
            };
            values.insert(point.clone(), flag);
        }
        for point in context {
            if !values.contains_key(point) {
                return Err(refuse(
                    "SEAT_REPLY_POINT_MISSING",
                    "a declared point has no value",
                ));
            }
        }
        Ok(Self {
            seat_id: seat_id.to_string(),
            values: SeatValues::GaugeF2(values),
        })
    }
}

/// Seat-section gluing on the declared nerve.
///
/// `NoGlue` is a seat-section result and not an instance obstruction.
/// A gauge `Glue` section is unique up to the one global flip.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeatGluing {
    Glue { global: SeatValues },
    /// Seat sections have no common section on the declared nerve.
    /// This is a seat-section result and not an instance obstruction.
    NoGlue(NoGlueCertificate),
    Ambiguous {
        witness: AmbiguityWitness,
        representative: SeatValues,
    },
}

impl SeatGluing {
    pub fn kind(&self) -> SectionKind {
        match self {
            SeatGluing::Glue { global } => global.kind(),
            SeatGluing::Ambiguous { representative, .. } => representative.kind(),
            SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap { .. }) => {
                SectionKind::Function
            }
            SeatGluing::NoGlue(NoGlueCertificate::NonConstantGaugeOverlap { .. }) => {
                SectionKind::GaugeF2
            }
            SeatGluing::NoGlue(NoGlueCertificate::OddCycle { .. }) => SectionKind::GaugeF2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NoGlueCertificate {
    ConflictingOverlap {
        left: String,
        right: String,
        point: String,
        left_value: String,
        right_value: String,
    },
    NonConstantGaugeOverlap {
        left: String,
        right: String,
        same_at: String,
        differs_at: String,
    },
    /// `even_subgraph` is the even subgraph `parity_certificate` returns.
    /// This module does not search for a shorter cycle.
    OddCycle {
        nerve_edges: Vec<(String, String)>,
        overlap_difference: Vec<u8>,
        even_subgraph: Vec<u8>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AmbiguityWitness {
    UncoveredPoints(Vec<String>),
    DisconnectedNerve { components: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatGluingReceipt {
    verdict_value: SeatGluing,
    declaration_sha256: String,
    reply_sha256: BTreeMap<String, String>,
}

impl SeatGluingReceipt {
    pub fn verdict(&self) -> &SeatGluing {
        &self.verdict_value
    }

    pub fn to_json(&self) -> Result<String, Refusal> {
        let mut root = Map::new();
        root.insert(
            "schema_version".into(),
            Value::String(SEAT_GLUING_SCHEMA.into()),
        );
        root.insert("authority_effect".into(), Value::String("None".into()));
        root.insert(
            "declaration_sha256".into(),
            Value::String(self.declaration_sha256.clone()),
        );
        let replies = self
            .reply_sha256
            .iter()
            .map(|(seat, digest)| (seat.clone(), Value::String(digest.clone())))
            .collect();
        root.insert("reply_sha256".into(), Value::Object(replies));
        root.insert("verdict".into(), verdict_json(&self.verdict_value));
        compact_json(&Value::Object(root))
    }

    pub fn from_json(raw: &[u8]) -> Result<Self, Refusal> {
        let value = parse_with_limit(raw, SEAT_REPLY_MAX_BYTES).map_err(|_| replay_mismatch())?;
        let object = value.as_object().ok_or_else(replay_mismatch)?;
        require_keys(
            object,
            &[
                "schema_version",
                "authority_effect",
                "declaration_sha256",
                "reply_sha256",
                "verdict",
            ],
        )
        .map_err(|_| replay_mismatch())?;
        let schema = expect_string(object, "schema_version").map_err(|_| replay_mismatch())?;
        if schema != SEAT_GLUING_SCHEMA {
            return Err(replay_mismatch());
        }
        let authority = expect_string(object, "authority_effect").map_err(|_| replay_mismatch())?;
        if authority != "None" {
            return Err(replay_mismatch());
        }
        let declaration_sha256 =
            expect_string(object, "declaration_sha256").map_err(|_| replay_mismatch())?;
        if !declaration_sha256.starts_with("sha256:") {
            return Err(replay_mismatch());
        }
        let reply_object = object
            .get("reply_sha256")
            .and_then(Value::as_object)
            .ok_or_else(replay_mismatch)?;
        let mut reply_sha256 = BTreeMap::new();
        for (seat, digest) in reply_object {
            let digest = digest.as_str().ok_or_else(replay_mismatch)?;
            if !digest.starts_with("sha256:") {
                return Err(replay_mismatch());
            }
            reply_sha256.insert(seat.clone(), digest.to_string());
        }
        let verdict_value = verdict_from_json(
            object.get("verdict").ok_or_else(replay_mismatch)?,
        )?;
        Ok(Self {
            verdict_value,
            declaration_sha256: declaration_sha256.to_string(),
            reply_sha256,
        })
    }
}

pub fn glue_seat_replies(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<SeatGluingReceipt, Refusal> {
    let mut seen = BTreeSet::new();
    for reply in replies {
        if !seen.insert(reply.seat_id.clone()) {
            return Err(refuse("SEAT_DUPLICATE_REPLY", "duplicate seat reply"));
        }
        if !decl.contexts.contains_key(&reply.seat_id) {
            return Err(refuse("SEAT_UNKNOWN", "seat is not in the declaration"));
        }
        if reply.values.kind() != decl.kind {
            return Err(refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind"));
        }
    }
    for seat in decl.contexts.keys() {
        if !seen.contains(seat) {
            return Err(refuse("SEAT_REPLY_MISSING", "a declared seat has no reply"));
        }
    }
    let verdict_value = match decl.kind {
        SectionKind::Function => glue_function(decl, replies)?,
        SectionKind::GaugeF2 => glue_gauge(decl, replies)?,
    };
    let mut reply_sha256 = BTreeMap::new();
    for reply in replies {
        reply_sha256.insert(reply.seat_id.clone(), sha256_ref(canonical_reply(reply)?.as_bytes()));
    }
    Ok(SeatGluingReceipt {
        verdict_value,
        declaration_sha256: sha256_ref(canonical_declaration(decl)?.as_bytes()),
        reply_sha256,
    })
}

pub fn replay_seat_gluing(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
    receipt: &SeatGluingReceipt,
) -> Result<(), Refusal> {
    let fresh = glue_seat_replies(decl, replies)?;
    if fresh.declaration_sha256 != receipt.declaration_sha256
        || fresh.reply_sha256 != receipt.reply_sha256
        || fresh.verdict_value != receipt.verdict_value
    {
        return Err(replay_mismatch());
    }
    match decl.kind {
        SectionKind::Function => verify_function_replay(decl, replies)?,
        SectionKind::GaugeF2 => verify_gauge_replay(decl, replies, receipt.verdict())?,
    }
    match receipt.verdict() {
        SeatGluing::Ambiguous {
            witness: AmbiguityWitness::UncoveredPoints(points),
            ..
        } => {
            if points != &decl.uncovered() {
                return Err(replay_mismatch());
            }
        }
        SeatGluing::Ambiguous {
            witness: AmbiguityWitness::DisconnectedNerve { components },
            ..
        } => {
            if *components != component_count(decl, replies)? {
                return Err(replay_mismatch());
            }
        }
        SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
            nerve_edges,
            overlap_difference,
            even_subgraph,
        }) => {
            if !odd_cycle_replays(nerve_edges, overlap_difference, even_subgraph) {
                return Err(replay_mismatch());
            }
        }
        SeatGluing::Glue { .. }
        | SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap { .. })
        | SeatGluing::NoGlue(NoGlueCertificate::NonConstantGaugeOverlap { .. }) => {}
    }
    Ok(())
}

/// Nerve incidence as `d0` and a zero `d1`, classified by `GaugeBoard`.
#[doc(hidden)]
pub fn independent_gauge_verdict_for_test(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<GaugeVerdict, Refusal> {
    let nerve = ready_nerve(decl, replies)?;
    let vertices = decl.contexts.len();
    let edge_count = nerve.edges.len();
    let mut data = vec![false; edge_count * vertices];
    for (index, &(left, right)) in nerve.edges.iter().enumerate() {
        data[index * vertices + left] = true;
        data[index * vertices + right] = true;
    }
    let d0 = F2Matrix::new(edge_count, vertices, data).map_err(|_| {
        refuse("SEAT_COVER_KERNEL_INCONSISTENT", "gauge board incidence")
    })?;
    let d1 = F2Matrix::zeros(0, edge_count);
    let pattern: Vec<bool> = nerve.pattern.iter().map(|bit| *bit == 1).collect();
    GaugeBoard::new(d0, d1)
        .classify(&pattern)
        .map_err(|_| refuse("SEAT_COVER_KERNEL_INCONSISTENT", "gauge board classify"))
}

fn glue_function(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<SeatGluing, Refusal> {
    let target: Vec<String> = decl.target.iter().cloned().collect();
    let contexts: Vec<(String, Vec<String>)> = decl
        .contexts
        .iter()
        .map(|(seat, points)| (seat.clone(), points.iter().cloned().collect()))
        .collect();
    let alphabet: Vec<String> = decl.alphabet.iter().cloned().collect();
    let cover = FunctionCover::new(&target, &contexts, &alphabet).map_err(map_function_refusal)?;
    let sections = function_sections(replies)?;
    match cover
        .glue_on_union(&sections)
        .map_err(map_function_refusal)?
    {
        FunctionGlueDecision::Incompatible {
            left,
            right,
            point,
            left_value,
            right_value,
        } => Ok(SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap {
            left,
            right,
            point,
            left_value,
            right_value,
        })),
        FunctionGlueDecision::UniqueFunctionGlue { global, .. } => {
            let missing = decl.uncovered();
            if missing.is_empty() {
                Ok(SeatGluing::Glue {
                    global: SeatValues::Function(global),
                })
            } else {
                Ok(SeatGluing::Ambiguous {
                    witness: AmbiguityWitness::UncoveredPoints(missing),
                    representative: SeatValues::Function(global),
                })
            }
        }
    }
}

fn verify_function_replay(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<(), Refusal> {
    let target: Vec<String> = decl.target.iter().cloned().collect();
    let contexts: Vec<(String, Vec<String>)> = decl
        .contexts
        .iter()
        .map(|(seat, points)| (seat.clone(), points.iter().cloned().collect()))
        .collect();
    let alphabet: Vec<String> = decl.alphabet.iter().cloned().collect();
    let cover = FunctionCover::new(&target, &contexts, &alphabet).map_err(map_function_refusal)?;
    let sections = function_sections(replies)?;
    let decision = cover
        .glue_on_union(&sections)
        .map_err(map_function_refusal)?;
    cover
        .verify_function_glue(&sections, &decision)
        .map_err(|_| replay_mismatch())
}

fn glue_gauge(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<SeatGluing, Refusal> {
    let nerve = match gauge_step(decl, replies)? {
        GaugeStep::Conflict(certificate) => {
            return Ok(SeatGluing::NoGlue(certificate));
        }
        GaugeStep::Ready(nerve) => nerve,
    };
    let graph = GraphCohomologyF2::new(decl.contexts.len(), nerve.edges.clone())
        .map_err(map_graph)?;
    let pattern = F2Vector::from_bits(&nerve.pattern).map_err(|_| {
        refuse("SEAT_COVER_KERNEL_INCONSISTENT", "overlap pattern")
    })?;
    if let Some(certificate) = graph
        .parity_certificate(&pattern)
        .map_err(map_graph)?
    {
        return Ok(SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
            nerve_edges: nerve.names,
            overlap_difference: nerve.pattern,
            even_subgraph: vector_bits(&certificate)?,
        }));
    }
    let components = nerve_components(decl.contexts.len(), graph.edges().len(), graph.cycle_rank());
    let representative = gauge_section(decl, replies, &graph, &pattern, components == 1)?;
    let missing = decl.uncovered();
    if !missing.is_empty() {
        return Ok(SeatGluing::Ambiguous {
            witness: AmbiguityWitness::UncoveredPoints(missing),
            representative,
        });
    }
    if components != 1 {
        return Ok(SeatGluing::Ambiguous {
            witness: AmbiguityWitness::DisconnectedNerve { components },
            representative,
        });
    }
    Ok(SeatGluing::Glue {
        global: representative,
    })
}

fn verify_gauge_replay(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
    verdict: &SeatGluing,
) -> Result<(), Refusal> {
    match verdict {
        SeatGluing::Glue { .. } => {
            let board = independent_gauge_verdict_for_test(decl, replies)?;
            if board.token() != "GAUGE_EXACT" {
                return Err(replay_mismatch());
            }
        }
        SeatGluing::NoGlue(NoGlueCertificate::OddCycle { .. }) => {
            let board = independent_gauge_verdict_for_test(decl, replies)?;
            if board.token() != "GLOBAL_H1_OBSTRUCTION" {
                return Err(replay_mismatch());
            }
        }
        SeatGluing::NoGlue(NoGlueCertificate::NonConstantGaugeOverlap { .. })
        | SeatGluing::Ambiguous { .. } => {}
        SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap { .. }) => {
            return Err(replay_mismatch());
        }
    }
    Ok(())
}

fn nerve_components(vertices: usize, edges: usize, cycle_rank: usize) -> usize {
    vertices - (edges - cycle_rank)
}

fn component_count(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<usize, Refusal> {
    let nerve = ready_nerve(decl, replies)?;
    let graph = GraphCohomologyF2::new(decl.contexts.len(), nerve.edges).map_err(map_graph)?;
    Ok(nerve_components(graph.vertex_count(), graph.edges().len(), graph.cycle_rank()))
}

struct Nerve {
    edges: Vec<(usize, usize)>,
    pattern: Vec<u8>,
    names: Vec<(String, String)>,
}

enum GaugeStep {
    Conflict(NoGlueCertificate),
    Ready(Nerve),
}

fn gauge_step(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<GaugeStep, Refusal> {
    let seats: Vec<&String> = decl.contexts.keys().collect();
    let mut edges = Vec::new();
    let mut pattern = Vec::new();
    let mut names = Vec::new();
    for left in 0..seats.len() {
        for right in (left + 1)..seats.len() {
            let overlap: Vec<&String> = decl.contexts[seats[left]]
                .intersection(&decl.contexts[seats[right]])
                .collect();
            if overlap.is_empty() {
                continue;
            }
            let left_values = gauge_map(replies_by_seat(replies, seats[left])?)?;
            let right_values = gauge_map(replies_by_seat(replies, seats[right])?)?;
            let mut same_at = None;
            let mut differs_at = None;
            let mut bit = 0u8;
            for point in overlap {
                let difference = u8::from(left_values[point]) ^ u8::from(right_values[point]);
                if difference == 0 && same_at.is_none() {
                    same_at = Some(point.clone());
                }
                if difference == 1 && differs_at.is_none() {
                    differs_at = Some(point.clone());
                }
                bit = difference;
            }
            if let (Some(same_at), Some(differs_at)) = (same_at, differs_at) {
                return Ok(GaugeStep::Conflict(
                    NoGlueCertificate::NonConstantGaugeOverlap {
                        left: seats[left].clone(),
                        right: seats[right].clone(),
                        same_at,
                        differs_at,
                    },
                ));
            }
            edges.push((left, right));
            pattern.push(bit);
            names.push((seats[left].clone(), seats[right].clone()));
        }
    }
    Ok(GaugeStep::Ready(Nerve {
        edges,
        pattern,
        names,
    }))
}

fn ready_nerve(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
) -> Result<Nerve, Refusal> {
    match gauge_step(decl, replies)? {
        GaugeStep::Ready(nerve) => Ok(nerve),
        GaugeStep::Conflict(_) => Err(refuse(
            "SEAT_COVER_KERNEL_INCONSISTENT",
            "gauge nerve is not a constant overlap pattern",
        )),
    }
}

fn gauge_section(
    decl: &SeatCoverDeclaration,
    replies: &[SeatReply],
    graph: &GraphCohomologyF2,
    pattern: &F2Vector,
    normalize_global_flip: bool,
) -> Result<SeatValues, Refusal> {
    let solved = graph
        .solve_coboundary(pattern)
        .map_err(map_graph)?
        .ok_or_else(|| {
            refuse(
                "SEAT_COVER_KERNEL_INCONSISTENT",
                "coboundary solution missing",
            )
        })?;
    let mut gauge_bits = vector_bits(&solved)?;
    if normalize_global_flip && gauge_bits.first() == Some(&1) {
        for bit in &mut gauge_bits {
            *bit ^= 1;
        }
    }
    let mut global = BTreeMap::new();
    for (index, seat) in decl.contexts.keys().enumerate() {
        let values = gauge_map(replies_by_seat(replies, seat)?)?;
        let flip = gauge_bits.get(index).copied().unwrap_or(0) == 1;
        for point in &decl.contexts[seat] {
            global
                .entry(point.clone())
                .or_insert(values[point] ^ flip);
        }
    }
    Ok(SeatValues::GaugeF2(global))
}

fn odd_cycle_replays(
    nerve_edges: &[(String, String)],
    overlap_difference: &[u8],
    even_subgraph: &[u8],
) -> bool {
    if nerve_edges.len() != overlap_difference.len() || nerve_edges.len() != even_subgraph.len() {
        return false;
    }
    let mut degree: BTreeMap<&str, u8> = BTreeMap::new();
    for ((left, right), bit) in nerve_edges.iter().zip(even_subgraph) {
        if *bit == 1 {
            *degree.entry(left).or_default() ^= 1;
            *degree.entry(right).or_default() ^= 1;
        }
    }
    let pairing = overlap_difference
        .iter()
        .zip(even_subgraph)
        .fold(0u8, |acc, (coefficient, bit)| acc ^ (coefficient & bit));
    degree.values().all(|bit| *bit == 0) && pairing == 1
}

fn vector_bits(vector: &F2Vector) -> Result<Vec<u8>, Refusal> {
    (0..vector.len())
        .map(|index| {
            vector.get(index).map(u8::from).map_err(|_| {
                refuse("SEAT_COVER_KERNEL_INCONSISTENT", "certificate bit")
            })
        })
        .collect()
}

fn function_sections(
    replies: &[SeatReply],
) -> Result<Vec<(String, Vec<(String, String)>)>, Refusal> {
    let mut sections = Vec::new();
    for reply in replies {
        let SeatValues::Function(values) = &reply.values else {
            return Err(refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind"));
        };
        sections.push((
            reply.seat_id.clone(),
            values
                .iter()
                .map(|(point, value)| (point.clone(), value.clone()))
                .collect(),
        ));
    }
    Ok(sections)
}

fn replies_by_seat<'a>(replies: &'a [SeatReply], seat: &str) -> Result<&'a SeatReply, Refusal> {
    replies
        .iter()
        .find(|reply| reply.seat_id == seat)
        .ok_or_else(|| refuse("SEAT_REPLY_MISSING", "a declared seat has no reply"))
}

fn gauge_map(reply: &SeatReply) -> Result<&BTreeMap<String, bool>, Refusal> {
    match &reply.values {
        SeatValues::GaugeF2(values) => Ok(values),
        SeatValues::Function(_) => Err(refuse("SEAT_REPLY_KIND_MISMATCH", "seat reply kind")),
    }
}

fn map_function_refusal<C, P, V>(err: GluingRefusal<C, P, V>) -> Refusal {
    match err {
        GluingRefusal::DuplicateTargetPoint { .. }
        | GluingRefusal::DuplicateAlphabetValue { .. }
        | GluingRefusal::DuplicateContext { .. }
        | GluingRefusal::DuplicateContextPoint { .. }
        | GluingRefusal::ContextOutsideTarget { .. }
        | GluingRefusal::UnknownContext { .. }
        | GluingRefusal::DuplicateSection { .. }
        | GluingRefusal::MissingSection { .. }
        | GluingRefusal::DuplicateAssignment { .. }
        | GluingRefusal::SectionDomainMismatch { .. }
        | GluingRefusal::OutsideValueAlphabet { .. }
        | GluingRefusal::IncompleteCoverage { .. } => refuse(
            "SEAT_COVER_KERNEL_INCONSISTENT",
            "function gluing kernel refused",
        ),
    }
}

fn map_graph(err: GraphF2Error) -> Refusal {
    match err {
        GraphF2Error::Budget => refuse("SEAT_COVER_TOO_LARGE", "graph budget"),
        GraphF2Error::Endpoint | GraphF2Error::Matrix(_) => {
            refuse("SEAT_COVER_KERNEL_INCONSISTENT", "graph kernel refused")
        }
    }
}

fn gauge_bit_lexeme(lexeme: &str) -> Result<bool, Refusal> {
    match lexeme {
        "0" => Ok(false),
        "1" => Ok(true),
        _ => Err(refuse(
            "SEAT_REPLY_VALUE_NOT_BIT",
            "gauge value is not the integer 0 or 1",
        )),
    }
}

fn gauge_value_lexemes(raw: &[u8]) -> Result<Vec<Box<RawValue>>, Refusal> {
    #[derive(Deserialize)]
    struct ReplyDocument<'a> {
        #[serde(borrow)]
        values: Vec<ReplyRow<'a>>,
    }
    #[derive(Deserialize)]
    struct ReplyRow<'a> {
        #[serde(borrow)]
        value: &'a RawValue,
    }
    let document: ReplyDocument<'_> =
        serde_json::from_slice(raw).map_err(|_| refuse("SEAT_REPLY_SHAPE", "seat reply values"))?;
    document
        .values
        .into_iter()
        .map(|row| {
            RawValue::from_string(row.value.get().to_owned())
                .map_err(|_| refuse("SEAT_REPLY_SHAPE", "seat reply value row"))
        })
        .collect()
}

fn require_keys(object: &Map<String, Value>, keys: &[&str]) -> Result<(), Refusal> {
    if object.len() != keys.len() || keys.iter().any(|key| !object.contains_key(*key)) {
        return Err(refuse("SEAT_REPLY_SHAPE", "seat reply fields"));
    }
    Ok(())
}

fn expect_string<'a>(object: &'a Map<String, Value>, key: &str) -> Result<&'a str, Refusal> {
    object
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| refuse("SEAT_REPLY_SHAPE", "seat reply field"))
}

fn refuse(code: &str, message: &str) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.into();
    refusal
}

fn replay_mismatch() -> Refusal {
    refuse(
        "SEAT_GLUING_REPLAY_MISMATCH",
        "seat gluing receipt does not replay",
    )
}

fn compact_json(value: &Value) -> Result<String, Refusal> {
    let spaced = python_ascii_json(value)?;
    let mut compact = String::with_capacity(spaced.len());
    let mut in_string = false;
    let mut escape = false;
    for character in spaced.chars() {
        if in_string {
            compact.push(character);
            if escape {
                escape = false;
            } else if character == '\\' {
                escape = true;
            } else if character == '"' {
                in_string = false;
            }
            continue;
        }
        if character == '"' {
            in_string = true;
            compact.push(character);
            continue;
        }
        if character == ' ' {
            continue;
        }
        compact.push(character);
    }
    Ok(compact)
}

fn canonical_declaration(decl: &SeatCoverDeclaration) -> Result<String, Refusal> {
    let contexts = Value::Array(
        decl.contexts
            .iter()
            .map(|(seat, points)| {
                json_object(&[
                    ("points", Value::Array(points.iter().cloned().map(Value::String).collect())),
                    ("seat", Value::String(seat.clone())),
                ])
            })
            .collect(),
    );
    compact_json(&json_object(&[
        (
            "alphabet",
            Value::Array(decl.alphabet.iter().cloned().map(Value::String).collect()),
        ),
        ("contexts", contexts),
        ("kind", Value::String(decl.kind.wire().into())),
        (
            "target",
            Value::Array(decl.target.iter().cloned().map(Value::String).collect()),
        ),
    ]))
}

fn canonical_reply(reply: &SeatReply) -> Result<String, Refusal> {
    compact_json(&json_object(&[
        ("kind", Value::String(reply.values.kind().wire().into())),
        ("seat_id", Value::String(reply.seat_id.clone())),
        ("values", values_json(&reply.values)),
    ]))
}

fn values_json(values: &SeatValues) -> Value {
    match values {
        SeatValues::Function(map) => Value::Array(
            map.iter()
                .map(|(point, value)| {
                    json_object(&[
                        ("point", Value::String(point.clone())),
                        ("value", Value::String(value.clone())),
                    ])
                })
                .collect(),
        ),
        SeatValues::GaugeF2(map) => Value::Array(
            map.iter()
                .map(|(point, value)| {
                    json_object(&[
                        ("point", Value::String(point.clone())),
                        ("value", Value::from(u64::from(*value))),
                    ])
                })
                .collect(),
        ),
    }
}

fn verdict_json(verdict: &SeatGluing) -> Value {
    match verdict {
        SeatGluing::Glue { global } => json_object(&[
            ("kind", Value::String("GLUE".into())),
            ("section_kind", Value::String(global.kind().wire().into())),
            ("values", values_json(global)),
        ]),
        SeatGluing::Ambiguous {
            witness: AmbiguityWitness::UncoveredPoints(points),
            representative,
        } => json_object(&[
            ("kind", Value::String("AMBIGUOUS".into())),
            (
                "points",
                Value::Array(points.iter().cloned().map(Value::String).collect()),
            ),
            (
                "section_kind",
                Value::String(representative.kind().wire().into()),
            ),
            ("values", values_json(representative)),
            ("witness", Value::String("UNCOVERED_POINTS".into())),
        ]),
        SeatGluing::Ambiguous {
            witness: AmbiguityWitness::DisconnectedNerve { components },
            representative,
        } => json_object(&[
            ("components", Value::from(*components as u64)),
            ("kind", Value::String("AMBIGUOUS".into())),
            (
                "section_kind",
                Value::String(representative.kind().wire().into()),
            ),
            ("values", values_json(representative)),
            ("witness", Value::String("DISCONNECTED_NERVE".into())),
        ]),
        SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap {
            left,
            right,
            point,
            left_value,
            right_value,
        }) => json_object(&[
            ("certificate", Value::String("CONFLICTING_OVERLAP".into())),
            ("kind", Value::String("NO_GLUE".into())),
            ("left", Value::String(left.clone())),
            ("left_value", Value::String(left_value.clone())),
            ("point", Value::String(point.clone())),
            ("right", Value::String(right.clone())),
            ("right_value", Value::String(right_value.clone())),
            ("section_kind", Value::String("FUNCTION".into())),
        ]),
        SeatGluing::NoGlue(NoGlueCertificate::NonConstantGaugeOverlap {
            left,
            right,
            same_at,
            differs_at,
        }) => json_object(&[
            (
                "certificate",
                Value::String("NON_CONSTANT_GAUGE_OVERLAP".into()),
            ),
            ("differs_at", Value::String(differs_at.clone())),
            ("kind", Value::String("NO_GLUE".into())),
            ("left", Value::String(left.clone())),
            ("right", Value::String(right.clone())),
            ("same_at", Value::String(same_at.clone())),
            ("section_kind", Value::String("GAUGE_F2".into())),
        ]),
        SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
            nerve_edges,
            overlap_difference,
            even_subgraph,
        }) => json_object(&[
            ("certificate", Value::String("ODD_CYCLE".into())),
            (
                "even_subgraph",
                Value::Array(even_subgraph.iter().copied().map(|bit| Value::from(u64::from(bit))).collect()),
            ),
            ("kind", Value::String("NO_GLUE".into())),
            (
                "nerve_edges",
                Value::Array(
                    nerve_edges
                        .iter()
                        .map(|(left, right)| {
                            Value::Array(vec![
                                Value::String(left.clone()),
                                Value::String(right.clone()),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "overlap_difference",
                Value::Array(
                    overlap_difference
                        .iter()
                        .copied()
                        .map(|bit| Value::from(u64::from(bit)))
                        .collect(),
                ),
            ),
            ("section_kind", Value::String("GAUGE_F2".into())),
        ]),
    }
}

fn verdict_from_json(value: &Value) -> Result<SeatGluing, Refusal> {
    let object = value.as_object().ok_or_else(replay_mismatch)?;
    let kind = expect_string(object, "kind").map_err(|_| replay_mismatch())?;
    let section_kind = SectionKind::parse(
        expect_string(object, "section_kind").map_err(|_| replay_mismatch())?,
    )
    .ok_or_else(replay_mismatch)?;
    match kind {
        "GLUE" => {
            require_exact(object, &["kind", "section_kind", "values"])?;
            Ok(SeatGluing::Glue {
                global: values_from_json(object.get("values").ok_or_else(replay_mismatch)?, section_kind)?,
            })
        }
        "AMBIGUOUS" => ambiguous_from_json(object, section_kind),
        "NO_GLUE" => noglue_from_json(object, section_kind),
        _ => Err(replay_mismatch()),
    }
}

fn ambiguous_from_json(
    object: &Map<String, Value>,
    section_kind: SectionKind,
) -> Result<SeatGluing, Refusal> {
    let witness = expect_string(object, "witness").map_err(|_| replay_mismatch())?;
    match witness {
        "UNCOVERED_POINTS" => {
            require_exact(object, &["kind", "points", "section_kind", "values", "witness"])?;
            let points = string_array(object.get("points").ok_or_else(replay_mismatch)?)?;
            Ok(SeatGluing::Ambiguous {
                witness: AmbiguityWitness::UncoveredPoints(points),
                representative: values_from_json(
                    object.get("values").ok_or_else(replay_mismatch)?,
                    section_kind,
                )?,
            })
        }
        "DISCONNECTED_NERVE" => {
            require_exact(
                object,
                &["components", "kind", "section_kind", "values", "witness"],
            )?;
            let components = u64_value(object.get("components").ok_or_else(replay_mismatch)?)?
                as usize;
            Ok(SeatGluing::Ambiguous {
                witness: AmbiguityWitness::DisconnectedNerve { components },
                representative: values_from_json(
                    object.get("values").ok_or_else(replay_mismatch)?,
                    section_kind,
                )?,
            })
        }
        _ => Err(replay_mismatch()),
    }
}

fn noglue_from_json(
    object: &Map<String, Value>,
    section_kind: SectionKind,
) -> Result<SeatGluing, Refusal> {
    let certificate = expect_string(object, "certificate").map_err(|_| replay_mismatch())?;
    match (certificate, section_kind) {
        ("CONFLICTING_OVERLAP", SectionKind::Function) => {
            require_exact(
                object,
                &[
                    "certificate",
                    "kind",
                    "left",
                    "left_value",
                    "point",
                    "right",
                    "right_value",
                    "section_kind",
                ],
            )?;
            Ok(SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap {
                left: expect_string(object, "left").map_err(|_| replay_mismatch())?.to_string(),
                right: expect_string(object, "right").map_err(|_| replay_mismatch())?.to_string(),
                point: expect_string(object, "point").map_err(|_| replay_mismatch())?.to_string(),
                left_value: expect_string(object, "left_value")
                    .map_err(|_| replay_mismatch())?
                    .to_string(),
                right_value: expect_string(object, "right_value")
                    .map_err(|_| replay_mismatch())?
                    .to_string(),
            }))
        }
        ("NON_CONSTANT_GAUGE_OVERLAP", SectionKind::GaugeF2) => {
            require_exact(
                object,
                &[
                    "certificate",
                    "differs_at",
                    "kind",
                    "left",
                    "right",
                    "same_at",
                    "section_kind",
                ],
            )?;
            Ok(SeatGluing::NoGlue(
                NoGlueCertificate::NonConstantGaugeOverlap {
                    left: expect_string(object, "left").map_err(|_| replay_mismatch())?.to_string(),
                    right: expect_string(object, "right")
                        .map_err(|_| replay_mismatch())?
                        .to_string(),
                    same_at: expect_string(object, "same_at")
                        .map_err(|_| replay_mismatch())?
                        .to_string(),
                    differs_at: expect_string(object, "differs_at")
                        .map_err(|_| replay_mismatch())?
                        .to_string(),
                },
            ))
        }
        ("ODD_CYCLE", SectionKind::GaugeF2) => {
            require_exact(
                object,
                &[
                    "certificate",
                    "even_subgraph",
                    "kind",
                    "nerve_edges",
                    "overlap_difference",
                    "section_kind",
                ],
            )?;
            Ok(SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
                nerve_edges: edge_array(object.get("nerve_edges").ok_or_else(replay_mismatch)?)?,
                overlap_difference: bit_array(
                    object.get("overlap_difference").ok_or_else(replay_mismatch)?,
                )?,
                even_subgraph: bit_array(object.get("even_subgraph").ok_or_else(replay_mismatch)?)?,
            }))
        }
        _ => Err(replay_mismatch()),
    }
}

fn values_from_json(value: &Value, kind: SectionKind) -> Result<SeatValues, Refusal> {
    let rows = value.as_array().ok_or_else(replay_mismatch)?;
    match kind {
        SectionKind::Function => {
            let mut map = BTreeMap::new();
            for row in rows {
                let row = row.as_object().ok_or_else(replay_mismatch)?;
                require_exact(row, &["point", "value"]).map_err(|_| replay_mismatch())?;
                let point = expect_string(row, "point").map_err(|_| replay_mismatch())?;
                let text = expect_string(row, "value").map_err(|_| replay_mismatch())?;
                map.insert(point.to_string(), text.to_string());
            }
            Ok(SeatValues::Function(map))
        }
        SectionKind::GaugeF2 => {
            let mut map = BTreeMap::new();
            for row in rows {
                let row = row.as_object().ok_or_else(replay_mismatch)?;
                require_exact(row, &["point", "value"]).map_err(|_| replay_mismatch())?;
                let point = expect_string(row, "point").map_err(|_| replay_mismatch())?;
                let bit = u64_value(row.get("value").ok_or_else(replay_mismatch)?)?;
                let flag = match bit {
                    0 => false,
                    1 => true,
                    _ => return Err(replay_mismatch()),
                };
                map.insert(point.to_string(), flag);
            }
            Ok(SeatValues::GaugeF2(map))
        }
    }
}

fn require_exact(object: &Map<String, Value>, keys: &[&str]) -> Result<(), Refusal> {
    if object.len() != keys.len() || keys.iter().any(|key| !object.contains_key(*key)) {
        return Err(replay_mismatch());
    }
    Ok(())
}

fn string_array(value: &Value) -> Result<Vec<String>, Refusal> {
    value
        .as_array()
        .ok_or_else(replay_mismatch)?
        .iter()
        .map(|item| {
            item.as_str()
                .map(str::to_string)
                .ok_or_else(replay_mismatch)
        })
        .collect()
}

fn bit_array(value: &Value) -> Result<Vec<u8>, Refusal> {
    value
        .as_array()
        .ok_or_else(replay_mismatch)?
        .iter()
        .map(|item| {
            let bit = u64_value(item)?;
            match bit {
                0 | 1 => Ok(bit as u8),
                _ => Err(replay_mismatch()),
            }
        })
        .collect()
}

fn edge_array(value: &Value) -> Result<Vec<(String, String)>, Refusal> {
    value
        .as_array()
        .ok_or_else(replay_mismatch)?
        .iter()
        .map(|item| {
            let pair = item.as_array().ok_or_else(replay_mismatch)?;
            if pair.len() != 2 {
                return Err(replay_mismatch());
            }
            Ok((
                pair[0].as_str().ok_or_else(replay_mismatch)?.to_string(),
                pair[1].as_str().ok_or_else(replay_mismatch)?.to_string(),
            ))
        })
        .collect()
}

fn u64_value(value: &Value) -> Result<u64, Refusal> {
    value
        .as_u64()
        .filter(|_| value.as_number().is_some_and(|number| number.to_string().chars().all(|c| c.is_ascii_digit())))
        .ok_or_else(replay_mismatch)
}

fn json_object(pairs: &[(&str, Value)]) -> Value {
    Value::Object(
        pairs
            .iter()
            .map(|(key, value)| ((*key).to_string(), value.clone()))
            .collect(),
    )
}
