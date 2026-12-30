//! MSS-N Grammar levels 0-8: parser, serializer and semantic validator.
//!
//! Ports `normal_forms/tower/parser.py`. The parser adds a strict Gamma38
//! lexical scan and an empty-input check in front of the same recursive
//! descent as [`super::grammar`]; the validators check the typed opcodes of
//! levels 1 through 8 (Up-Lift, graph elements, simplices, metric and Regge
//! records, orbit tables, exact rationals, dual certificates, harmonic packets).

use std::fmt;

use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, Zero};

use super::golden_corpus::in_gamma_38;
pub use super::golden_corpus::SIGMA_36;
use super::grammar::{App, Atom, Cursor, Packet, MAX_NESTING};
use super::support::{self, DomainError};

/// The 38-glyph wire alphabet Gamma38 (Sigma36 plus `<` and `>`).
pub const GAMMA_38: &str = "0123456789abcdefghijklmnopqrstuvwxyz<>";

/// Position data carried by the lexical and syntax errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PositionedError {
    /// The human message.
    pub message: String,
    /// Character position of the failure.
    pub position: usize,
    /// The mechanical diagnosis.
    pub reason: String,
}

/// The error classes of `parser.py`.
///
/// `Lexical` and `Syntax` are the two `GrammarError` subclasses; the rest are
/// `ValidationError` subclasses (`Validation` is the base class itself).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TowerError {
    /// `LexicalError`: a character outside Gamma38.
    Lexical(PositionedError),
    /// `SyntaxError`: delimiter, boundary or structural failure.
    Syntax(PositionedError),
    /// `ValidationError`.
    Validation(String),
    /// `SimplexValidationError`.
    SimplexValidation(String),
    /// `OrbitValidationError`.
    OrbitValidation(String),
    /// `RationalValidationError`.
    RationalValidation(String),
    /// `DualWitnessError`.
    DualWitness(String),
    /// `ArityError`.
    Arity(String),
}

impl TowerError {
    /// The Python class name.
    pub fn class_name(&self) -> &'static str {
        match self {
            TowerError::Lexical(_) => "LexicalError",
            TowerError::Syntax(_) => "SyntaxError",
            TowerError::Validation(_) => "ValidationError",
            TowerError::SimplexValidation(_) => "SimplexValidationError",
            TowerError::OrbitValidation(_) => "OrbitValidationError",
            TowerError::RationalValidation(_) => "RationalValidationError",
            TowerError::DualWitness(_) => "DualWitnessError",
            TowerError::Arity(_) => "ArityError",
        }
    }

    /// True for the `GrammarError` subclasses.
    pub fn is_grammar_error(&self) -> bool {
        matches!(self, TowerError::Lexical(_) | TowerError::Syntax(_))
    }

    /// True for the `ValidationError` family.
    pub fn is_validation_error(&self) -> bool {
        !self.is_grammar_error()
    }

    /// The positioned payload of a grammar error.
    pub fn positioned(&self) -> Option<&PositionedError> {
        match self {
            TowerError::Lexical(p) | TowerError::Syntax(p) => Some(p),
            _ => None,
        }
    }
}

impl fmt::Display for TowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TowerError::Lexical(p) | TowerError::Syntax(p) => {
                write!(
                    f,
                    "{} (at position {}): {}",
                    p.message, p.position, p.reason
                )
            }
            TowerError::Validation(m)
            | TowerError::SimplexValidation(m)
            | TowerError::OrbitValidation(m)
            | TowerError::RationalValidation(m)
            | TowerError::DualWitness(m)
            | TowerError::Arity(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for TowerError {}

type TowerResult<T> = Result<T, TowerError>;

fn syntax(message: String, position: usize, reason: String) -> TowerError {
    TowerError::Syntax(PositionedError {
        message,
        position,
        reason,
    })
}

fn bad_repr(cur: &Cursor) -> String {
    match cur.peek_char() {
        Some(c) => support::repr_str(&c.to_string()),
        None => support::repr_str("<EOF>"),
    }
}

fn parse_single_packet(cur: &mut Cursor, depth: usize) -> TowerResult<Packet> {
    if cur.peek_is("op<") {
        if depth == MAX_NESTING {
            return Err(syntax(
                format!("Applications nested deeper than {MAX_NESTING}"),
                cur.pos,
                "nesting limit exceeded".to_string(),
            ));
        }
        cur.pos += 3;
        let mut children = Vec::new();
        loop {
            if cur.eof() {
                return Err(syntax(
                    "Unexpected EOF inside application".to_string(),
                    cur.pos,
                    "unclosed application".to_string(),
                ));
            }
            if cur.peek_char() == Some('>') {
                cur.pos += 1;
                return Ok(Packet::App(App::new(children)));
            }
            children.push(parse_single_packet(cur, depth + 1)?);
        }
    }
    if cur.peek_char() == Some('<') {
        cur.pos += 1;
        let word = cur.alnum_run();
        if cur.peek_char() != Some('>') {
            let bad = bad_repr(cur);
            return Err(syntax(
                format!("Expected '>' to close atom/diff, found {bad}"),
                cur.pos,
                format!("unterminated atom/diff before {bad}"),
            ));
        }
        cur.pos += 1;
        if word.is_empty() {
            return Ok(Packet::Diff);
        }
        let atom = Atom::new(word).map_err(|e| TowerError::Validation(e.message))?;
        return Ok(Packet::Atom(atom));
    }
    let bad = bad_repr(cur);
    Err(syntax(
        format!("Expected packet starting with '<' or 'op<', found bare {bad}"),
        cur.pos,
        format!("unwrapped bare content starting with {bad}"),
    ))
}

/// Parse a complete input string as exactly one outer MSS packet.
///
/// Errors: `LexicalError` for any character outside Gamma38; `SyntaxError`
/// for empty input, syntax defects, trailing content or nesting beyond
/// [`MAX_NESTING`](super::grammar::MAX_NESTING).
pub fn parse_packet(text: &str) -> TowerResult<Packet> {
    if text.is_empty() {
        return Err(syntax(
            "Input string is empty".to_string(),
            0,
            "empty input".to_string(),
        ));
    }
    for (idx, ch) in text.chars().enumerate() {
        if !in_gamma_38(ch) {
            let r = support::repr_str(&ch.to_string());
            return Err(TowerError::Lexical(PositionedError {
                message: format!("Illegal character {r}"),
                position: idx,
                reason: format!("character {r} outside wire alphabet Gamma38"),
            }));
        }
    }
    let mut cur = Cursor::new(text);
    let packet = parse_single_packet(&mut cur, 0)?;
    if !cur.eof() {
        return Err(syntax(
            format!(
                "Trailing content after outer packet: {}",
                support::repr_str(&cur.rest())
            ),
            cur.pos,
            "multiple outer packets or trailing garbage".to_string(),
        ));
    }
    Ok(packet)
}

/// Serialize a packet to its canonical wire format.
pub fn serialize_packet(packet: &Packet) -> String {
    super::grammar::serialize(packet)
}

/// Level activation: level 0 admits only `<>`; level 1 admits binary atoms only.
pub fn is_active_at_level(packet: &Packet, level: i64) -> Result<bool, DomainError> {
    match level {
        0 => Ok(matches!(packet, Packet::Diff)),
        1 => {
            fn walk(p: &Packet) -> bool {
                match p {
                    Packet::Diff => true,
                    Packet::Atom(a) => a.word().chars().all(|c| c == '0' || c == '1'),
                    Packet::App(app) => app.children.iter().all(walk),
                }
            }
            Ok(walk(packet))
        }
        _ => Err(DomainError::value(format!(
            "Activation check not defined for level {level}"
        ))),
    }
}

fn expect_atom<'a>(p: &'a Packet, field: &str) -> TowerResult<&'a Atom> {
    match p {
        Packet::Atom(a) => Ok(a),
        other => Err(TowerError::Validation(format!(
            "Field '{field}' must be an Atom, got {}",
            other.type_name()
        ))),
    }
}

fn expect_app<'a>(p: &'a Packet, field: &str) -> TowerResult<&'a App> {
    match p {
        Packet::App(a) => Ok(a),
        other => Err(TowerError::Validation(format!(
            "Field '{field}' must be an App, got {}",
            other.type_name()
        ))),
    }
}

/// `int(word, 2)`: binary digits, with Python's optional `0b` prefix.
fn parse_binary_int(atom: &Atom, field: &str) -> TowerResult<BigUint> {
    let word = atom.word();
    let digits = word.strip_prefix("0b").unwrap_or(word);
    let ok = !digits.is_empty() && digits.chars().all(|c| c == '0' || c == '1');
    let parsed = if ok {
        BigUint::parse_bytes(digits.as_bytes(), 2)
    } else {
        None
    };
    parsed.ok_or_else(|| {
        TowerError::Validation(format!(
            "Field '{field}' expects binary integer string, got {}",
            support::repr_str(word)
        ))
    })
}

fn arg_count(app: &App) -> i64 {
    app.children.len() as i64 - 1
}

/// Opcode `<0>` Up-Lift: `op<<0><><0><1>>`.
pub fn validate_level1_uplift(app: &App) -> TowerResult<()> {
    if app.children.len() != 4 {
        return Err(TowerError::Arity(format!(
            "Up-Lift opcode <0> expects exactly 3 children (diff, sym0, sym1), got {}",
            arg_count(app)
        )));
    }
    if !matches!(app.children[1], Packet::Diff) {
        return Err(TowerError::Validation(
            "Up-Lift child 1 must be Diff '<>'".to_string(),
        ));
    }
    expect_atom(&app.children[2], "sym0")?;
    expect_atom(&app.children[3], "sym1")?;
    Ok(())
}

/// Level 2 graph opcodes: vertex `<1>`, directed arrow `<10>`, container `<11>`, obstruction `<100>`.
/// The children of a container are validated recursively.
pub fn validate_level2_graph_element(app: &App) -> TowerResult<()> {
    validate_level2_node(app)?;
    if app.opcode() == Some("11") {
        validate_children(&app.children[1..])?;
    }
    Ok(())
}

/// The level 2 checks on one node, without the children of a container.
fn validate_level2_node(app: &App) -> TowerResult<()> {
    match app.opcode() {
        Some("1") => {
            if app.children.len() != 2 {
                return Err(TowerError::Arity(format!(
                    "Vertex opcode <1> expects exactly 1 child, got {}",
                    arg_count(app)
                )));
            }
            expect_atom(&app.children[1], "vertex_id")?;
        }
        Some("10") => {
            if app.children.len() != 3 && app.children.len() != 4 {
                return Err(TowerError::Arity(format!(
                    "DirectedEdge opcode <10> expects 2 or 3 children, got {}",
                    arg_count(app)
                )));
            }
            let u = expect_atom(&app.children[1], "source")?;
            let v = expect_atom(&app.children[2], "target")?;
            if u.word() == v.word() {
                return Err(TowerError::Validation(format!(
                    "Irreflexivity violation: directed edge self-loop forbidden ({} -> {})",
                    u.word(),
                    v.word()
                )));
            }
            if app.children.len() == 4 {
                validate_rational(expect_app(&app.children[3], "weight")?)?;
            }
        }
        Some("100") => {
            if app.children.len() != 3 {
                return Err(TowerError::Arity(format!(
                    "ObstructionWitness opcode <100> expects 2 children (<> and carrier), got {}",
                    arg_count(app)
                )));
            }
            if !matches!(app.children[1], Packet::Diff) {
                return Err(TowerError::Validation(
                    "ObstructionWitness child 1 must be Diff '<>'".to_string(),
                ));
            }
        }
        _ => {}
    }
    Ok(())
}

/// Abstract simplex `<101>`: dimension match, distinct vertices, strictly ascending order.
pub fn validate_level3_simplex(app: &App) -> TowerResult<()> {
    if app.children.len() < 2 {
        return Err(TowerError::Arity(
            "Simplex opcode <101> requires at least a dimension atom".to_string(),
        ));
    }
    let dim = parse_binary_int(expect_atom(&app.children[1], "dimension")?, "dimension")?;
    let expected = &dim + BigUint::one();
    let mut vertices = Vec::new();
    for (idx, child) in app.children[2..].iter().enumerate() {
        vertices.push(expect_atom(child, &format!("vertex_{idx}"))?);
    }
    if BigUint::from(vertices.len()) != expected {
        return Err(TowerError::SimplexValidation(format!(
            "Dimension mismatch: declared dimension {dim} requires {expected} vertices, got {}",
            vertices.len()
        )));
    }
    let mut seen = std::collections::HashSet::new();
    for v in &vertices {
        if !seen.insert(v.word()) {
            return Err(TowerError::SimplexValidation(format!(
                "Vertex distinctness violation: duplicate vertex <{}> in simplex",
                v.word()
            )));
        }
    }
    let mut values = Vec::new();
    for v in &vertices {
        values.push(parse_binary_int(v, "vertex")?);
    }
    for i in 0..values.len().saturating_sub(1) {
        if values[i] >= values[i + 1] {
            let words: Vec<&str> = vertices.iter().map(|v| v.word()).collect();
            return Err(TowerError::SimplexValidation(format!(
                "Canonical ordering violation: vertices {} are not in strictly ascending order ({} >= {})",
                support::list_repr_str(&words),
                values[i],
                values[i + 1]
            )));
        }
    }
    Ok(())
}

/// Level 5 metric and Regge opcodes: length `<110>`, metric simplex `<111>`, deficit receipt `<1010>`.
pub fn validate_level5_regge(app: &App) -> TowerResult<()> {
    match app.opcode() {
        Some("110") => {
            if app.children.len() != 4 {
                return Err(TowerError::Arity(format!(
                    "EdgeLength opcode <110> requires 3 children (u, v, val), got {}",
                    arg_count(app)
                )));
            }
            let u = expect_atom(&app.children[1], "u")?;
            let v = expect_atom(&app.children[2], "v")?;
            if u.word() == v.word() {
                return Err(TowerError::Validation(format!(
                    "Self-loop edge length forbidden ({} == {})",
                    u.word(),
                    v.word()
                )));
            }
            let val = parse_binary_int(
                expect_atom(&app.children[3], "length_value")?,
                "length_value",
            )?;
            if val.is_zero() {
                return Err(TowerError::Validation(format!(
                    "Edge length must be strictly positive, got {val}"
                )));
            }
        }
        Some("111") => {
            if app.children.len() < 2 {
                return Err(TowerError::Arity(
                    "MetricSimplex opcode <111> requires at least an abstract simplex child"
                        .to_string(),
                ));
            }
            let simplex = expect_app(&app.children[1], "abstract_simplex")?;
            if simplex.opcode() != Some("101") {
                return Err(TowerError::Validation(
                    "MetricSimplex child 1 must be an AbstractSimplex opcode <101>".to_string(),
                ));
            }
            validate_level3_simplex(simplex)?;
            let dim =
                parse_binary_int(expect_atom(&simplex.children[1], "dimension")?, "dimension")?;
            let expected: BigUint = (&dim * (&dim + BigUint::one())) / BigUint::from(2u8);
            let records = &app.children[2..];
            if BigUint::from(records.len()) != expected {
                return Err(TowerError::Validation(format!(
                    "MetricSimplex dimension {dim} requires {expected} edge length records, got {}",
                    records.len()
                )));
            }
            for (idx, el) in records.iter().enumerate() {
                let el_app = expect_app(el, &format!("edge_length_{idx}"))?;
                if el_app.opcode() != Some("110") {
                    return Err(TowerError::Validation(
                        "MetricSimplex edge records must have opcode <110>".to_string(),
                    ));
                }
                validate_level5_regge(el_app)?;
            }
        }
        Some("1010") => {
            if app.children.len() != 6 {
                return Err(TowerError::Arity(format!(
                    "DeficitReceipt opcode <1010> requires 5 children (dim, hinge, full, sum, residual), got {}",
                    arg_count(app)
                )));
            }
            parse_binary_int(expect_atom(&app.children[1], "dim")?, "dim")?;
            if let Packet::App(hinge) = &app.children[2] {
                validate_level2_graph_element(hinge)?;
            }
            let full = parse_binary_int(expect_atom(&app.children[3], "full")?, "full")?;
            let accum = parse_binary_int(expect_atom(&app.children[4], "sum")?, "sum")?;
            let deficit = parse_binary_int(expect_atom(&app.children[5], "residual")?, "residual")?;
            if full != &accum + &deficit {
                return Err(TowerError::Validation(format!(
                    "Deficit arithmetic violation: full ({full}) != sum ({accum}) + deficit ({deficit})"
                )));
            }
        }
        _ => {}
    }
    Ok(())
}

/// Level 7 orbit opcodes: table `<1101>`, shift spec `<11010>`, orbit record `<1110>`.
pub fn validate_level7_orbit(app: &App) -> TowerResult<()> {
    match app.opcode() {
        Some("11010") => {
            if app.children.len() != 3 {
                return Err(TowerError::Arity(format!(
                    "ShiftSpec opcode <11010> requires alphabet_size and block_length, got {}",
                    arg_count(app)
                )));
            }
            parse_binary_int(
                expect_atom(&app.children[1], "alphabet_size")?,
                "alphabet_size",
            )?;
            parse_binary_int(
                expect_atom(&app.children[2], "block_length")?,
                "block_length",
            )?;
        }
        Some("1110") => {
            if app.children.len() < 3 {
                return Err(TowerError::Arity(format!(
                    "OrbitRecord opcode <1110> requires period, primitive_flag, and vertices, got {}",
                    arg_count(app)
                )));
            }
            let period = parse_binary_int(expect_atom(&app.children[1], "period")?, "period")?;
            let flag = expect_atom(&app.children[2], "primitive_flag")?;
            if flag.word() != "0" && flag.word() != "1" {
                return Err(TowerError::OrbitValidation(format!(
                    "Primitive flag must be '<0>' or '<1>', found {}",
                    support::repr_str(flag.word())
                )));
            }
            let mut vertices = Vec::new();
            for (idx, child) in app.children[3..].iter().enumerate() {
                vertices.push(expect_atom(child, &format!("vertex_{idx}"))?);
            }
            if BigUint::from(vertices.len()) != period {
                return Err(TowerError::OrbitValidation(format!(
                    "Length consistency violation: declared period {period} but vertex sequence has length {}",
                    vertices.len()
                )));
            }
            let n = vertices.len();
            let seq: Vec<&str> = vertices.iter().map(|v| v.word()).collect();
            let mut min_period = n;
            for k in 1..n {
                let rotated: Vec<&str> = seq[k..].iter().chain(seq[..k].iter()).copied().collect();
                if rotated == seq {
                    min_period = k;
                    break;
                }
            }
            if flag.word() == "1" && min_period != n {
                return Err(TowerError::OrbitValidation(format!(
                    "MalformedPrimitiveClaim: orbit asserting primitive flag <1> has minimal period {min_period} < {period}"
                )));
            }
        }
        Some("1101") => {
            if app.children.len() < 2 {
                return Err(TowerError::Arity(
                    "PeriodicOrbitTable opcode <1101> requires at least a shift_spec child"
                        .to_string(),
                ));
            }
            let spec = expect_app(&app.children[1], "shift_spec")?;
            if spec.opcode() != Some("11010") {
                return Err(TowerError::Validation(
                    "PeriodicOrbitTable child 1 must be ShiftSpec opcode <11010>".to_string(),
                ));
            }
            validate_level7_orbit(spec)?;
            for (idx, child) in app.children[2..].iter().enumerate() {
                let rec = expect_app(child, &format!("orbit_record_{idx}"))?;
                if rec.opcode() != Some("1110") {
                    return Err(TowerError::Validation(
                        "PeriodicOrbitTable children must be OrbitRecord opcode <1110>".to_string(),
                    ));
                }
                validate_level7_orbit(rec)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn opcode_text(app: &App) -> String {
    app.opcode().unwrap_or("None").to_string()
}

fn gcd(a: &BigUint, b: &BigUint) -> BigUint {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// Opcode `<10010>` RationalValue `op<<10010><sign><num><den>>`; returns the exact value.
pub fn validate_rational(app: &App) -> TowerResult<BigRational> {
    if app.opcode() != Some("10010") {
        return Err(TowerError::RationalValidation(format!(
            "Expected opcode <10010> for RationalValue, got <{}>",
            opcode_text(app)
        )));
    }
    if app.children.len() != 4 {
        return Err(TowerError::Arity(format!(
            "RationalValue requires sign, num, and den, got {}",
            arg_count(app)
        )));
    }
    let sign = expect_atom(&app.children[1], "sign_flag")?;
    if sign.word() != "0" && sign.word() != "1" {
        return Err(TowerError::RationalValidation(format!(
            "Rational sign_flag must be '<0>' or '<1>', got {}",
            support::repr_str(sign.word())
        )));
    }
    let num = parse_binary_int(expect_atom(&app.children[2], "num")?, "num")?;
    let den = parse_binary_int(expect_atom(&app.children[3], "den")?, "den")?;
    if den.is_zero() {
        return Err(TowerError::RationalValidation(format!(
            "Rational denominator must be strictly positive, got {den}"
        )));
    }
    let g = gcd(&num, &den);
    if !g.is_one() {
        return Err(TowerError::RationalValidation(format!(
            "Rational fraction not reduced: {num}/{den} has gcd {g} != 1"
        )));
    }
    if num.is_zero() && (sign.word() != "0" || !den.is_one()) {
        return Err(TowerError::RationalValidation(format!(
            "Canonical zero must be encoded as op<<10010><0><0><1>>, got sign={}, den={den}",
            sign.word()
        )));
    }
    let mut n = BigInt::from(num);
    if sign.word() == "1" {
        n = -n;
    }
    Ok(BigRational::new(n, BigInt::from(den)))
}

/// Opcode `<10001>` DualCertReceipt: zero duality gap and flow conservation at every vertex.
pub fn validate_dual_cert(app: &App) -> TowerResult<()> {
    if app.opcode() != Some("10001") {
        return Err(TowerError::DualWitness(format!(
            "Expected opcode <10001> for DualCertReceipt, got <{}>",
            opcode_text(app)
        )));
    }
    if app.children.len() != 4 {
        return Err(TowerError::Arity(format!(
            "DualCertReceipt requires primal_mass, dual_mass, and flow_vector, got {}",
            arg_count(app)
        )));
    }
    let primal = validate_rational(expect_app(&app.children[1], "primal_mass")?)?;
    let dual = validate_rational(expect_app(&app.children[2], "dual_mass")?)?;
    if primal != dual {
        return Err(TowerError::DualWitness(format!(
            "InfeasibleDualWitness: non-zero duality gap (primal={}, dual={})",
            support::fraction_str(&primal),
            support::fraction_str(&dual)
        )));
    }
    let flows = expect_app(&app.children[3], "flow_vector")?;
    if flows.opcode() != Some("11") {
        return Err(TowerError::DualWitness(
            "flow_vector must be GraphContainer opcode <11>".to_string(),
        ));
    }
    let mut net: Vec<(String, BigRational)> = Vec::new();
    fn bump(net: &mut Vec<(String, BigRational)>, key: &str, delta: &BigRational) {
        if let Some(entry) = net.iter_mut().find(|(k, _)| k == key) {
            entry.1 = &entry.1 + delta;
        } else {
            net.push((key.to_string(), delta.clone()));
        }
    }
    for (idx, child) in flows.children.iter().skip(1).enumerate() {
        let flow = expect_app(child, &format!("edge_flow_{idx}"))?;
        if flow.opcode() != Some("10011") {
            return Err(TowerError::DualWitness(
                "flow_vector entries must have opcode <10011>".to_string(),
            ));
        }
        if flow.children.len() != 4 {
            return Err(TowerError::Arity(format!(
                "EdgeFlow requires u, v, flow_val, got {}",
                arg_count(flow)
            )));
        }
        let u = expect_atom(&flow.children[1], "u")?.word().to_string();
        let v = expect_atom(&flow.children[2], "v")?.word().to_string();
        let val = validate_rational(expect_app(&flow.children[3], "flow_val")?)?;
        bump(&mut net, &u, &(-val.clone()));
        bump(&mut net, &v, &val);
    }
    for (vertex, total) in &net {
        if !total.is_zero() {
            return Err(TowerError::DualWitness(format!(
                "Flow conservation violated at vertex <{vertex}>: net circulation = {} != 0",
                support::fraction_str(total)
            )));
        }
    }
    Ok(())
}

/// Level 8 opcodes: adjunction `<1111>` and harmonic packet `<10000>`.
pub fn validate_level8_harmonic(app: &App) -> TowerResult<()> {
    match app.opcode() {
        Some("1111") => {
            if app.children.len() != 5 {
                return Err(TowerError::Arity(format!(
                    "AdjunctionPacket requires 4 children, got {}",
                    arg_count(app)
                )));
            }
            expect_atom(&app.children[1], "level_src")?;
            expect_atom(&app.children[2], "level_tgt")?;
            let unit = expect_app(&app.children[3], "unit_map")?;
            let counit = expect_app(&app.children[4], "counit_map")?;
            if unit.opcode() != Some("11110") {
                return Err(TowerError::Validation(
                    "Adjunction child 3 must be UnitMap opcode <11110>".to_string(),
                ));
            }
            if counit.opcode() != Some("11111") {
                return Err(TowerError::Validation(
                    "Adjunction child 4 must be CounitMap opcode <11111>".to_string(),
                ));
            }
        }
        Some("10000") => {
            if app.children.len() != 4 {
                return Err(TowerError::Arity(format!(
                    "HarmonicPacket requires 3 children, got {}",
                    arg_count(app)
                )));
            }
            expect_atom(&app.children[1], "cochain_id")?;
            let arrows = expect_app(&app.children[2], "edge_vector")?;
            validate_level2_graph_element(arrows)?;
            let cert = expect_app(&app.children[3], "dual_cert_receipt")?;
            validate_dual_cert(cert)?;
        }
        _ => {}
    }
    Ok(())
}

fn validate_children(children: &[Packet]) -> TowerResult<()> {
    children.iter().try_for_each(validate_packet_semantics)
}

/// Recursively validate every recognized semantic opcode across levels 0-8.
/// Each node is visited once, so the time does not double per nesting level.
pub fn validate_packet_semantics(packet: &Packet) -> TowerResult<()> {
    let app = match packet {
        Packet::App(app) => app,
        _ => return Ok(()),
    };
    match app.opcode() {
        Some("0") => validate_level1_uplift(app)?,
        Some("1" | "10" | "11" | "100") => validate_level2_node(app)?,
        Some("101") => validate_level3_simplex(app)?,
        Some("110" | "111") => validate_level5_regge(app)?,
        Some("1101" | "11010" | "1110") => validate_level7_orbit(app)?,
        Some("10010") => {
            validate_rational(app)?;
        }
        Some("10001") => validate_dual_cert(app)?,
        Some("1111") => validate_level8_harmonic(app)?,
        Some(opcode @ ("1010" | "10000")) => {
            if opcode == "1010" {
                validate_level5_regge(app)?;
            } else {
                validate_level8_harmonic(app)?;
            }
            // Child 2, the hinge or the edge vector, was validated with its
            // descendants when it is a container.
            let child_done =
                matches!(&app.children[2], Packet::App(child) if child.opcode() == Some("11"));
            validate_children(&app.children[..2])?;
            return validate_children(&app.children[if child_done { 3 } else { 2 }..]);
        }
        Some("1100") => {
            if app.children.len() != 2 {
                return Err(TowerError::Arity(
                    "TypedRefusal opcode <1100> requires exactly 1 code child".to_string(),
                ));
            }
            expect_atom(&app.children[1], "refusal_code")?;
        }
        Some("1011") if app.children.len() != 5 => {
            return Err(TowerError::Arity(
                "HigherCell opcode <1011> requires 4 children".to_string(),
            ));
        }
        _ => {}
    }
    validate_children(&app.children)
}
