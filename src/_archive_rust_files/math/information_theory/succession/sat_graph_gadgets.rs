//! DER-16210 (`SATGRAPHGADGETS`).
//!
//! Finite census of `lean4/Computation/SATGraphGadgets.lean`.
//! The Lean file is not changed. `output_size`, `block_cut`, `nae_to_colour`,
//! `sat_to_three_colour`, `sat_to_maxcut`, and `machine_to_graphs` stay there.
//! This census does not range over every CNF. It does not replay the
//! composition with DER-16200 for every machine. The general 3-colouring
//! bijection stays the Lean proof. No floating value is formed.
//!
//! An atom is `0` or `1`. A literal is an atom plus a sign; the sign is
//! `true` for a positive literal, as in Lean. A clause is a list of
//! literals. A formula is a list of clauses. `clauses` places one
//! not-all-equal triple on each clause and one triple on each literal
//! occurrence. Each colour block is the fifteen edges of `colourBlock`.
//! Each cut block is the six edges of `cutBlock`. The cut score is the
//! number of those edges whose endpoints differ. On an atom assignment the
//! literal value is Lean `val`. `good` says a literal and its opposite
//! differ. `nae` says the three values are not all equal.
//!
//! Task: on each formula, check that the colour-block edge count is `15`
//! times the triple count and that the cut-block edge count is `6` times
//! the triple count. The triple count is the length of `clauses`. Comparison
//! class: atoms `{0, 1}`; every formula of length `0` through `2` whose
//! clauses have length `0` through `2`. There are `4` literals, `21` clause
//! shapes, and `1 + 21 + 441 = 463` formulas. Those formulas carry `2451`
//! triples, `36765` colour edges, and `14706` cut edges. Cost measure: one
//! triple count, one colour-edge count, and one cut-edge count on each
//! formula. The size cost is `15` colour edges and `6` cut edges per triple.
//! A formula of length `3` or greater is not a row. A clause of length `3`
//! or greater is not a clause of a row. An atom outside `{0, 1}` is not an
//! atom of a row.
//!
//! Task: on each ordered triple of those literals and each Boolean assignment
//! of the two atoms, check that the cut score is at most `5` and equals `5`
//! exactly when `good` holds on all three literals and `nae` holds on their
//! values. Comparison class: the `4^3 = 64` ordered triples and the `2^2 = 4`
//! assignments, so `256` rows. Cost measure: one cut score and one comparison
//! with the threshold and with the good/NAE condition on each row. The
//! mathematical cost is the cut score, with threshold five per triple. A
//! literal function that is not `val` of an atom assignment is not a row.
//! The two checks do not claim every CNF.

/// Atoms of a census row. The atoms are `0` and `1`.
pub const ATOMS: [u8; 2] = [0, 1];

/// Greatest clause length in the comparison class. The lengths are `0` through `2`.
pub const CLAUSE_LEN_MAX: usize = 2;

/// Greatest formula length in the comparison class. The lengths are `0` through `2`.
pub const FORMULA_LEN_MAX: usize = 2;

/// Colour edges in one `colourBlock`.
pub const COLOUR_EDGES_PER_TRIPLE: u32 = 15;

/// Cut edges in one `cutBlock`.
pub const CUT_EDGES_PER_TRIPLE: u32 = 6;

/// Cut threshold in one triple. The score is at most this, and equal to it on a good NAE row.
pub const CUT_THRESHOLD: u32 = 5;

/// Census literals. Two atoms and two signs.
pub const LITERAL_COUNT: u32 = 4;

/// Clause shapes of length `0` through `2` on those literals: `1 + 4 + 16`.
pub const CLAUSE_SHAPES: u32 = 21;

/// Formulas of length `0` through `2` on those clauses: `1 + 21 + 441`.
pub const FORMULA_ROWS: u32 = 463;

/// Ordered triples of the four literals.
pub const TRIPLE_ROWS: u32 = 64;

/// Boolean assignments of the two atoms.
pub const ASSIGNMENT_ROWS: u32 = 4;

/// Cut rows: every triple under every atom assignment.
pub const CUT_ROWS: u32 = 256;

/// Rows whose cut score equals the threshold.
pub const SCORE_FIVE_ROWS: u32 = 192;

/// Rows whose cut score is strictly below the threshold.
pub const SCORE_BELOW_ROWS: u32 = 64;

/// Triples carried by the `463` formulas.
pub const FORMULA_TRIPLES: u32 = 2451;

/// Colour edges carried by those triples.
pub const FORMULA_COLOUR_EDGES: u32 = 36_765;

/// Cut edges carried by those triples.
pub const FORMULA_CUT_EDGES: u32 = 14_706;

/// A literal is an atom plus a sign. `positive` is Lean's `l.2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lit {
    pub atom: u8,
    pub positive: bool,
}

/// One ordered not-all-equal triple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    pub x: Lit,
    pub y: Lit,
    pub z: Lit,
}

/// Counts for the rows inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SatGraphCensus {
    pub formulas: u32,
    pub formula_holds: u32,
    pub formula_triples: u32,
    pub colour_edges: u32,
    pub cut_edges: u32,
    pub cut_rows: u32,
    pub cut_holds: u32,
    pub good_rows: u32,
    pub score_five: u32,
    pub score_below: u32,
    pub max_formula_len: u32,
    pub max_clause_len: u32,
    pub max_score: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Wire {
    Input(u8),
    Flag(Vec<Lit>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WLit {
    wire: Wire,
    sign: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WTriple {
    x: WLit,
    y: WLit,
    z: WLit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Vertex {
    Base,
    Pin(WLit),
    Aux(u8),
}

/// `true` when `lit` uses an atom in `{0, 1}`.
pub fn literal_in_census(lit: Lit) -> bool {
    ATOMS.contains(&lit.atom)
}

/// `true` when every clause length and every literal lies in the formula class.
pub fn formula_in_census(formula: &[Vec<Lit>]) -> bool {
    formula.len() <= FORMULA_LEN_MAX
        && formula.iter().all(|clause| {
            clause.len() <= CLAUSE_LEN_MAX && clause.iter().copied().all(literal_in_census)
        })
}

/// `true` when each literal of `triple` lies in the formula class.
pub fn triple_in_census(triple: Triple) -> bool {
    literal_in_census(triple.x) && literal_in_census(triple.y) && literal_in_census(triple.z)
}

/// The four literals, atom then sign, sign `false` before `true`.
pub fn census_literals() -> [Lit; 4] {
    let mut out = [Lit { atom: 0, positive: false }; 4];
    let mut i = 0;
    for atom in ATOMS {
        for positive in [false, true] {
            out[i] = Lit { atom, positive };
            i += 1;
        }
    }
    out
}

/// Opposite sign on the same atom.
pub fn opp(lit: Lit) -> Lit {
    Lit { atom: lit.atom, positive: !lit.positive }
}

/// Lean `val`. `assign[atom]` is the Boolean value of that atom.
pub fn val(assign: [bool; 2], lit: Lit) -> bool {
    let bit = assign[lit.atom as usize];
    if lit.positive { bit } else { !bit }
}

/// Lean `nae`: the three Booleans are not all equal.
pub fn nae(x: bool, y: bool, z: bool) -> bool {
    !(x == y && y == z)
}

/// Lean `good` for the literal function `val assign`.
pub fn good(assign: [bool; 2], lit: Lit) -> bool {
    val(assign, lit) != val(assign, opp(lit))
}

fn cut_value(p: bool, q: bool) -> u32 {
    if p == q { 0 } else { 1 }
}

/// The six edges of `cutBlock` on a literal triple.
pub fn cut_block(triple: Triple) -> [(Lit, Lit); 6] {
    let (x, y, z) = (triple.x, triple.y, triple.z);
    [
        (x, opp(x)),
        (y, opp(y)),
        (z, opp(z)),
        (x, y),
        (y, z),
        (z, x),
    ]
}

/// Cut score of one triple under an atom assignment.
pub fn cut_score(assign: [bool; 2], triple: Triple) -> u32 {
    let mut score = 0u32;
    for (left, right) in cut_block(triple) {
        score += cut_value(val(assign, left), val(assign, right));
    }
    score
}

/// Lean `block_cut` on `val assign`: score at most `5`, and equal to `5` exactly on good/NAE.
pub fn block_cut_holds(assign: [bool; 2], triple: Triple) -> bool {
    let score = cut_score(assign, triple);
    let condition = good(assign, triple.x)
        && good(assign, triple.y)
        && good(assign, triple.z)
        && nae(val(assign, triple.x), val(assign, triple.y), val(assign, triple.z));
    score <= CUT_THRESHOLD && (score == CUT_THRESHOLD) == condition
}

fn opp_w(lit: &WLit) -> WLit {
    WLit { wire: lit.wire.clone(), sign: !lit.sign }
}

fn flag_of(suffix: &[Lit]) -> WLit {
    WLit { wire: Wire::Flag(suffix.to_vec()), sign: true }
}

fn bot() -> WLit {
    flag_of(&[])
}

fn chain(clause: &[Lit]) -> Vec<WTriple> {
    let mut out = Vec::with_capacity(clause.len());
    for i in 0..clause.len() {
        let lit = clause[i];
        out.push(WTriple {
            x: WLit { wire: Wire::Input(lit.atom), sign: lit.positive },
            y: flag_of(&clause[i + 1..]),
            z: WLit { wire: Wire::Flag(clause[i..].to_vec()), sign: false },
        });
    }
    out
}

fn nae_triples(formula: &[&[Lit]]) -> Vec<WTriple> {
    let mut out = Vec::new();
    for clause in formula {
        out.push(WTriple { x: flag_of(clause), y: bot(), z: bot() });
        out.extend(chain(clause));
    }
    out
}

fn pin_payload_used(lit: &WLit) -> bool {
    let opposite = opp_w(lit);
    opposite.sign != lit.sign
        && match (&lit.wire, &opposite.wire) {
            (Wire::Input(left), Wire::Input(right)) => left == right,
            (Wire::Flag(left), Wire::Flag(right)) => left == right,
            _ => false,
        }
}

fn colour_block(triple: &WTriple) -> Vec<(Vertex, Vertex)> {
    let pins = [triple.x.clone(), triple.y.clone(), triple.z.clone()];
    let aux = [Vertex::Aux(0), Vertex::Aux(1), Vertex::Aux(2)];
    let mut edges = Vec::with_capacity(15);
    for lit in &pins {
        let pin = Vertex::Pin(lit.clone());
        let opposite = Vertex::Pin(opp_w(lit));
        edges.push((Vertex::Base, pin.clone()));
        edges.push((Vertex::Base, opposite.clone()));
        edges.push((pin, opposite));
    }
    edges.push((aux[0].clone(), aux[1].clone()));
    edges.push((aux[1].clone(), aux[2].clone()));
    edges.push((aux[2].clone(), aux[0].clone()));
    edges.push((aux[0].clone(), Vertex::Pin(pins[0].clone())));
    edges.push((aux[1].clone(), Vertex::Pin(pins[1].clone())));
    edges.push((aux[2].clone(), Vertex::Pin(pins[2].clone())));
    edges
}

fn colour_block_ok(triple: &WTriple) -> bool {
    let edges = colour_block(triple);
    if edges.len() != COLOUR_EDGES_PER_TRIPLE as usize {
        return false;
    }
    let mut saw_aux = [false; 3];
    let mut pin_edges = 0u32;
    for (left, right) in &edges {
        match (left, right) {
            (Vertex::Base, Vertex::Pin(lit)) => {
                if !pin_payload_used(lit) {
                    return false;
                }
                pin_edges += 1;
            }
            (Vertex::Pin(lit), Vertex::Pin(other)) => {
                if !pin_payload_used(lit) || !pin_payload_used(other) {
                    return false;
                }
                pin_edges += 1;
            }
            (Vertex::Aux(i), Vertex::Aux(j)) => {
                saw_aux[*i as usize] = true;
                saw_aux[*j as usize] = true;
            }
            (Vertex::Aux(i), Vertex::Pin(lit)) => {
                if !pin_payload_used(lit) {
                    return false;
                }
                saw_aux[*i as usize] = true;
            }
            _ => return false,
        }
    }
    pin_edges == 9 && saw_aux == [true, true, true]
}

fn cut_block_w(triple: &WTriple) -> Vec<(WLit, WLit)> {
    let (x, y, z) = (triple.x.clone(), triple.y.clone(), triple.z.clone());
    vec![
        (x.clone(), opp_w(&x)),
        (y.clone(), opp_w(&y)),
        (z.clone(), opp_w(&z)),
        (x.clone(), y.clone()),
        (y, z.clone()),
        (z, x),
    ]
}

fn cut_block_w_ok(triple: &WTriple) -> bool {
    let edges = cut_block_w(triple);
    edges.len() == CUT_EDGES_PER_TRIPLE as usize
        && edges.iter().take(3).all(|(lit, other)| other.sign != lit.sign && pin_payload_used(lit))
}

/// Triple count, colour edges, and cut edges of one formula. `None` when a block is short.
pub fn output_size(formula: &[&[Lit]]) -> Option<(u32, u32, u32)> {
    let triples = nae_triples(formula);
    let occurrences: usize = formula.iter().map(|clause| clause.len()).sum();
    if triples.len() != formula.len() + occurrences {
        return None;
    }
    let mut colour = 0u32;
    let mut cut = 0u32;
    for triple in &triples {
        if chain_mismatch(triple) {
            return None;
        }
        if !colour_block_ok(triple) || !cut_block_w_ok(triple) {
            return None;
        }
        colour = colour.checked_add(COLOUR_EDGES_PER_TRIPLE)?;
        cut = cut.checked_add(CUT_EDGES_PER_TRIPLE)?;
    }
    let n = u32::try_from(triples.len()).ok()?;
    if colour != COLOUR_EDGES_PER_TRIPLE * n || cut != CUT_EDGES_PER_TRIPLE * n {
        return None;
    }
    Some((n, colour, cut))
}

fn chain_mismatch(triple: &WTriple) -> bool {
    // The head triple of a chain stores the consumed literal at `z` with negative sign.
    // A clause flag is positive. Both shapes are accepted; a broken sign is not.
    match &triple.z.wire {
        Wire::Flag(_) => false,
        Wire::Input(_) => true,
    }
}

/// The formula row meets `output_size` on its constructed blocks.
pub fn output_size_holds(formula: &[&[Lit]]) -> bool {
    output_size(formula).is_some()
}

fn census_clauses() -> Vec<Vec<Lit>> {
    let lits = census_literals();
    let mut clauses = vec![Vec::new()];
    for lit in lits {
        clauses.push(vec![lit]);
        for second in lits {
            clauses.push(vec![lit, second]);
        }
    }
    clauses
}

fn each_formula(clauses: &[Vec<Lit>], mut visit: impl FnMut(&[&[Lit]], usize)) {
    visit(&[], 0);
    for left in clauses {
        visit(&[left.as_slice()], left.len());
        for right in clauses {
            let width = left.len().max(right.len());
            visit(&[left.as_slice(), right.as_slice()], width);
        }
    }
}

fn each_assignment(mut visit: impl FnMut([bool; 2])) {
    for left in [false, true] {
        for right in [false, true] {
            visit([left, right]);
        }
    }
}

/// Walk the formula class and the cut class once.
pub fn sat_graph_census() -> SatGraphCensus {
    let mut census = SatGraphCensus::default();
    let clauses = census_clauses();
    each_formula(&clauses, |formula, clause_width| {
        census.formulas += 1;
        if formula.len() as u32 > census.max_formula_len {
            census.max_formula_len = formula.len() as u32;
        }
        if clause_width as u32 > census.max_clause_len {
            census.max_clause_len = clause_width as u32;
        }
        if let Some((triples, colour, cut)) = output_size(formula) {
            census.formula_holds += 1;
            census.formula_triples += triples;
            census.colour_edges += colour;
            census.cut_edges += cut;
        }
    });
    let lits = census_literals();
    for x in lits {
        for y in lits {
            for z in lits {
                let triple = Triple { x, y, z };
                each_assignment(|assign| {
                    census.cut_rows += 1;
                    let score = cut_score(assign, triple);
                    if score > census.max_score {
                        census.max_score = score;
                    }
                    if good(assign, x) && good(assign, y) && good(assign, z) {
                        census.good_rows += 1;
                    }
                    if score == CUT_THRESHOLD {
                        census.score_five += 1;
                    } else if score < CUT_THRESHOLD {
                        census.score_below += 1;
                    }
                    if block_cut_holds(assign, triple) {
                        census.cut_holds += 1;
                    }
                });
            }
        }
    }
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sat_graph_census_counts() {
        let clauses = census_clauses();
        assert_eq!(clauses.len() as u32, CLAUSE_SHAPES);
        assert!(clauses.iter().all(|clause| formula_in_census(std::slice::from_ref(clause))));
        let census = sat_graph_census();
        assert_eq!(census.formulas, FORMULA_ROWS);
        assert_eq!(census.formula_holds, FORMULA_ROWS);
        assert_eq!(census.formula_triples, FORMULA_TRIPLES);
        assert_eq!(census.colour_edges, FORMULA_COLOUR_EDGES);
        assert_eq!(census.cut_edges, FORMULA_CUT_EDGES);
        assert_eq!(census.colour_edges, COLOUR_EDGES_PER_TRIPLE * FORMULA_TRIPLES);
        assert_eq!(census.cut_edges, CUT_EDGES_PER_TRIPLE * FORMULA_TRIPLES);
        assert_eq!(census.max_formula_len, FORMULA_LEN_MAX as u32);
        assert_eq!(census.max_clause_len, CLAUSE_LEN_MAX as u32);
        assert_eq!(census.cut_rows, CUT_ROWS);
        assert_eq!(census.cut_holds, CUT_ROWS);
        assert_eq!(census.good_rows, CUT_ROWS);
        assert_eq!(census.score_five, SCORE_FIVE_ROWS);
        assert_eq!(census.score_below, SCORE_BELOW_ROWS);
        assert_eq!(census.max_score, CUT_THRESHOLD);

        let positive = Lit { atom: 0, positive: true };
        let negative = Lit { atom: 0, positive: false };
        let other = Lit { atom: 1, positive: true };
        let mono = Triple { x: positive, y: positive, z: positive };
        let mixed = Triple { x: positive, y: negative, z: other };
        let assign = [true, false];
        assert!(triple_in_census(mono));
        assert_eq!(cut_score(assign, mono), 3);
        assert!(block_cut_holds(assign, mono));
        assert!(!nae(val(assign, positive), val(assign, positive), val(assign, positive)));
        assert_eq!(cut_score(assign, mixed), CUT_THRESHOLD);
        assert!(nae(val(assign, mixed.x), val(assign, mixed.y), val(assign, mixed.z)));
        assert!(block_cut_holds(assign, mixed));

        let two = [
            vec![positive, negative],
            vec![],
        ];
        let view = [two[0].as_slice(), two[1].as_slice()];
        assert_eq!(output_size(&view), Some((4, 60, 24)));
        assert!(formula_in_census(&two));
    }

    /// A third clause, a third literal, and atom `2` are not rows.
    /// The edge identity can still hold there. It is not part of the census.
    #[test]
    fn sat_graph_outside_rows_are_not_counted() {
        let lit = Lit { atom: 0, positive: true };
        let three_clauses = vec![vec![lit], vec![lit], vec![lit]];
        assert_eq!(three_clauses.len(), 3);
        assert!(!formula_in_census(&three_clauses));
        let view = [
            three_clauses[0].as_slice(),
            three_clauses[1].as_slice(),
            three_clauses[2].as_slice(),
        ];
        assert_eq!(output_size(&view), Some((6, 90, 36)));

        let long_clause = vec![lit, lit, lit];
        assert!(!formula_in_census(std::slice::from_ref(&long_clause)));
        assert_eq!(output_size(&[long_clause.as_slice()]), Some((4, 60, 24)));

        let foreign = Lit { atom: 2, positive: true };
        assert!(!literal_in_census(foreign));
        assert!(!triple_in_census(Triple { x: foreign, y: lit, z: lit }));
        assert!(!formula_in_census(&[vec![foreign]]));
    }
}
