//! Rung 1-2 supply and pricing kernels: finite mirrors of the Lean theorems
//! of the proposed nodes DER-400 (LocatedCellPrices), DER-401 (TwonessSupply),
//! DER-402 (PointingExtraction) and DER-403 (HornAbovePointConverse).
//!
//! What this file is. Every carrier is an explicit finite set `{0, .., n-1}`
//! (`Bool` is `{0, 1}` with `false = 0`, `true = 1`), every relation is a bit
//! table ([`Rel`] of `spine::floor`), every predicate a `&[bool]` and every
//! map a value table. The functions compute; the quantification over finite
//! classes is done by the tests in `code/rust/tests/spine/supply.rs`.
//!
//! What this file is not. The Rust checks finite instances only. On a finite
//! carrier every relation is decidable, so the logical principles that the
//! Lean modules price (excluded middle, Boolean comprehension, unique choice)
//! hold here by computation and nothing about their status over arbitrary
//! types is tested. The Lean module named in each doc comment is the proof;
//! nothing here extends it. The statements about `Prop` and about arbitrary
//! types (`boolComp_iff`, `located_schema_iff`, `boolSeparation_wlem`,
//! `prop_two`, `pointingExtraction_iff_uniqueChoice` as a schema,
//! `two_not_from_forward_property`) have no finite content beyond the
//! instances listed and are not mirrored as such.

use super::floor::{is_injective, maps, Rel};

/// DER-400, `fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean`.
///
/// Finite instances only. On a finite carrier the four cells A, Bs, Bc, F
/// into Bl hold outright because every table is its own locating function
/// (`located_of_decidable` of DER-90, `bl_iff_located_of_a`); the Lean
/// equivalence of each cell with Boolean comprehension (`cell_a_bl_iff`,
/// `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff`) is over every type
/// and is not tested here. What is mirrored of the pricing direction is the
/// encoding: a predicate is read back from a locating table of the encoding
/// relation (`char_of_located_lvlR`, `char_of_located_lvlS`, `cell_bc_bl_em`).
pub mod der_400 {
    use super::Rel;

    /// `Setting` of NineReadings (DER-103) on a finite carrier, with the
    /// field `Ops` dropped (readings A, Bs, Bc, Bl and F do not use it).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Setting {
        /// The asserted relation `r`.
        pub rel: Rel,
        /// The first designated point `a`.
        pub a: usize,
        /// The second designated point `b`.
        pub b: usize,
        /// The retention store `ret`.
        pub ret: Rel,
        /// The protected-demand store `prot`.
        pub prot: Rel,
    }

    /// Reading `A` of DER-103: the edge is asserted and the relation is irreflexive.
    pub fn reading_a(s: &Setting) -> bool {
        s.rel.holds(s.a, s.b) && s.rel.is_irrefl()
    }

    /// Reading `Bs` of DER-103: `A` and symmetry.
    pub fn reading_bs(s: &Setting) -> bool {
        reading_a(s) && s.rel.is_symmetric()
    }

    /// `Cotrans` of DER-90: `r x y` gives `r x z` or `r z y` for every `z`.
    pub fn is_cotrans(r: &Rel) -> bool {
        let n = r.n();
        r.pairs().iter().all(|&(x, y)| (0..n).all(|z| r.holds(x, z) || r.holds(z, y)))
    }

    /// Reading `Bc` of DER-103: `A` and cotransitivity.
    pub fn reading_bc(s: &Setting) -> bool {
        reading_a(s) && is_cotrans(&s.rel)
    }

    /// Reading `F` of DER-103: `A`, retention and protection at the designated pair.
    pub fn reading_f(s: &Setting) -> bool {
        reading_a(s) && s.ret.holds(s.a, s.b) && s.prot.holds(s.a, s.b)
    }

    /// A locating function for a finite relation: the Boolean table itself
    /// (`located_of_decidable` of DER-90, `located_of_boolComp` here). Finite
    /// instances only: the table exists because the relation is given as bits.
    pub fn locating_table(r: &Rel) -> Vec<Vec<bool>> {
        let n = r.n();
        (0..n).map(|x| (0..n).map(|y| r.holds(x, y)).collect()).collect()
    }

    /// `Located r` witnessed by `f`: `r x y` exactly when `f x y = true`.
    pub fn locates(f: &[Vec<bool>], r: &Rel) -> bool {
        let n = r.n();
        f.len() == n && (0..n).all(|x| f[x].len() == n && (0..n).all(|y| f[x][y] == r.holds(x, y)))
    }

    /// Reading `Bl` of DER-103: `A` and a locating table (`bl_iff_located_of_a`).
    pub fn reading_bl(s: &Setting) -> bool {
        reading_a(s) && locates(&locating_table(&s.rel), &s.rel)
    }

    /// `encO p` of DER-400: carrier `X ⊕ Bool` as `{0, .., n-1}` for `inl`,
    /// `n` for `inr false`, `n + 1` for `inr true`; relation `lvlR p` (from a
    /// point not at level one to a point at level one); edge between the two
    /// bits; retention and protection holding of every pair.
    pub fn enc_o(p: &[bool]) -> Setting {
        let n = p.len();
        let lvl = |u: usize| if u < n { p[u] } else { u == n + 1 };
        let rel = Rel::from_fn(n + 2, |u, v| !lvl(u) && lvl(v));
        Setting { rel, a: n, b: n + 1, ret: Rel::full(n + 2), prot: Rel::full(n + 2) }
    }

    /// `encS p` of DER-400: the same carrier with the symmetric level relation `lvlS p`.
    pub fn enc_s(p: &[bool]) -> Setting {
        let o = enc_o(p);
        Setting { rel: o.rel.union(&o.rel.converse()), ..o }
    }

    /// `char_of_located_lvlR` / `char_of_located_lvlS` of DER-400: the
    /// predicate read back from a locating table of an encoding relation on
    /// `n + 2` points, as `x ↦ f (inr false) (inl x)`.
    pub fn read_back(f: &[Vec<bool>], n: usize) -> Vec<bool> {
        (0..n).map(|x| f[n][x]).collect()
    }

    /// `twoR P` of DER-400 on `Fin 2`: `0 -> 1` asserted, `1 -> 0` exactly when `P`.
    pub fn two_r(p: bool) -> Rel {
        Rel::from_fn(2, |x, y| (x == 0 && y == 1) || (x == 1 && y == 0 && p))
    }

    /// `encTwo P` of DER-400.
    pub fn enc_two(p: bool) -> Setting {
        Setting { rel: two_r(p), a: 0, b: 1, ret: Rel::full(2), prot: Rel::full(2) }
    }

    /// Finite instance of `UniqueChoiceBool` of DER-400: for a relation from
    /// `{0, .., n-1}` into `Bool` given as rows `[R x false, R x true]`, the
    /// function whose graph it is, when the relation is total and
    /// single-valued; `None` otherwise. Finite instances only: here the
    /// function is found by reading the row, which is the step the Lean
    /// principle prices on arbitrary types.
    pub fn unique_choice_bool(rows: &[[bool; 2]]) -> Option<Vec<bool>> {
        rows.iter()
            .map(|row| match row {
                [true, false] => Some(false),
                [false, true] => Some(true),
                _ => None,
            })
            .collect()
    }

    /// `edge_located_iff` of DER-400, right-hand side: the table
    /// `x, y ↦ f x && g y` built from characteristic functions of identity
    /// with `a` and with `b`.
    pub fn edge_table_from_chars(f: &[bool], g: &[bool]) -> Vec<Vec<bool>> {
        f.iter().map(|&fx| g.iter().map(|&gy| fx && gy).collect()).collect()
    }
}

/// DER-401, `fm/lean/Math/WitnessedDifference/TwonessSupply.lean`.
///
/// Finite instances only. Mirrored: the five forms of the supply at a pair
/// (`ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`,
/// `ne_iff_bool_embeds`), `floor_supply_iff_bool_embeds`, the map facts
/// (`atMostOne_image`, `two_of_onto`), the collapse onto the one-point object
/// (`one_point_quotient`, `two_reflected_by_hom`), the closure of "at most
/// one point" under the coded formers and subtypes by cardinality
/// (`interp_atMostOne`, `atMostOne_subtype`, with `sum_two` as the place it
/// stops), and `label_ends_irrefl_iff`. Not mirrored: every statement
/// quantifying over properties or over `Prop`.
pub mod der_401 {
    use super::{is_injective, maps, Rel};

    /// Form 1: `a ≠ b`.
    pub fn ne(a: usize, b: usize) -> bool {
        a != b
    }

    /// Form 2 (`ne_iff_pred_separates`): some predicate on `{0, .., n-1}`
    /// holds of `a` and not of `b`. All `2^n` predicates are tried.
    pub fn pred_separates(n: usize, a: usize, b: usize) -> bool {
        (0u32..(1 << n)).any(|p| p >> a & 1 == 1 && p >> b & 1 == 0)
    }

    /// Form 3 (`ne_iff_irrefl_related`): some irreflexive relation on
    /// `{0, .., n-1}` relates `a` to `b`. All relations are tried (`n <= 4`).
    pub fn irrefl_related(n: usize, a: usize, b: usize) -> bool {
        Rel::all(n).any(|r| r.is_irrefl() && r.holds(a, b))
    }

    /// Form 4 (`ne_iff_readout`): some map into a carrier of at most
    /// `max_values` points sends `a` and `b` to distinct values. The Lean
    /// statement ranges over every type; here over `{0, .., m-1}`, `m <= max_values`.
    pub fn readout_separates(n: usize, a: usize, b: usize, max_values: usize) -> bool {
        (0..=max_values).any(|m| maps(n, m).iter().any(|f| f[a] != f[b]))
    }

    /// Form 5 (`ne_iff_bool_embeds`): some injective map from `Bool` into
    /// `{0, .., n-1}` sends `false` to `a` and `true` to `b`.
    pub fn bool_embeds_at(n: usize, a: usize, b: usize) -> bool {
        maps(2, n).iter().any(|e| e[0] == a && e[1] == b && is_injective(e))
    }

    /// Left side of `floor_supply_iff_bool_embeds`: some irreflexive
    /// relation on `{0, .., n-1}` relates some pair.
    pub fn has_floor_supply(n: usize) -> bool {
        Rel::all(n).any(|r| r.is_irrefl() && !r.pairs().is_empty())
    }

    /// Right side of `floor_supply_iff_bool_embeds`, and of
    /// `two_iff_bool_embeds`: some injective map from `Bool` into `{0, .., n-1}`.
    pub fn bool_embeds(n: usize) -> bool {
        maps(2, n).iter().any(|e| is_injective(e))
    }

    /// Number of distinct values of a map (`atMostOne_image`, `two_of_onto`).
    pub fn image_size(f: &[usize]) -> usize {
        let mut seen: Vec<usize> = f.to_vec();
        seen.sort_unstable();
        seen.dedup();
        seen.len()
    }

    /// `collapse S` of DER-401: the constant map into the one-point carrier.
    pub fn collapse(n: usize) -> Vec<usize> {
        vec![0; n]
    }

    /// Codes for carriers built from one supplied sort: `Code` of DER-401.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum Code {
        /// The supplied sort.
        Atom,
        /// `Unit`.
        Unit,
        /// `Empty`.
        Empty,
        /// Product.
        Prod(Box<Code>, Box<Code>),
        /// Function space.
        Arrow(Box<Code>, Box<Code>),
    }

    /// Number of points of `Code.interp X` when `X` has `x` points. Finite
    /// instances only: "at most one point" is read as cardinality at most 1.
    pub fn card(c: &Code, x: u64) -> u64 {
        match c {
            Code::Atom => x,
            Code::Unit => 1,
            Code::Empty => 0,
            Code::Prod(l, r) => card(l, x) * card(r, x),
            Code::Arrow(l, r) => card(r, x).pow(card(l, x) as u32),
        }
    }

    /// Every code of depth at most `depth`.
    pub fn codes(depth: usize) -> Vec<Code> {
        let mut out = vec![Code::Atom, Code::Unit, Code::Empty];
        if depth > 0 {
            let smaller = codes(depth - 1);
            for l in &smaller {
                for r in &smaller {
                    out.push(Code::Prod(Box::new(l.clone()), Box::new(r.clone())));
                    out.push(Code::Arrow(Box::new(l.clone()), Box::new(r.clone())));
                }
            }
        }
        out
    }

    /// Number of points of the subtype of `{0, .., n-1}` cut out by a
    /// predicate (`atMostOne_subtype`).
    pub fn subtype_card(p: &[bool]) -> usize {
        p.iter().filter(|&&b| b).count()
    }

    /// Number of points of a sum (`sum_two` at `1 + 1`): the former at which
    /// the closure of DER-401 stops.
    pub fn sum_card(l: u64, r: u64) -> u64 {
        l + r
    }

    /// The unshared-ends relation over a label sort (`label_ends_irrefl_iff`):
    /// occurrences `{0, .., k-1}`, labels `{0, .., m-1}`, ends `(o, e)` coded
    /// `o * m + e`, each occurrence running from `(o, e0)` to `(o, e1)`.
    pub fn label_ends(k: usize, m: usize, e0: usize, e1: usize) -> Rel {
        Rel::from_pairs(k * m, &(0..k).map(|o| (o * m + e0, o * m + e1)).collect::<Vec<_>>())
    }

    /// `bool_separates_of_decidableEq`: the Boolean map `x ↦ (x = a)`.
    pub fn separating_map(n: usize, a: usize) -> Vec<bool> {
        (0..n).map(|x| x == a).collect()
    }
}

/// DER-402, `fm/lean/Math/WitnessedDifference/PointingExtraction.lean`.
///
/// Finite instances only. Mirrored: `SingleEdge`, `singleEdge_irrefl`,
/// `firstEdge`, `firstEdge_finds`, `firstEdge_is_pointing`,
/// `one_occurrence_pointing`, and the construction `optR` with `getSome` by
/// which `uniqueChoice_of_pointingExtraction` turns an extractor into a
/// choice function. The equivalence `pointingExtraction_iff_uniqueChoice` is
/// a statement over every type; on a finite table both sides hold by search
/// and the equivalence itself is not tested.
pub mod der_402 {
    use super::Rel;

    /// `SingleEdge r`: the pair `(a, b)` with `a ≠ b` when `r` relates
    /// exactly that ordered pair, `None` otherwise.
    pub fn single_edge(r: &Rel) -> Option<(usize, usize)> {
        match r.pairs().as_slice() {
            [(a, b)] if a != b => Some((*a, *b)),
            _ => None,
        }
    }

    /// `pairs l` of DER-402: all ordered pairs over an enumeration.
    pub fn pairs(l: &[usize]) -> Vec<(usize, usize)> {
        l.iter().flat_map(|&x| l.iter().map(move |&y| (x, y))).collect()
    }

    /// `firstEdge g l` of DER-402: the first pair of the enumeration at which
    /// the table is `true`.
    pub fn first_edge(g: &Rel, l: &[usize]) -> Option<(usize, usize)> {
        pairs(l).into_iter().find(|&(x, y)| g.holds(x, y))
    }

    /// The relation of a quiver with one occurrence from `s` to `t` on
    /// `{0, .., n-1}` (`one_occurrence_pointing`): `qRel` at `Oc = Unit`.
    pub fn one_occurrence(n: usize, s: usize, t: usize) -> Rel {
        Rel::from_pairs(n, &[(s, t)])
    }

    /// `optR R x` of DER-402 on `Option Y` coded as `none = 0`, `some y = y + 1`:
    /// the edges from `none` to each `some y` with `R x y`. `row[y]` is `R x y`.
    pub fn opt_r(row: &[bool]) -> Rel {
        let m = row.len();
        Rel::from_fn(m + 1, |u, v| u == 0 && v > 0 && row[v - 1])
    }

    /// `getSome` after an extractor, as in `uniqueChoice_of_pointingExtraction`:
    /// the value `y` with `R x y` obtained from the pointing of `optR R x`,
    /// when that relation is single-edge.
    pub fn choice_via_pointing(row: &[bool]) -> Option<usize> {
        let r = opt_r(row);
        single_edge(&r)?;
        let l: Vec<usize> = (0..r.n()).collect();
        first_edge(&r, &l).map(|(_, v)| v - 1)
    }
}

/// DER-403, `fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean`, over the
/// grammar of `fm/lean/Math/Logic/HornSoundnessTransfer.lean` (DER-112).
///
/// Finite instances only. Mirrored: the grammar (five atoms, falsum, clauses,
/// `Atom.eval`, `ClauseHolds`, `Holds`), the table search of `one_round` and
/// `search_ends` (seed table, violated clause, growth by one entry), the
/// bound of four entries, and the conclusion of
/// `transfers_above_point_imp_entails_forces_singleton` on the finite
/// carriers and the clause sets the tests enumerate. A clause body is a set
/// of atoms here (a bit mask) where Lean has a list; truth of a body does not
/// depend on order or repetition. `TransfersAbovePoint` quantifies over every
/// type; [`der_403::transfers_above_point_up_to`] checks carriers of bounded
/// size only.
pub mod der_403 {
    use super::Rel;

    /// `Atom` of DER-112, in the order `xx, xy, yx, yy, ident`.
    pub const ATOMS: usize = 5;
    /// Index of the identity atom.
    pub const IDENT: usize = 4;
    /// `Head` of DER-112: an atom index `0..5`, or [`FALSUM`].
    pub const FALSUM: usize = 5;

    /// `Clause` of DER-112: body as a bit mask over the five atoms, head as
    /// an atom index or [`FALSUM`].
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Clause {
        /// Bit `i` set when atom `i` is in the body.
        pub body: u8,
        /// Atom index, or [`FALSUM`].
        pub head: usize,
    }

    /// `irreflClause` of DER-112: `r x x -> falsum`.
    pub const IRREFL_CLAUSE: Clause = Clause { body: 1, head: FALSUM };
    /// `forcesSingleton` of DER-112: `r x x -> x = y`.
    pub const FORCES_SINGLETON: Clause = Clause { body: 1, head: IDENT };

    /// All `32 * 6 = 192` clauses of the grammar (bodies as sets).
    pub fn all_clauses() -> Vec<Clause> {
        (0u8..32).flat_map(|body| (0..=FALSUM).map(move |head| Clause { body, head })).collect()
    }

    /// The position `(p, q)` at which a relation atom reads the relation at
    /// the pair `(x, y)`; `None` for the identity atom.
    pub fn position(atom: usize, x: usize, y: usize) -> Option<(usize, usize)> {
        match atom {
            0 => Some((x, x)),
            1 => Some((x, y)),
            2 => Some((y, x)),
            3 => Some((y, y)),
            _ => None,
        }
    }

    /// `Atom.eval r x y` of DER-112.
    pub fn atom_eval(r: &Rel, x: usize, y: usize, atom: usize) -> bool {
        match position(atom, x, y) {
            Some((p, q)) => r.holds(p, q),
            None => x == y,
        }
    }

    /// The whole body is true at `(x, y)`.
    pub fn body_true(r: &Rel, x: usize, y: usize, c: &Clause) -> bool {
        (0..ATOMS).all(|a| c.body >> a & 1 == 0 || atom_eval(r, x, y, a))
    }

    /// `Head.eval r x y` of DER-112.
    pub fn head_eval(r: &Rel, x: usize, y: usize, head: usize) -> bool {
        head != FALSUM && atom_eval(r, x, y, head)
    }

    /// `ClauseHolds r c` of DER-112.
    pub fn clause_holds(r: &Rel, c: &Clause) -> bool {
        let n = r.n();
        (0..n).all(|x| (0..n).all(|y| !body_true(r, x, y, c) || head_eval(r, x, y, c.head)))
    }

    /// `Holds r phi` of DER-112.
    pub fn holds(r: &Rel, phi: &[Clause]) -> bool {
        phi.iter().all(|c| clause_holds(r, c))
    }

    /// Bounded form of `TransfersAbovePoint phi` of DER-112: on every carrier
    /// of `2..=bound` points (`bound <= 4`) every model is irreflexive. The
    /// Lean definition quantifies over every type with two distinct points.
    pub fn transfers_above_point_up_to(phi: &[Clause], bound: usize) -> bool {
        (2..=bound).all(|n| Rel::all(n).all(|r| !holds(&r, phi) || r.is_irrefl()))
    }

    /// `Viol g c u v` of DER-403 searched as in `exists_violation`: the first
    /// clause and pair of `Bool` at which the body is true and the head false
    /// on the table.
    pub fn find_violation(g: &Rel, phi: &[Clause]) -> Option<(Clause, usize, usize)> {
        for c in phi {
            for u in 0..2 {
                for v in 0..2 {
                    if body_true(g, u, v, c) && !head_eval(g, u, v, c.head) {
                        return Some((*c, u, v));
                    }
                }
            }
        }
        None
    }

    /// How the table search of DER-403 ended.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Outcome {
        /// A violated clause with the identity head off the diagonal: `x = y`.
        Equal,
        /// A violated clause with head falsum: no model has `r x x`.
        Absurd,
        /// The table became a model on `Bool` with a reflexive point, so the
        /// clause set does not transfer above the point.
        TableIsModel,
    }

    /// Record of one run of the search.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Run {
        /// How the search ended.
        pub outcome: Outcome,
        /// Number of `true` entries of the final table (the seed has one).
        pub entries: usize,
        /// Number of rounds, each finding one violated clause or none.
        pub rounds: usize,
        /// Whether every table of the run stayed below the model (`Below`).
        pub below: bool,
    }

    /// The search of `one_round` and `search_ends` of DER-403 for a model `r`
    /// and points `x`, `y` with `r x x`: start from `seed` (the single entry
    /// at `(false, false)`), and while some clause is violated on the table,
    /// stop at head falsum or identity, otherwise add the head's entry
    /// (`upd`). `emb` sends `false` to `x` and `true` to `y`.
    pub fn search(phi: &[Clause], r: &Rel, x: usize, y: usize) -> Run {
        let emb = [x, y];
        let below = |g: &Rel| g.pairs().iter().all(|&(u, v)| r.holds(emb[u], emb[v]));
        let mut g = Rel::from_pairs(2, &[(0, 0)]);
        let mut rounds = 0;
        let mut stayed_below = below(&g);
        loop {
            rounds += 1;
            let entries = g.pairs().len();
            match find_violation(&g, phi) {
                None => return Run { outcome: Outcome::TableIsModel, entries, rounds, below: stayed_below },
                Some((c, _, _)) if c.head == FALSUM => {
                    return Run { outcome: Outcome::Absurd, entries, rounds, below: stayed_below }
                }
                Some((c, _, _)) if c.head == IDENT => {
                    return Run { outcome: Outcome::Equal, entries, rounds, below: stayed_below }
                }
                Some((c, u, v)) => {
                    let (p, q) = position(c.head, u, v).expect("relation atom");
                    g = g.union(&Rel::from_pairs(2, &[(p, q)]));
                    stayed_below = stayed_below && below(&g);
                }
            }
        }
    }
}
