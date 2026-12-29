//! Typed histories, clipped count reports, layered continuation signatures,
//! and the three named batch statements on completion and future observation.

use super::finite::{rank, Res};

// ---------------------------------------------------------------------------
// TFQ-0657 — `fm/lean/GenerativeHistoryCompression.lean`.
// Mirrors `Signature`, `GeneratedPath`/`Path`, `Path.comp`, `replay`,
// `transitionSignature`, `transitionEvents`, `Interpretation`, `Path.fold`,
// `QuestionTheory`, `ContextEq`, `Compressed`, `compressedComp`,
// `compressedAsk`, `Path.vertexBoundary`, and `Path.nil_comp`,
// `Path.comp_nil`, `Path.comp_assoc`, `replay_transitionEvents`,
// `transitionEvents_comp`, `Path.fold_comp`, `Path.fold_unique`,
// `contextEq_refl`, `contextEq_symm`, `contextEq_trans`,
// `contextEq_preserves_question`, `contextEq_prefix`, `contextEq_suffix`,
// `greatest_question_preserving_congruence`, `compressed_left_identity`,
// `compressed_right_identity`, `compressed_associative`,
// `contextEq_iff_equal_compressed_classes`, `compressedAsk_mk`,
// `Path.vertexBoundary_telescopes`, `parallel_comparison_boundary_zero`.
// Provenance: new (no Rust source at the pinned legacy revisions).
// `ContextEq` quantifies over all prefix and suffix histories; here it is
// checked over contexts of length at most a declared bound, so `true` means
// "not separated up to that bound". The signature and the question are
// supplied; nothing here chooses them or shows a quotient finite.
// ---------------------------------------------------------------------------

/// Objects `0..objects` and typed generators `gens[e] = (source, target)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub objects: usize,
    pub gens: Vec<(usize, usize)>,
}

/// A well-typed history: generator indices, head first.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Path {
    pub source: usize,
    pub target: usize,
    pub edges: Vec<usize>,
}

impl Signature {
    pub fn new(objects: usize, gens: Vec<(usize, usize)>) -> Res<Self> {
        if gens.iter().any(|&(a, b)| a >= objects || b >= objects) {
            return Err("generator endpoint outside objects refused");
        }
        Ok(Self { objects, gens })
    }
    pub fn nil(&self, x: usize) -> Res<Path> {
        if x >= self.objects {
            return Err("object outside carrier refused");
        }
        Ok(Path { source: x, target: x, edges: Vec::new() })
    }
    /// The typed path from `source` along `edges`; refused on a type mismatch.
    pub fn path(&self, source: usize, edges: &[usize]) -> Res<Path> {
        let mut at = self.nil(source)?.target;
        for &e in edges {
            let &(a, b) = self.gens.get(e).ok_or("generator outside signature refused")?;
            if a != at {
                return Err("ill-typed history refused");
            }
            at = b;
        }
        Ok(Path { source, target: at, edges: edges.to_vec() })
    }
    /// Lean `Path.comp`; refused unless the endpoints are compatible.
    pub fn comp(&self, p: &Path, q: &Path) -> Res<Path> {
        if p.target != q.source {
            return Err("incompatible endpoints: composition refused");
        }
        self.path(p.source, &[p.edges.as_slice(), q.edges.as_slice()].concat())
    }
    /// All typed paths of length at most `max_len`, grouped by nothing.
    pub fn paths(&self, max_len: usize) -> Res<Vec<Path>> {
        let mut layer: Vec<Path> = (0..self.objects).map(|x| self.nil(x)).collect::<Res<_>>()?;
        let mut all = layer.clone();
        for _ in 0..max_len {
            let mut next = Vec::new();
            for p in &layer {
                for (e, &(a, b)) in self.gens.iter().enumerate() {
                    if a == p.target {
                        let mut edges = p.edges.clone();
                        edges.push(e);
                        next.push(Path { source: p.source, target: b, edges });
                    }
                }
            }
            if all.len().checked_add(next.len()).map_or(true, |n| n > 1 << 16) {
                return Err("path enumeration above 2^16 refused");
            }
            all.extend(next.iter().cloned());
            layer = next;
        }
        Ok(all)
    }
    /// Lean `Path.fold` into a declared composition system.
    pub fn fold<H>(
        &self,
        p: &Path,
        ident: impl Fn(usize) -> H,
        compose: impl Fn(&H, &H) -> H,
        generator: impl Fn(usize) -> H,
    ) -> Res<H> {
        self.path(p.source, &p.edges)?;
        let mut acc = ident(p.target);
        for &e in p.edges.iter().rev() {
            acc = compose(&generator(e), &acc);
        }
        Ok(acc)
    }
    /// Lean `Path.vertexBoundary`, summed edge by edge.
    pub fn vertex_boundary(&self, p: &Path, vertex: usize) -> Res<i128> {
        self.path(p.source, &p.edges)?;
        let mut total: i128 = 0;
        for &e in &p.edges {
            let (a, b) = self.gens[e];
            total += i128::from(vertex == b) - i128::from(vertex == a);
        }
        Ok(total)
    }
    /// The answers of one question family in every context `(u, v)` of length
    /// at most `max_ctx` each: the bounded stand-in for a `Compressed` class.
    pub fn context_profile(&self, ask: &dyn Fn(&Path) -> u64, p: &Path, max_ctx: usize) -> Res<Vec<u64>> {
        let contexts = self.paths(max_ctx)?;
        let mut profile = Vec::new();
        for u in contexts.iter().filter(|u| u.target == p.source) {
            for v in contexts.iter().filter(|v| v.source == p.target) {
                profile.push(ask(&self.comp(&self.comp(u, p)?, v)?));
            }
        }
        Ok(profile)
    }
    /// Lean `ContextEq`, over contexts of length at most `max_ctx`.
    pub fn context_eq(&self, ask: &dyn Fn(&Path) -> u64, p: &Path, q: &Path, max_ctx: usize) -> Res<bool> {
        if p.source != q.source || p.target != q.target {
            return Err("histories are not parallel: refused");
        }
        Ok(self.context_profile(ask, p, max_ctx)? == self.context_profile(ask, q, max_ctx)?)
    }
}

/// Lean `replay`: deterministic partial replay, head first.
pub fn replay(step: &[Vec<Option<usize>>], events: &[usize], state: usize) -> Res<Option<usize>> {
    let mut at = state;
    for &event in events {
        let row = step.get(at).ok_or("state outside carrier refused")?;
        match row.get(event).ok_or("event outside carrier refused")? {
            None => return Ok(None),
            Some(next) => at = *next,
        }
    }
    if at >= step.len() {
        return Err("state outside carrier refused");
    }
    Ok(Some(at))
}

/// Lean `transitionSignature`: one generator per accepted transition. The
/// second component gives the event of each generator (`transitionEvents`).
pub fn transition_signature(step: &[Vec<Option<usize>>]) -> Res<(Signature, Vec<usize>)> {
    let mut gens = Vec::new();
    let mut events = Vec::new();
    for (source, row) in step.iter().enumerate() {
        for (event, target) in row.iter().enumerate() {
            if let Some(t) = target {
                gens.push((source, *t));
                events.push(event);
            }
        }
    }
    Ok((Signature::new(step.len(), gens)?, events))
}

// ---------------------------------------------------------------------------
// TFQ-0664 — `fm/lean/Math/WitnessedDifference/NativeFutureCompression.lean`, and
// TFQ-0575 — `fm/lean/WitnessedDifference/WdpBatch3.lean`, section 4 only.
// TFQ-0664 mirrors `sumOn`, `signedSum`, `clipped`, `removalAnswers`,
// `BoundedCounts`, `countReport`, `Price`, `priceAdd`, `Offer`, `Signature`,
// `signature`, `FinePath`, `LayerPath`, and `sumOn_add`, `sumOn_sub`,
// `sumOn_zero`, `sumOn_swap`, `normalization_preserves_signed_sum`,
// `sumOn_permutation`, `square_sum_permutation`,
// `clipped_eq_self_of_sum_le_two`, `clipped_signed_counts_unique`,
// `two_removal_answers_determine_clip`, `removal_answers_determine_clips`,
// `count_report_injective`, `unequal_counts_have_separating_observation`,
// `adequate_report_is_injective`, `bound_five_clipped_collision`,
// `priceAdd_zero`, `zero_priceAdd`, `priceAdd_assoc`, `step_projection`,
// `step_reflection`, `layer_path_length`, `fine_path_append`,
// `fine_path_deterministic`, `layer_path_append`, `project_fine_path`,
// `lift_layer_path`, `lifted_empty_path_is_identity`,
// `zero_price_step_retains_occurrence`, `occurrence_count_composes`,
// `horizon_two_composition_bound`.
// TFQ-0575 mirrors `signedCountSum`, `natSum`, `clippedAt`, and
// `clippedAt_eq_self_of_sum_le`, `general_horizon_clipped_signed_counts_unique`,
// `general_horizon_sharp_collision`, `horizonLayerPath_length`,
// `general_horizon_composition_bound` (the same statements at horizon `h`).
// Provenance: `decode_clipped` is ported from
// TFQM@e45ed2e:code/rust/src/wdp/genesis_future_compression.rs
// (`clipped_report`, `decode_clipped`: one capped entry is recovered from
// the signed total), adapted from the fixed cap 2 on `r`/`s` tables to a cap
// `h` on a signed count list, with checked `i128`. The layered signature and
// path functions are new. The same legacy file's census and orbit claims are
// not carried, and nothing here verifies the legacy programs.
// The injectivity range (total at most `2h`) is a statement about this
// report (cap `h` and one signed total), not a bound on any other report.
// ---------------------------------------------------------------------------

/// Checked `sum f(i)` over an index list.
pub fn sum_int<I: Copy>(indices: &[I], f: impl Fn(I) -> Res<i128>) -> Res<i128> {
    let mut total: i128 = 0;
    for &i in indices {
        total = total.checked_add(f(i)?).ok_or("sum overflow refused")?;
    }
    Ok(total)
}

/// Lean `signedSum` / `signedCountSum`: stops at the shorter list.
pub fn signed_sum(signs: &[bool], counts: &[u64]) -> Res<i128> {
    let mut total: i128 = 0;
    for (&sign, &count) in signs.iter().zip(counts) {
        let c = i128::from(count);
        total = total.checked_add(if sign { c } else { -c }).ok_or("signed sum overflow refused")?;
    }
    Ok(total)
}

/// Lean `natSum`, checked.
pub fn nat_sum(counts: &[u64]) -> Res<u64> {
    counts.iter().try_fold(0u64, |acc, &c| acc.checked_add(c).ok_or("count sum overflow refused"))
}

/// Lean `clippedAt h`; `clipped` is `clipped_at(2, _)`.
pub fn clipped_at(h: u64, counts: &[u64]) -> Vec<u64> {
    counts.iter().map(|&c| c.min(h)).collect()
}

/// Lean `removalAnswers`: is the count positive, and positive after one removal.
pub fn removal_answers(count: u64) -> (bool, bool) {
    (count > 0, count > 1)
}

/// Lean `countReport`: the signed total and the removal answers.
pub fn count_report(signs: &[bool], counts: &[u64]) -> Res<(i128, Vec<(bool, bool)>)> {
    if signs.len() != counts.len() {
        return Err("count length mismatch refused");
    }
    Ok((signed_sum(signs, counts)?, counts.iter().map(|&c| removal_answers(c)).collect()))
}

/// Reconstruct the counts with total at most `2h` from their `h`-caps and
/// signed total. Refused when the report is not the report of such counts.
pub fn decode_clipped(h: u64, signs: &[bool], caps: &[u64], total: i128) -> Res<Vec<u64>> {
    if signs.len() != caps.len() {
        return Err("count length mismatch refused");
    }
    if caps.iter().any(|&c| c > h) {
        return Err("clipped entry exceeds the cap refused");
    }
    let mut counts = caps.to_vec();
    let capped: Vec<usize> = (0..caps.len()).filter(|&i| caps[i] == h).collect();
    if capped.len() == 1 && h > 0 {
        let j = capped[0];
        counts[j] = 0;
        let known = signed_sum(signs, &counts)?;
        let rest = total.checked_sub(known).ok_or("decode overflow refused")?;
        let recovered = if signs[j] { rest } else { rest.checked_neg().ok_or("decode overflow refused")? };
        counts[j] = u64::try_from(recovered).map_err(|_| "signed sum does not recover a capped count")?;
        if counts[j] < h {
            return Err("signed sum does not recover a capped count");
        }
    }
    let double = h.checked_mul(2).ok_or("horizon overflow refused")?;
    if nat_sum(&counts)? > double || signed_sum(signs, &counts)? != total || clipped_at(h, &counts) != caps {
        return Err("report is not the report of admitted counts");
    }
    Ok(counts)
}

pub type Price = (u64, u64);

/// Lean `priceAdd`, checked.
pub fn price_add(p: Price, q: Price) -> Res<Price> {
    Ok((
        p.0.checked_add(q.0).ok_or("price overflow refused")?,
        p.1.checked_add(q.1).ok_or("price overflow refused")?,
    ))
}

/// Lean `Offer`: the two refusal outcomes keep different data and have no successor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Offer<S> {
    Disabled,
    Excluded(Price),
    Admitted(Price, S),
}

/// Lean `Signature Terminal Present Action h` as a tree of depth `h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sig {
    Terminal(u64),
    Node(u64, Vec<Offer<Sig>>),
}

/// A supplied deterministic transition table with three offer outcomes:
/// `step[s][a]`, and the two readouts `terminal[s]`, `present[s]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layered {
    pub step: Vec<Vec<Offer<usize>>>,
    pub terminal: Vec<u64>,
    pub present: Vec<u64>,
}

impl Layered {
    pub fn new(step: Vec<Vec<Offer<usize>>>, terminal: Vec<u64>, present: Vec<u64>) -> Res<Self> {
        let n = step.len();
        if terminal.len() != n || present.len() != n {
            return Err("readout shape refused");
        }
        let actions = step.first().map_or(0, |row| row.len());
        for row in &step {
            if row.len() != actions {
                return Err("offer table shape refused");
            }
            if row.iter().any(|o| matches!(o, Offer::Admitted(_, t) if *t >= n)) {
                return Err("offer successor outside carrier refused");
            }
        }
        Ok(Self { step, terminal, present })
    }
    /// Lean `signature terminal present step h s`. Refused above horizon 8.
    pub fn signature(&self, h: usize, s: usize) -> Res<Sig> {
        if s >= self.step.len() {
            return Err("state outside carrier refused");
        }
        if h > 8 {
            return Err("signature horizon above 8 refused");
        }
        if h == 0 {
            return Ok(Sig::Terminal(self.terminal[s]));
        }
        let mut offers = Vec::with_capacity(self.step[s].len());
        for offer in &self.step[s] {
            offers.push(match offer {
                Offer::Disabled => Offer::Disabled,
                Offer::Excluded(p) => Offer::Excluded(*p),
                Offer::Admitted(p, t) => Offer::Admitted(*p, self.signature(h - 1, *t)?),
            });
        }
        Ok(Sig::Node(self.present[s], offers))
    }
    /// Lean `FinePath step s actions price t`: `Ok(None)` when an action is
    /// not admitted. Every occurrence is traversed, zero-price ones included.
    pub fn fine_path(&self, s: usize, actions: &[usize]) -> Res<Option<(Price, usize)>> {
        let mut at = s;
        let mut price: Price = (0, 0);
        if at >= self.step.len() {
            return Err("state outside carrier refused");
        }
        for &a in actions {
            match self.step[at].get(a).ok_or("action outside carrier refused")? {
                Offer::Admitted(p, t) => {
                    price = price_add(price, *p)?;
                    at = *t;
                }
                _ => return Ok(None),
            }
        }
        Ok(Some((price, at)))
    }
}

/// Lean `LayerPath source actions price target`: `Ok(None)` when an action is
/// not admitted or the horizon is exhausted.
pub fn layer_path<'a>(source: &'a Sig, actions: &[usize]) -> Res<Option<(Price, &'a Sig)>> {
    let mut at = source;
    let mut price: Price = (0, 0);
    for &a in actions {
        let Sig::Node(_, offers) = at else { return Ok(None) };
        match offers.get(a).ok_or("action outside carrier refused")? {
            Offer::Admitted(p, child) => {
                price = price_add(price, *p)?;
                at = child;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some((price, at)))
}

// ---------------------------------------------------------------------------
// TFQ-0571 — `fm/lean/Math/WitnessedDifference/WdpBatch2.lean`, section 4 only.
// Mirrors `CompletionDimensionPackage` and `raw_completion_lower_bound`,
// `quotient_completion_lower_bound`, `sharp_joint_completion_lower_bound`,
// `sharp_joint_gap_identity`, `sharp_observer_completion_formula_gen_wdp_70`,
// `equal_image_regime_reduction`, `native_repair_realization_iff_preimage`.
// Provenance: new (no Rust source at the pinned legacy revisions).
// The Lean package takes its dimensions as hypotheses. `from_matrices`
// computes them by exact integer rank from declared matrices, so the
// inequalities are checked on an instance instead of assumed.
// Lower bound: task = complete an observer with kernel K by `m` further rows
// E; comparison class = linear completions sound in the stated sense (raw on
// R, quotient modulo B, or both); cost = the number of rows `m`.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompletionDimensionPackage {
    pub m: usize,
    pub dim_k: usize,
    pub dim_kb: usize,
    pub dim_rk: usize,
    pub dim_rkb: usize,
    pub dim_kl: usize,
    pub dim_rkl: usize,
}

fn apply_rows(rows: &[Vec<i128>], v: &[i128]) -> Res<Vec<i128>> {
    rows.iter()
        .map(|row| {
            if row.len() != v.len() {
                return Err("matrix shape refused");
            }
            let mut total: i128 = 0;
            for (&a, &b) in row.iter().zip(v) {
                total = total
                    .checked_add(a.checked_mul(b).ok_or("product overflow refused")?)
                    .ok_or("sum overflow refused")?;
            }
            Ok(total)
        })
        .collect()
}

/// `dim (span(vectors) /\ ker rows) = rank(vectors) - rank(rows . vectors)`.
fn dim_in_kernel(vectors: &[Vec<i128>], rows: &[Vec<i128>]) -> Res<usize> {
    let images: Vec<Vec<i128>> = vectors.iter().map(|v| apply_rows(rows, v)).collect::<Res<_>>()?;
    rank(vectors)?.checked_sub(rank(&images)?).ok_or("rank inconsistency refused")
}

impl CompletionDimensionPackage {
    /// The six structure hypotheses of the Lean package (truncated subtraction).
    pub fn new(m: usize, dim_k: usize, dim_kb: usize, dim_rk: usize, dim_rkb: usize, dim_kl: usize, dim_rkl: usize) -> Res<Self> {
        if !(dim_rkb <= dim_kb && dim_kb <= dim_k && dim_rkb <= dim_rk && dim_rk <= dim_k) {
            return Err("subspace inclusion dimensions refused");
        }
        if dim_rk.saturating_sub(dim_rkl) > m || dim_k.saturating_sub(dim_kl) > m {
            return Err("rank-nullity bound refused");
        }
        Ok(Self { m, dim_k, dim_kb, dim_rk, dim_rkb, dim_kl, dim_rkl })
    }
    /// Dimensions computed from an observer `q` (rows, kernel K), completion
    /// rows `e` (kernel L), spanning vectors of R and of B, and a declared
    /// spanning set `rb` of `R /\ B`, which is verified by rank.
    pub fn from_matrices(
        n: usize,
        q: &[Vec<i128>],
        e: &[Vec<i128>],
        r: &[Vec<i128>],
        b: &[Vec<i128>],
        rb: &[Vec<i128>],
    ) -> Res<Self> {
        let all = [q, e, r, b, rb];
        if all.iter().any(|m| m.iter().any(|row| row.len() != n)) {
            return Err("matrix shape refused");
        }
        let qe: Vec<Vec<i128>> = q.iter().chain(e).cloned().collect();
        let join = |u: &[Vec<i128>], w: &[Vec<i128>]| -> Vec<Vec<i128>> { u.iter().chain(w).cloned().collect() };
        let (rank_r, rank_b) = (rank(r)?, rank(b)?);
        let meet = (rank_r + rank_b).checked_sub(rank(&join(r, b))?).ok_or("rank inconsistency refused")?;
        if rank(&join(r, rb))? != rank_r || rank(&join(b, rb))? != rank_b || rank(rb)? != meet {
            return Err("declared intersection is not R meet B: refused");
        }
        Self::new(
            e.len(),
            n.checked_sub(rank(q)?).ok_or("rank inconsistency refused")?,
            dim_in_kernel(b, q)?,
            dim_in_kernel(r, q)?,
            dim_in_kernel(rb, q)?,
            n.checked_sub(rank(&qe)?).ok_or("rank inconsistency refused")?,
            dim_in_kernel(r, &qe)?,
        )
    }
    pub fn raw_minimum(&self) -> usize {
        self.dim_rk
    }
    pub fn quotient_minimum(&self) -> usize {
        self.dim_k - self.dim_kb
    }
    pub fn joint_minimum(&self) -> usize {
        self.dim_k - self.dim_kb + self.dim_rkb
    }
    /// `sharp_joint_gap_identity`: separate sum minus joint minimum.
    pub fn gap(&self) -> usize {
        self.dim_rk - self.dim_rkb
    }
    /// `raw_completion_lower_bound`; refused unless `dimRKL = 0`.
    pub fn raw_bound_holds(&self) -> Res<bool> {
        if self.dim_rkl != 0 {
            return Err("completion is not raw-sound: hypothesis refused");
        }
        Ok(self.raw_minimum() <= self.m)
    }
    /// `quotient_completion_lower_bound`; refused unless `dimKL <= dimKB`.
    pub fn quotient_bound_holds(&self) -> Res<bool> {
        if self.dim_kl > self.dim_kb {
            return Err("completion is not quotient-sound: hypothesis refused");
        }
        Ok(self.quotient_minimum() <= self.m)
    }
    /// `sharp_joint_completion_lower_bound`; refused unless
    /// `dimKL + dimRKB <= dimKB`.
    pub fn joint_bound_holds(&self) -> Res<bool> {
        if self.dim_kl + self.dim_rkb > self.dim_kb {
            return Err("completion is not jointly sound: hypothesis refused");
        }
        Ok(self.joint_minimum() <= self.m)
    }
}

/// `sharp_observer_completion_formula_gen_wdp_70`: the row count
/// `dim(R /\ B1) - dim(R /\ B1 /\ ker O0)`; refused when the second
/// dimension exceeds the first.
pub fn observer_completion_rows(dim_rb1: usize, dim_rb1k: usize) -> Res<usize> {
    dim_rb1.checked_sub(dim_rb1k).ok_or("kernel part larger than the subspace refused")
}

/// `native_repair_realization_iff_preimage`: an explicit source preimage of a
/// repair value, or `None`.
pub fn native_preimage<V: Eq>(source_image: &[V], repair_value: &V) -> Option<usize> {
    source_image.iter().position(|v| v == repair_value)
}

// ---------------------------------------------------------------------------
// TFQ-0573 — `fm/lean/WitnessedDifference/WdpBatch3.lean`, section 2 only.
// Mirrors `ObsUpdate`/`HandoffGood` (as `handoff_class`), `EightState`,
// `futureClass`, `flipReadStep`, `restoreStep`, `readA`, `readB`, the five
// cost constants, and `obs_decoder_unique_on_nonempty`,
// `eight_state_realizable_observation_gen_wdp_71`.
// Provenance: new (no Rust source at the pinned legacy revisions).
// Costs are integers in quarter units, as in Lean: 15 < 16 < 24 is
// 15/4 < 4 < 6. The comparison is between these three declared policies in
// this declared cost table only; no optimum over other policies is claimed.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EightState {
    pub branch: bool,
    pub val: bool,
    pub mode: bool,
}

pub fn future_class(s: EightState) -> (bool, bool) {
    (s.branch, s.val)
}
pub fn flip_read_step(s: EightState) -> EightState {
    EightState { branch: !s.branch, val: s.val, mode: true }
}
pub fn restore_step(s: EightState) -> EightState {
    EightState { branch: !s.branch, val: s.val, mode: false }
}
pub fn read_a(s: EightState) -> bool {
    !s.branch && s.val
}
pub fn read_b(s: EightState) -> bool {
    s.branch && s.val
}

pub const COST_FLIP_READ: i64 = 2;
pub const COST_READ_BRANCH: i64 = 4;
pub const COST_READ_COND: i64 = 12;
pub const COST_READ_ALL: i64 = 24;
pub const COST_RESTORE: i64 = 1;

/// The disturbance-plus-restoration policy from a `mode = false` state:
/// returns the final state, the recovered future class, and the cost in
/// quarter units. Refused from a `mode = true` state.
pub fn disturb_read_restore(s0: EightState) -> Res<(EightState, (bool, bool), i64)> {
    if s0.mode {
        return Err("policy is declared on mode-0 states only: refused");
    }
    let s1 = flip_read_step(s0);
    let measured = if s1.branch { read_b(s1) } else { read_a(s1) };
    let cost = COST_FLIP_READ
        .checked_add(COST_READ_COND)
        .and_then(|c| c.checked_add(COST_RESTORE))
        .ok_or("cost overflow refused")?;
    Ok((restore_step(s1), (!s1.branch, measured), cost))
}

/// `HandoffGood k z c` for some `c`: the common class of every pair in `z`;
/// refused when the pairs disagree. `Ok(None)` for empty `z`, where every
/// class is vacuously good and the decoder is not determined.
pub fn handoff_class<K: Eq + Clone>(k: &[K], z: &[(usize, usize)]) -> Res<Option<K>> {
    let mut class: Option<&K> = None;
    for &(x, y) in z {
        let (kx, ky) = (k.get(x).ok_or("state outside carrier refused")?, k.get(y).ok_or("state outside carrier refused")?);
        if kx != ky || class.map_or(false, |c| c != kx) {
            return Err("pairs do not share one class: no handoff");
        }
        class = Some(kx);
    }
    Ok(class.cloned())
}
