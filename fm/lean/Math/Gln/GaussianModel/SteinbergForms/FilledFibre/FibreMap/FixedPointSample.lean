import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Remez
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Continuation

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (deep)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Fibre n K} {G ι κ Z : Type} [Group G] (T : Y.Toric G)
  {ε δ : ℝ} {a : Y.Pt → Bop K}

def Rare (δ : ℝ) (S : Set Y.Pt) : Prop := ∀ g, ∀ r ≥ 0, (deep T r).mean.prob (T.move (g, 1) ⁻¹' S) ≤ δ

variable (Ω Z) in
structure Anchor where
  ae : Filter Z
  emb : Z → SitedFieldEmbedding Ω K
  near : Z → Filter Y.Pt
  act : G × SL(n, ℚ_[ℓ]) → SitedFieldEmbedding Ω Ω
  act_mul (g h) : act (g * h) = (act g).comp (act h)
  thick {S : Set Y.Pt} : (∀ᶠ z in ae, Sᶜ ∈ near z) → ∀ δ > 0, ∃ g, ∃ r ≥ 0, (deep T r).mean.prob (T.move (g, 1) ⁻¹' S) ≤ δ

variable {T}

theorem Rare.union {S R} (h : Rare T ε S) (k : Rare T δ R) : Rare T (ε + δ) (S ∪ R) := fun g r p =>
  (Weight.prob_union_le ..).trans (add_le_add (h g r p) (k g r p))

theorem Rare.empty (p : 0 < δ) : Rare T δ ∅ := by simp [Rare, p.le]

theorem act_copair {K : Lin} [Tensor K] [ValuedField K] {μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : K.Map κ ι) (g : K.Map μ ι) :
    (f.copair g).act (ball 0) = f.act (ball 0) ⊔ g.act (ball 0) := by
  rw [show f.copair g = (Lin.Map.ofMat (.fst + .snd)).comp (f.prod g) by ext; simp, act_comp, act_ofMat, Lin.Sub.sup_eq_map, ← act_prod]; simp

namespace Anchor
variable (A : Anchor Ω Z T)

def sample : Filter (Probe Ω Y) where
  sets := {P | ∀ g, ∀ δ > 0, ∀ᶠ b in flags T, ∃ S, Rare T δ S ∧ ∀ᶠ z in A.ae, ∀ᶠ θ in atTop, ∀ᶠ x in A.near z, x ∉ S →
    ⟨T.move ((1, b) * g) x, (A.emb z).comp (A.act ((1, b) * g)), θ⟩ ∈ P}
  univ_sets _ _ p := .of_forall fun _ => ⟨_, .empty p, by simp⟩
  sets_of_superset h l g δ p := (h g δ p).mono fun _ => .imp fun _ => .imp_right (·.mono fun _ => (·.mono fun _ => (·.mono fun _ h o => l (h o))))
  inter_sets h k g δ p := by
    filter_upwards [h g _ (half_pos p), k g _ (half_pos p)] with b ⟨S, s, h⟩ ⟨R, r, k⟩
    exact ⟨_, add_halves δ ▸ s.union r, (h.and k).mono fun _ h => (h.1.and h.2).mono fun _ h => (h.1.and h.2).mono fun _ h o => (not_or.1 o).imp h.1 h.2⟩

variable {A} {P : Probe Ω Y → Prop}

theorem eventually (h : ∀ g, ∀ᶠ z in A.ae, ∀ᶠ θ in atTop, ∀ᶠ x in A.near z, P ⟨T.move g x, (A.emb z).comp (A.act g), θ⟩) : ∀ᶠ p in A.sample, P p :=
  fun _ _ p => .of_forall fun _ => ⟨_, .empty p, (h _).mono fun _ => (·.mono fun _ => (·.mono fun _ h _ => h))⟩

theorem eventually_depth {Q : SitedFieldEmbedding Ω K → ℝ → Prop} (h : ∀ χ, ∀ᶠ θ in atTop, Q χ θ) : ∀ᶠ p in A.sample, Q p.emb p.depth :=
  eventually fun _ => .of_forall fun _ => (h _).mono fun _ h => .of_forall fun _ => h

theorem eventually_le (d : 0 < δ) (C : ℝ) : ∀ᶠ p in A.sample, C ≤ δ * p.depth :=
  eventually_depth (Q := fun _ θ => C ≤ δ * θ) fun _ => (tendsto_id.const_mul_atTop d).eventually_ge_atTop C

theorem pos : ∀ᶠ p in A.sample, 0 < p.depth := eventually_depth (Q := fun _ θ => 0 < θ) fun _ => eventually_gt_atTop 0

theorem tendsto_move (g) : Tendsto (fun p => ⟨T.move g p.pt, p.emb.comp (A.act g), p.depth⟩) A.sample A.sample := fun _ h k => by
  simpa only [← mul_assoc, T.move_mul _ g, A.act_mul _ g] using! h (k * g)

theorem large {Q : Y.Pt → Prop} (h : ∀ᶠ y in Y.large, Q y) : ∀ᶠ p in A.sample, Q p.pt := fun g _ d => .of_forall fun b =>
  ⟨{y | ¬Q (T.move ((1, b) * g) y)}, fun k r _ => ((Weight.ae_iff _).1 ((deep T r).ae_le (((T.tendsto_move ((1, b) * g)).comp (T.tendsto_move (k, 1))).eventually h))).trans_le d.le,
    .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => not_not.1⟩

theorem loss_le (h : a ∈ Y.ring) (e : 0 < ε) : ∀ᶠ p in A.sample, loss (ε * p.depth) (a p.pt) ≤ ε := fun g δ d => by
  obtain ⟨D, m⟩ := h
  filter_upwards [eventually_keeps ⟨_, T.move_mem g m⟩ (mul_pos d e)] with b ⟨t, h⟩
  refine ⟨{y | ε < loss t (a (T.move ((1, b) * g) y))}, fun k r p => ((deep T r).mean.prob_gt_le (fun y => loss_nonneg t (a (T.move ((1, b) * g) (T.move (k, 1) y)))) e).trans
    ((div_le_iff₀ e).2 (by simpa [← T.move_mul, ← mul_assoc] using h k r p)), .of_forall fun _ => ?_⟩
  exact ((tendsto_id.const_mul_atTop e).eventually_ge_atTop t).mono fun θ l => .of_forall fun x o =>
    (loss_anti _ l).trans (by simpa [← T.move_mul] using o)

theorem ord_le (l) (e : 0 < ε) : ∀ᶠ p in A.sample, Y.ord p.pt l ≤ ε * p.depth := by
  choose u v i _ using fun j => Y.exists_unit (D := .single (.coord l.side j) 1 - .single l 1) (by simp) Set.countable_empty
  filter_upwards [pos, large Y.ord_coord, eventually_all.2 fun j => (large ((i j).1.2.and (i j).3)).and (A.loss_le ⟨_, (i j).1.1⟩ (lt_min e one_half_pos))]
    with ⟨y, _, θ⟩ p o h
  obtain ⟨j, o⟩ := (o l.side).1
  obtain ⟨⟨le, i : u j y * v j y = 1⟩, h⟩ := h j
  refine not_lt.1 fun lt => ?_
  have d : Bop.Deep (Y.ord y l) (u j y) := by simpa [Forms.weight, show Y.ord y _ = 0 from o, Bop.Deep] using le
  have r : (u j y).rank = 1 := by simpa [Bop.rank] using congrArg rk (range_mul_unit i 1)
  replace lt := (mul_le_mul_of_nonneg_right (min_le_left ε (1 / 2)) p.le).trans_lt lt
  have := ((u j y).mul_count_le lt.le).trans (d.len_le le_rfl)
  simp only [loss, r] at h lt this
  nlinarith [min_le_right ε (1 / 2)]

theorem ord_ge (l) (e : 0 < ε) : ∀ᶠ p in A.sample, -(ε * p.depth) ≤ Y.ord p.pt l := by
  obtain ⟨C, h⟩ := Y.bounded (Y.one_mem (D := .single l 1) (by simp))
  filter_upwards [large h, eventually_le e C] with p h k
  replace h := (Real.rpow_le_rpow_left_iff (y := 0) Bop.one_lt).1 (le_of_eq_of_le (by simp) h)
  simp at h; linarith

theorem deep (h : a ∈ Y.ring) (e : 0 < ε) : ∀ᶠ p in A.sample, Bop.Deep (-(ε * p.depth)) (a p.pt) := by
  obtain ⟨D, m⟩ := h
  obtain ⟨C, h⟩ := Y.bounded m
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (1 + ∑ l ∈ D.support, |D l|)
  filter_upwards [pos, large h, eventually_le d C, (eventually_all_finset D.support).2 fun l _ => (A.ord_ge l d).and (ord_le l d)] with p z h k o
  refine h.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le ?_)
  have : Finsupp.linearCombination ℝ (Y.ord p.pt) D ≤ ∑ l ∈ D.support, |D l| * (δ * p.depth) := Finset.sum_le_sum fun l m =>
    (le_abs_self (D l * _)).trans (by grw [abs_mul, abs_le.2 (o l m)])
  rw [← Finset.sum_mul] at this; nlinarith

theorem rk_le [Fintype ι] [Fintype κ] {D} {f : Y.Pt → K.Map κ ι} (h : Y.IsMatrix D f) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ p in A.sample,
    twist (δ * p.depth) ((f p.pt).act (ball 0)) ≤ lat (f p.pt).range ∧
      p.depth * (rk (f p.pt).range - ε) ≤ len (twist (δ * p.depth) ((f p.pt).act (ball 0))) (ball p.depth) := by
  obtain ⟨r, b, m, q⟩ := exists_packed h
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt e (3 * |r|)
  filter_upwards [Ioc_mem_nhdsGT z, Ioc_mem_nhdsGT one_half_pos] with δ ⟨d, δη⟩ ⟨_, δ1⟩
  filter_upwards [pos, A.deep m d, loss_le m d] with ⟨y, _, θ⟩ (p : 0 < θ) lo (hi : (b y).rank - (b y).count (δ * θ) ≤ δ)
  have w : (f y).act (ball 0) ≲ ball 0 := h.elim fun _ e => e.2 y ▸ Bop.act_toMap_within _
  have tw (t) : len (twist (δ * θ) ((f y).act (ball 0))) (ball t) = r * (b y).len (t - δ * θ) := by
    rw [← (q y).2, ← len_twist (δ * θ) _ (ball (t - δ * θ))]; simp
  constructor
  · refine le_inf (twist_le_sub.2 (span_le_iff.1 (by simp))) ((len_eq_zero (by dsimp only; within)).1 ?_)
    rw [tw, zero_sub, ((lo.len_le le_rfl).trans_eq (c := 0) (by simp)).antisymm (len_nonneg ..), mul_zero]
  obtain r0 | r0 := le_total r 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos p.le (by rw [(q y).1]; nlinarith [(b y).rank_nonneg])) (len_nonneg ..)
  rw [abs_of_nonneg r0] at l
  have c : (b y).rank - 3 * δ ≤ (1 - 2 * δ) * (b y).count (δ * θ) := by nlinarith [(Cover.Flags.count_mem (δ * θ) (b y)).2]
  dsimp only
  grw [tw, (q y).1, ← (b y).mul_count_le (s := δ * θ) (by nlinarith), ← l, ← δη]
  nlinarith [mul_le_mul_of_nonneg_left c (mul_nonneg r0 p.le)]

theorem isSample (A : Anchor Ω Z T) (E : T.Ergodic) (L : IsLoeb T) : Sample A.sample where
  pos := pos
  values X Z δ d := eventually_depth (Q := fun χ θ => exc X Z ≤ excMod θ (χ X) (χ Z) + δ) fun χ =>
    ((tendsto_excMod_atTop ..).add_const δ).eventually_const_le (by simpa)
  forms a b ε e := by
    obtain ⟨_, D, _, _, f, h, rfl⟩ := a
    obtain ⟨E, _, _, g, k, rfl⟩ := b.out
    obtain ⟨δ, u, v, w⟩ := ((A.rk_le h e).and ((A.rk_le k e).and (A.rk_le ((h.mono le_sup_left).copair (k.mono le_sup_right)) e))).exists
    filter_upwards [pos, u, v, w] with ⟨y, _, θ⟩ (p : 0 < θ) ⟨u, _⟩ ⟨v, _⟩ ⟨_, w⟩
    have eq : ((f y).copair (g y)).act (ball 0) = (f y).act (ball 0) ⊔ (g y).act (ball 0) := act_copair ..
    have r : ((f y).copair (g y)).range = (f y).range ⊔ (g y).range := by simpa using congr(span $eq)
    dsimp only at u v w ⊢
    rw [eq, r, Hom.map_sup] at w
    replace w := w.trans ((len_mono_left (sup_le_sup u v) _).trans_eq (c := θ * test θ (.fst + .snd) ((f y).range.prod (g y).range)) (by rw [mul_test _ _ p]; simp [← Lin.Sub.sup_eq_map]))
    rw [excMod_eq_test _ _ p, exc]; linarith [le_of_mul_le_mul_left w p]
  thick {S} h δ d := by
    have := neBot_flags E
    obtain ⟨b, R, r, h⟩ := (h 1 _ (half_pos d)).exists
    obtain ⟨k, s, p, l⟩ := A.thick (S := T.move ((1, b) * 1) ⁻¹' S \ R) (h.mono fun _ h => h.exists.elim fun _ => (·.mono fun _ h m => h m.2 m.1)) _ (half_pos d)
    refine ⟨_, (Typical.move (w := (Cover.Points.deep T s).mean) (L ..) T (k, 1)).move T ((1, b) * 1), ?_⟩
    grw [Weight.prob_map, Weight.prob_mono _ (Set.subset_sdiff_union _ R), Weight.prob_union_le, Weight.prob_map, Weight.prob_map, l, r k s p, add_halves]
  absorb h g δ d := by
    obtain ⟨N, l, h⟩ := h _ (half_pos d)
    filter_upwards [h g _ (half_pos d)] with b ⟨S, s, h⟩
    exact ⟨_, add_halves δ ▸ s.union (R := T.move ((1, b) * g) ⁻¹' N) fun k r _ => (((L ..).move T (k, 1)).move T _).prob_le (half_pos d).le l,
      h.mono fun _ => (·.mono fun _ => (·.mono fun _ h o => (not_or.1 o).elim h))⟩

theorem ae_exc_const_eq [Finite ι] (E : T.Ergodic) (L : IsLoeb T) {B} {X : Ω.Sub ι} (h : Continues A.sample B X) {C r}
    (e : ∀ g, ∀ᶠ z in A.ae, exc (A.emb z (A.act g X)) C = r) : ∀ᶠ y in MeasureTheory.ae (outer Y), exc (B y) C = r :=
  (A.isSample E L).ae_eq h.1 (.const C) fun δ d => by
    have : ∀ᶠ p in A.sample, dist (excMod p.depth (p.emb X) C) r < δ / 3 := eventually fun g => (e g).mono fun z e =>
      (Metric.tendsto_nhds.1 (e ▸ tendsto_excMod_atTop ..) (δ / 3) (by positivity)).mono fun _ h => .of_forall fun _ => h
    filter_upwards [pos, this, (A.isSample E L).tight (ε := δ / 3) h.1 (.const C) (by positivity), h.3 (δ / 3) (by positivity), (A.isSample E L).ae h.2]
      with ⟨y, χ, θ⟩ p n t u k
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [abs_lt.1 (Real.dist_eq .. ▸ n), excMod_triangle (B y) (χ X) C p, excMod_triangle (χ X) (B y) C p,
      excMod_swap (B y) (χ X) p, χ.rk_eq X, reducedExcess_le_excess (B y) C p]

end SteinbergForms.Filling.Map.Anchor
