import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.EmbeddingPoints
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.StackedForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.FixedPointSample
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Existence
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.GenericTranslates

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology MeasureTheory
open RankTwoForms.ValuedField (excMod)
open SteinbergForms.Theta (Pattern HaveSameType)
open Cover.Points (Pos leafLattice families fixed around deep Tubular Covering)
open scoped Cover.Points

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {I R Φ : Type}
  [Group Φ] [TopologicalSpace Φ] {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → R} {y : R → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl}
  (Y : Filled (leafLattice c.𝔭) V out y) (𝔪 : 𝔰.Marks) (j : SitedFieldEmbedding (constants O.L).lin K) (𝓕 : Functions 𝔾c Φ E' Fn) (β : SitedFieldEmbedding 𝔰.Far Fn) (u : SitedFieldEmbedding E' V.K)

set_option linter.unusedSectionVars false

structure Input : Prop where
  small : 𝔰.Small
  part : IsPart (⊤ : SubField E')
  generates : 𝓕.const.range.adjoin (β <| 𝔰.coord ·) = ⊤
  const {ι : Type} [Finite ι] (X : E.Sub ι) : 𝓕.const.range (β (𝔰.const X))
  translate (g) (X : 𝔰.Far.Sub Unit) : β (𝔰.translate g X) = 𝓕.translate g (β X)
  fixed : ∀ᵐ z, ∃ ψ, Takes Y 𝔪 j 𝓕 β u (fixed Y z) ψ
  lists (r : Fin 2 → ℕ) : good Y 𝔪 j ∈ (deep Y.toric (r ·)).mean.ae
  steps (h) : Y.HasSteps (c.tame σ) c.𝔭.G.subtype (𝔪.generic c j h)
  ergodic : Y.toric.Ergodic
  tubular : ∃ J, Tubular Y J

namespace Input
variable {Y 𝔪 j 𝓕 β u} (h : Input Y 𝔪 j 𝓕 β u) [IsScaled V] [i : Unbounded (𝒰 : Filter I)] {ε : ℝ}

local instance unbounded : Local.Unbounded 𝒰 := ⟨_, tendsto_natCast_atTop_atTop.comp i.out.choose_spec⟩

def anchor : Anchor Fn (Pos c.𝔭) Y.toric where
  ae := ae volume
  emb z := @Classical.epsilon _ h.fixed.exists.choose_spec.nonempty (Takes Y 𝔪 j 𝓕 β u (Cover.Points.fixed Y z))
  near z := (around Y z).bind fun x => 𝓟 {w ∈ good Y 𝔪 j | ∃ γ ∈ leafLattice c.𝔭, Cover.Points.shift Y γ w = x}
  act g := 𝓕.translate (toModel c g)⁻¹
  act_mul _ _ := SitedFieldEmbedding.ext fun _ _ _ => by simp [Action.mul_apply]
  thick {S} near δ d := by
    obtain ⟨r, l⟩ := eventually_atTop.1 (h.tubular.choose_spec.thick (U := {x | ∀ w ∈ good Y 𝔪 j, ∀ γ ∈ leafLattice c.𝔭, Cover.Points.shift Y γ w = x → w ∉ S})
      (near.mono fun _ h => (eventually_bind.1 h).mono fun _ h _ g γ m e => h ⟨g, γ, m, e⟩) d)
    obtain ⟨g, l⟩ := l (⌈r ·⌉₊) fun _ => Nat.le_ceil _
    exact ⟨g, (⌈r ·⌉₊), fun _ => Nat.cast_nonneg _, le_trans (Weight.prob_mono_ae _ (eventually_of_mem (h.lists (⌈r ·⌉₊))
      fun x k s => by exact fun γ m o => o _ (good_move k _) γ m rfl s)) l⟩

theorem ae_anchor : ∀ᵐ z, Takes Y 𝔪 j 𝓕 β u (Cover.Points.fixed Y z) (h.anchor.emb z) := h.fixed.mono fun _ => Classical.epsilon_spec

theorem sample : Sample h.anchor.sample := h.anchor.isSample h.ergodic (isLoeb Y)

theorem under_value (q : 𝔰.Coord) (e : 0 < ε) :
    ∀ᶠ p in h.anchor.sample, p.pt ∈ good Y 𝔪 j ∧ excMod p.depth (value Y 𝔪 j p.pt q.1 (q.2.1, q.2.2)) (p.emb (β (𝔰.coord q))) ≤ ε :=
  Anchor.eventually fun g => h.ae_anchor.mono fun z t => (eventually_gt_atTop 0).mono fun θ p => eventually_bind.2 <| by
    filter_upwards [eventually_inf_principal.1 ((tendsto_value t.1 q.1 ((c.lift g).1 * q.2.1, q.2.2) θ p).eventually_le_const e)]
    rintro _ l x ⟨k, γ, m, rfl⟩
    replace l := l (value_shift k m).1
    refine ⟨good_move k g, le_of_eq_of_le ((congrArg _ ((t.move h.translate g).eq q)).trans ?_) l⟩
    rw [(value_shift k m).2, value_move, value_move, ValuedField.excMod_swap _ _ p, rk_value_eq k, rk_value_eq t.1, add_sub_cancel_right]

include h in
theorem rk_coord {x} (g : x ∈ good Y 𝔪 j) (q : 𝔰.Coord) : rk (value Y 𝔪 j x q.1 (q.2.1, q.2.2)) = rk (𝔰.coord q) := by
  obtain ⟨z, ψ, t⟩ := h.fixed.exists
  rw [rk_value_eq g, ← rk_value_eq t.1, ← t.eq, Emb.rk_eq, Emb.rk_eq]

abbrev Stacks (_ : Input Y 𝔪 j 𝓕 β u) (q : 𝔰.Coord) := Stack Y (c.tame σ) c.𝔭.G.subtype (𝔪.generic c j q.2.1) ((𝔪.pat q.1).rescale q.2.2)

theorem of_stack {q B} (s : h.Stacks q ε B) : (rk (𝔰.coord q) - ε ≤ Y.gauss.mean fun x => rk (B x)) ∧
    ∀ᶠ x in Y.large, x ∈ good Y 𝔪 j → exc (B x) (value Y 𝔪 j x q.1 (q.2.1, q.2.2)) ≤ ε := by
  have e (x) := (values_eq (𝔪 := 𝔪) (j := j) x q).symm.trans (𝔪.values_eq c j V (Y.pt x) q)
  obtain ⟨z, ψ, t⟩ := h.fixed.exists
  obtain ⟨d, κ, r⟩ := 𝔪.exists_regular
  have := 𝔪.rich
  refine ⟨?_, s.2.mono fun x l g => e x ▸ l (Scope.Marks.good g.2 _)⟩
  rw [← h.rk_coord t.1, e]
  exact le_of_eq_of_le (congrArg (· - ε) (rk_value (l := ()) (Scope.Marks.good t.1.2 q.2.1.1) (r ((𝔪.pat q.1).rescale q.2.2) _))) s.1

theorem exists_stack (p a) (e : 0 < ε) : ∃ w > 0, ∀ s, ∃ (κ : Type) (_ : Fintype κ) (f : Y.Pt → V.K.Map κ Unit),
    Y.IsMatrix ((Real.exp s * w) • Stokes.border m) f ∧ h.Stacks (p, a, s) ε fun x => (f x).range := by
  obtain ⟨d, κ, r⟩ := 𝔪.exists_regular
  obtain ⟨M, M0, hi, order⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop ((𝔪.pat p).degree + (𝔪.pat p).slack)).and
    (eventually_all.2 fun i => eventually_ge_atTop ((𝔪.pat p).order i)))).exists
  obtain ⟨B, B0, H⟩ := (h.steps a.1).stack d κ e (div_pos (𝔪.pat p).slack_pos M0)
  refine ⟨B * M, by positivity, fun s => mul_left_comm B s.exp M ▸ H ((𝔪.pat p).rescale s) _ (r ..) ?_ ?_ fun i => mul_le_mul_of_nonneg_left (order i) s.exp_pos.le⟩
  · exact Eq.le (by rw [Pattern.rescale_slack]; field_simp)
  · exact (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left hi s.exp_pos.le)

theorem under_stack {q B} (s : h.Stacks q ε B) {δ} (d : 0 < δ) : Under h.anchor.sample (ε + δ) B (β (𝔰.coord q)) := by
  filter_upwards [Anchor.pos, h.under_value q d, Anchor.large (h.of_stack s).2] with p z v l
  exact (ValuedField.excMod_triangle _ _ _ z).trans (add_le_add ((ValuedField.reducedExcess_le_excess _ _ z).trans (l v.1)) v.2)

theorem mean_stack {q A B} (s : h.Stacks q ε B) (b : Algebraic B) (a : Continues h.anchor.sample A (β (𝔰.coord q))) :
    (Y.gauss.mean fun x => dist (B x) (A x)) ≤ 3 * ε := by
  have := h.sample.mean_le (c := ε) (isLoeb Y).gauss b a.1 fun δ d => by simpa [add_assoc] using h.sample.eventually_exc_le_add b (h.under_stack s (half_pos d)) a (half_pos d)
  refine (Y.gauss.mean.congr_ae (g := fun x => 2 * exc (B x) (A x) + rk (𝔰.coord q) - rk (B x)) ?_).trans_le (by simp; linarith [(h.of_stack s).1])
  filter_upwards [(isLoeb Y).gauss.ae_le a.2] with x r
  rw [dist_eq_rk, exc]; linarith [rk_sup_add_inf (B x) (A x), β.rk_eq (𝔰.coord q)]

theorem exists_map : ∃ φ : Y.Pt → SitedFieldEmbedding Fn V.K, (∀ x, (φ x).comp 𝓕.const = u) ∧ (∀ q, Continues h.anchor.sample (φ · (β (𝔰.coord q))) (β (𝔰.coord q))) := by
  obtain ⟨_, ψ, t⟩ := h.fixed.exists
  have := h.small.countable.to_subtype
  obtain rfl := t.2
  refine h.sample.exists_map h.part ψ (Anchor.eventually fun g => h.ae_anchor.mono fun z k => .of_forall fun _ => .of_forall fun _ => (k.move h.translate g).2.trans t.2.symm)
    h.generates ?_ (fun q => ?_) fun q => h.sample.exists_continues (isLoeb Y).gauss fun ε e => ?_
  · exact (TopologicalSpace.IsSeparable.iUnion fun p => TopologicalSpace.isSeparable_range (β.continuous.comp (𝔰.continuous_coord p))).mono
      (Set.range_subset_iff.2 fun q => Set.mem_iUnion.2 ⟨q.1, q.2, rfl⟩)
  · exact (h.small.finite _ q.1.2).imp fun S => .imp_right fun o => β.on (𝔰.emb.on_iff.1 (by
      rw [Scope.emb_coord, ← C.value_farFamily]; exact Pattern.on_value _ (Scope.on_map (Scope.on_map o _) _)))
  obtain ⟨_, _, f, m, s⟩ := (h.exists_stack q.1 q.2.1 (half_pos e)).choose_spec.2 q.2.2
  exact ⟨_, .range m, add_halves ε ▸ h.under_stack s (half_pos e), by linarith [(h.of_stack (q := q) s).1, β.rk_eq (𝔰.coord q)]⟩

include h in
theorem ae_ext {φ : Y.Pt → SitedFieldEmbedding Fn V.K} {P : Y.Pt → Prop} {A : Y.Pt → 𝔰.Coord → V.K.Sub Unit} {l} [CountableInterFilter l] (cont : ∀ x, P x → ∀ p, Continuous fun l => A x (p, l))
    (e : ∀ q, ∀ᶠ x in l, P x → φ x (β (𝔰.coord q)) = A x q) : ∀ᶠ x in l, P x → ∀ q, φ x (β (𝔰.coord q)) = A x q := by
  have := h.small.countable.to_subtype
  obtain ⟨v, d⟩ := TopologicalSpace.exists_dense_seq (CM.units × ℝ)
  filter_upwards [eventually_countable_forall.2 fun q : 𝔰.patterns × ℕ => e (q.1, v q.2)] with x e k q
  exact congrFun (d.equalizer ((φ x).continuous.comp (β.continuous.comp (𝔰.continuous_coord q.1))) (cont x k q.1) (funext fun i => e (q.1, i) k)) q.2

theorem takes_of_continues {φ : Y.Pt → SitedFieldEmbedding Fn V.K} (const : ∀ x, (φ x).comp 𝓕.const = u) (cont : ∀ q, Continues h.anchor.sample (φ · (β (𝔰.coord q))) (β (𝔰.coord q))) :
    ∀ᶠ x in ae (outer Y.toFibre), x ∈ good Y 𝔪 j → Takes Y 𝔪 j 𝓕 β u x (φ x) := by
  obtain ⟨d, κ, fine⟩ := 𝔪.fine
  refine (h.ae_ext (φ := φ) (P := (· ∈ good Y 𝔪 j)) (A := fun x => 𝔰.values ((V.diag one_pos).comp j) (families Y x)) (fun x g => (fine (j := (V.diag one_pos).comp j) g.2).continuous)
    fun q => ?_).mono fun x e g => ⟨g, const x, e g⟩
  let η (k : ℕ) : ℝ := 1 / (k + 1)
  have η0 (k) : 0 < η k := by positivity
  choose _ _ f m s using fun k => (h.exists_stack q.1 q.2.1 (ε := η k * η k / 3) (by positivity)).choose_spec.2 q.2.2
  let S := {x | ∀ k, exc (f k x).range (value Y 𝔪 j x q.1 (q.2.1, q.2.2)) ≤ η k * η k / 3}
  have := Small.ae (f := S.indicator fun x => exc (φ x (β (𝔰.coord q))) (value Y 𝔪 j x q.1 (q.2.1, q.2.2))) fun ε e => by
    have t : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k, l⟩ := (((t.const_mul 3).add ((t.mul t).div_const 3)).eventually_le_const (u := ε) (by simpa)).exists
    have a := (IsRange.range (m k)).algebraic
    refine (((a.small (cont q).1 (isLoeb Y).gauss (η0 k) ((h.mean_stack (q := q) (s k) a (cont q)).trans (by linarith))).add (.of_le (by positivity) fun _ => le_rfl)).weaken l).mono
      fun x => Set.indicator_apply_le' (fun m => ?_) fun _ => by positivity
    exact (excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans_eq (dist_comm ..)) (m k))
  filter_upwards [this, ae_le_large (eventually_countable_forall.2 fun k => (h.of_stack (q := q) (s k)).2)] with x z l g
  rw [Set.indicator_of_mem (s := S) (l · g)] at z
  exact (eq_of_le_of_rk_le (excess_eq_zero₂.1 (z.antisymm (exc_nonneg ..))) (by simp [h.rk_coord g])).trans (values_eq x q).symm

theorem exists_exact : ∃ φ : Y.Pt → SitedFieldEmbedding Fn V.K, (∀ x, (φ x).comp 𝓕.const = u) ∧ (∀ q, Continues h.anchor.sample (φ · (β (𝔰.coord q))) (β (𝔰.coord q))) ∧
    ∀ x ψ, Takes Y 𝔪 j 𝓕 β u x ψ → φ x = ψ := by
  obtain ⟨φ, const, cont⟩ := h.exists_map
  have this (x) : ∃ χ : SitedFieldEmbedding Fn V.K, χ.comp 𝓕.const = u ∧ (∀ ψ, Takes Y 𝔪 j 𝓕 β u x ψ → χ = ψ) ∧ ((x ∈ good Y 𝔪 j → Takes Y 𝔪 j 𝓕 β u x (φ x)) → φ x = χ) := by
    obtain ⟨χ, t⟩ | t := em (∃ χ, Takes Y 𝔪 j 𝓕 β u x χ)
    exacts [⟨χ, t.2, fun _ k => t.unique k h.generates, fun k => (k t.1).unique t h.generates⟩, ⟨φ x, const x, fun _ k => (t ⟨_, k⟩).elim, fun _ => rfl⟩]
  choose χ a b e using this
  replace e := (h.takes_of_continues const cont).mono e
  exact ⟨χ, a, fun q => ⟨(cont q).1.congr (e.mono fun _ e => by simp only [e]), by simp,
    fun ε p => (((cont q).3 ε p).and (h.sample.ae e)).mono fun _ h => by simpa only [h.2] using h.1⟩, b⟩

@[irreducible] def map : Y.Pt → SitedFieldEmbedding Fn V.K := h.exists_exact.choose

theorem map_const (x) : (h.map x).comp 𝓕.const = u := by unfold map; exact h.exists_exact.choose_spec.1 x

theorem continues (q) : Continues h.anchor.sample (h.map · (β (𝔰.coord q))) (β (𝔰.coord q)) := by unfold map; exact h.exists_exact.choose_spec.2.1 q

theorem map_eq {x ψ} (t : Takes Y 𝔪 j 𝓕 β u x ψ) : h.map x = ψ := by unfold map; exact h.exists_exact.choose_spec.2.2 x ψ t

theorem ae_takes : ∀ᶠ x in ae (outer Y.toFibre), x ∈ good Y 𝔪 j → Takes Y 𝔪 j 𝓕 β u x (h.map x) := h.takes_of_continues h.map_const h.continues

theorem exists_const {ι : Type} [Finite ι] {X : Fn.Sub ι} : 𝓕.const.range X → ∃ Z, ∀ x, h.map x X = Z := by
  rintro ⟨X, -, rfl⟩; exact ⟨u X, fun x => congr($(h.map_const x) X)⟩

theorem algebraic {ι : Type} [Finite ι] (X : Fn.Sub ι) : Algebraic (h.map · X) :=
  (h.generates ▸ SubField.adjoin_le.2 ⟨fun _ _ _ m => have ⟨Z, e⟩ := h.exists_const m; (Algebraic.const Z).congr (.of_forall (e · |>.symm)),
    fun q => (h.continues q).1⟩ : ⊤ ≤ algebraicFunctions₂ h.map) trivial

theorem near_stack {q B} (s : h.Stacks q ε B) (b : Algebraic B) : (Y.gauss.mean fun x => dist (B x) (h.map x (β (𝔰.coord q)))) ≤ 3 * ε :=
  h.mean_stack s b (h.continues q)

theorem ae_move (g) : ∀ᶠ x in ae (outer Y.toFibre), h.map (Y.toric.move g x) = (h.map x).comp (𝓕.translate (toModel c g)⁻¹) := by
  filter_upwards [h.ae_ext (l := ae (outer Y.toFibre)) (P := fun _ => True) (A := fun x q => h.map (Y.toric.move g x) (𝓕.translate (toModel c g) (β (𝔰.coord q))))
    (fun x _ p => (((h.map _).comp (𝓕.translate _)).comp β).continuous.comp (𝔰.continuous_coord p)) fun q => by
      obtain ⟨r, e⟩ : ∃ r, β (𝔰.coord r) = 𝓕.translate (toModel c g) (β (𝔰.coord q)) :=
        ⟨_, .trans (by rw [𝔰.translate_toGc, 𝔰.act_coord]) (h.translate (Full.toGc (c.lift g)) _)⟩
      have := (h.continues r).move (h.anchor.tendsto_move g)
      rw [show h.anchor.act g (β (𝔰.coord r)) = β (𝔰.coord q) by simp [e, anchor], e] at this
      exact (h.sample.unique (h.continues q) this).mono fun _ e _ => e] with x e
  have : h.map x = (h.map (Y.toric.move g x)).comp (𝓕.translate (toModel c g)) := SitedFieldEmbedding.ext fun _ _ _ => SitedFieldEmbedding.ext_adjoin _ _
    (by rintro _ _ _ ⟨X, -, rfl⟩; simpa [𝓕.translate_const] using congr($((h.map_const x).trans (h.map_const (Y.toric.move g x)).symm) X)) (e trivial) (h.generates.ge trivial)
  exact SitedFieldEmbedding.ext fun _ _ _ => by simp [this]

theorem isMap : Y.toric.IsMap h.map fun g => 𝓕.translate (toModel c g)⁻¹ :=
  ⟨fun X _ => (h.algebraic X).exists_spanned (isLoeb Y), fun b r g => (isLoeb Y b r).ae_le (h.ae_move g)⟩

theorem scales : Y.toric.Scales h.map fun s => β.comp (𝔰.act (𝔰.Fr fun _ => s)) := fun X ε e => by
  refine (uniform_of_adjoin (Y := fun _ => Y.toFibre) (fun s x => (h.map x).comp (β.comp (𝔰.act (𝔰.Fr fun _ => s)))) Real.exp_pos 𝔰.generates ?_ (fun q ε e => ?_) X ε e).imp
    fun w => .imp_right fun k s => (h.algebraic _).spanned (isLoeb Y) (k s)
  · rintro _ _ _ ⟨X, -, rfl⟩ s
    simpa using h.exists_const (h.const (𝔰.base (𝔰.Fr fun _ => s).1.1 X))
  obtain ⟨w, p, H⟩ := h.exists_stack q.1 q.2.1 (ε := ε / 3) (by positivity)
  refine ⟨Real.exp q.2.2 * w * n, by positivity, fun s => ?_⟩
  obtain ⟨_, _, f, m, k⟩ := H (q.2.2 + s)
  have eq : 𝔰.act (𝔰.Fr fun _ => s) (𝔰.coord q) = 𝔰.coord (q.1, q.2.1, q.2.2 + s) := 𝔰.emb.eq_iff.1 (by simp [show CM.dilate 0 = 1 by simpa using (Model.dilate_add 0 0).symm])
  simp only [SitedFieldEmbedding.comp_apply, eq]
  exact spanned_std (.of_le m (fun _ => le_rfl) (h.near_stack k (IsRange.range m).algebraic))
    (fun k => Eq.le (by fin_cases k <;> simp [Stokes.border, Real.exp_add] <;> ring)) (by linarith)

theorem deep_takes (r : Fin 2 → ℕ) : ∀ᶠ x in (deep Y.toric (r ·)).mean.ae, Takes Y 𝔪 j 𝓕 β u x (h.map x) :=
  Eventually.mp (h.lists r) (h.ae_takes.filter_mono (isLoeb Y _ _).ae_le)

theorem gauss_takes : ∀ᶠ x in Y.gauss.mean.ae, ∀ g, Takes Y 𝔪 j 𝓕 β u (Y.toric.move g x) (h.map (Y.toric.move g x)) := by
  rw [show Y.gauss = deep Y.toric fun _ => (0 : ℕ) by simpa [deep] using! Y.toric.vertex_zero.symm]
  exact (h.deep_takes fun _ => 0).mono fun x t g => (h.map_eq (t.move h.translate g)).symm ▸ t.move h.translate g

theorem ae_quotRank_eq_const {ι : Type} [Finite ι] (π : ι → Equiv.Perm Site) (q : ι → 𝔰.Coord) {Z r}
    (e : ∀ g, ∀ᵐ z, exc (h.map (Y.toric.move g (Cover.Points.fixed Y z)) (.pi fun i => perm (π i) (β (𝔰.coord (q i))))) Z = r) :
    ∀ᶠ x in ae (outer Y.toFibre), exc (.pi fun i => perm (π i) (h.map x (β (𝔰.coord (q i))))) Z = r :=
  Anchor.ae_exc_const_eq h.ergodic (isLoeb Y) (.pi (A := fun x i => perm (π i) (h.map x (β (𝔰.coord (q i))))) h.sample fun i => (h.continues (q i)).perm (π i))
    fun g => ((e g).and h.ae_anchor).mono fun z ⟨e, t⟩ => by rwa [h.map_eq (t.move h.translate g)] at e

end SteinbergForms.Filling.Map.Input
