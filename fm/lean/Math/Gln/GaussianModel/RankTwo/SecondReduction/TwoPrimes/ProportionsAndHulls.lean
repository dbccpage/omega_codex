import Gln.GaussianModel.RankTwo.SecondReduction.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SmallErrors
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.ProportionAndDegree
import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Embedding

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory Lattices Congruence Integers Frames

namespace Integers.Frames.Mostly
variable {δ δ' : ℝ} {f f' f'' : G → ℝ}

theorem of_le (h : Mostly δ f) (l : ∀ g, f' g ≤ f g) (d : δ ≤ δ' := by linarith) : Mostly δ' f' :=
  let ⟨e, s, k⟩ := h; ⟨e, s.mono d, fun g => (l g).trans (k g)⟩

theorem plus : Mostly δ f → Mostly δ' f' → Mostly (δ + δ') fun g => f g + f' g
  | ⟨_, s, k⟩, ⟨_, s', k'⟩ => ⟨_, s.add s', fun g => add_le_add (k g) (k' g)⟩

theorem near_trans (h : Mostly δ fun g => |f g - f' g|) (k : Mostly δ' fun g => |f' g - f'' g|) : Mostly (δ + δ') fun g => |f g - f'' g| :=
  (h.plus k).of_le fun _ => abs_sub_le ..

theorem near_symm (h : Mostly δ fun g => |f g - f' g|) : Mostly δ fun g => |f' g - f g| := h.of_le fun _ => (abs_sub_comm ..).le

theorem mean_le {𝒰 : Ultrafilter ℝ} (h : Mostly δ f) (u : (𝒰 : Filter ℝ) ≤ atTop) (b : Bdd f := by fun_prop) : Rows.mean 𝒰 f ≤ δ :=
  let ⟨e, s, l⟩ := h; (Weight.mono _ l b s.bdd).trans (le_of_tendsto (Rows.tendsto_mean u e s.measurable s.bdd) (u s.le))

end Integers.Frames.Mostly

variable {τ : Scale} {E 𝔽 K : Lin} [Tensor E] [Tensor 𝔽] [Tensor K] {𝒜 : Leaf.Line τ 𝔽} {𝓛 : Leaf 𝒜} {P : Type} {ε : ℝ}

theorem Integers.dist_excess_le_dist {ι : Type} [Finite ι] (Z A B : K.Sub ι) : dist (exc Z A) (exc Z B) ≤ dist A B :=
  abs_le.2 ⟨by linarith [excess_triangle₄ Z A B, excess_le_dist₂ A B], by linarith [excess_triangle₄ Z B A, excess_le_dist₂ B A, dist_comm A B]⟩

namespace Leaf.Marked
variable (X : Marked 𝓛) (Z : 𝔽.Sub Unit)

theorem tendsto_leafShare (g) : Tendsto (fun z => exc Z (X.fn g z)) generic (𝓝 (X.leafShare Z g)) :=
  tendsto_nhds_limUnder ⟨_, Functions.Fn.tendsto_excess₂ ⟨_, 𝓛.const Z⟩ (X.fn_fn g)⟩

@[simp] theorem leafShare_top (g) : X.leafShare ⊤ g = X.r g :=
  tendsto_nhds_unique (X.tendsto_leafShare ⊤ g) (by simpa [exc, ← X.corank_fn, corank] using (X.fn_fn g).tendsto.const_sub 1)

@[fun_prop] theorem bdd_leafShare : Bdd (X.leafShare Z) := .of_mem (a := 0) (b := rk Z) fun g =>
  isClosed_Icc.mem_of_tendsto (X.tendsto_leafShare Z g) (.of_forall fun _ => ⟨by simp, excess_le_rk₂ ..⟩)

theorem leafShare_lower (g) (θ : Adele) : X.leafShare Z (g * slide θ) = X.leafShare Z g :=
  tendsto_nhds_unique (X.tendsto_leafShare ..) (by simp only [X.fn_lower]; exact (X.tendsto_leafShare Z g).comp (Leaf.tendsto_add _))

@[fun_prop] theorem continuous_leafShare : Continuous (X.leafShare Z) := Metric.continuous_iff'.2 fun g ε e =>
  (X.continuous_fn g _ (half_pos e)).mono fun g' h => (le_of_tendsto ((X.tendsto_leafShare Z g').dist (X.tendsto_leafShare Z g)) <|
    h.mono fun _ => le_trans (dist_excess_le_dist ..)).trans_lt (half_lt_self e)

theorem leafShare_perm {u : Equiv.Perm Site} (h : ∀ s ∈ X.sites, u s = s) : X.leafShare (perm u Z) = X.leafShare Z := by
  ext g; unfold leafShare; refine congrArg (limUnder generic) (funext fun z => ?_)
  rw [← (perm u).excess_hom_eq Z, On.fixed (X.on_fn g z) h]

theorem eventually_leafShare (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ Z, On 𝒜.sitesᶜ Z → Mostly ε fun g => |exc (Z.pow _) (X.jet g n) / n - X.leafShare Z g| := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat X.size).eventually_le_const e] with n p l Z o
  have c := X.continuous_jets n
  have k (g) : exc (Z.pow _) (X.jet g n) = exc (Z.right (Fin n)) (X.jets g n 0) := by
    rw [jet, show Z.pow (Fin n) = (Z.right (Fin n)).reindex (Equiv.prodPUnit _) by ext; simp, excess_reindex]
  have q : (0 : ℝ) < n := by simpa
  have := small_of_leaves (f := fun g => |exc (Z.right (Fin n)) (X.jets g n 0) - n * X.leafShare Z g|) (δ := X.size) (by fun_prop) (by fun_prop)
    (fun _ => abs_nonneg _) fun g => by
      obtain ⟨s, t, i⟩ := X.integral_share o g n (rk_eq_zero.1 ((𝒜.rk_zeros n.cast_nonneg le_rfl).trans (sub_self _)))
      rw [tendsto_nhds_unique t (X.tendsto_leafShare Z g), ← Angle.integral_cell] at i
      simpa only [leafShare_lower, X.jets_lower, zero_add] using i
  refine ⟨_, (this.const_mul (inv_pos.2 q).le).mono (by rwa [inv_mul_eq_div]), fun g => ?_⟩
  dsimp only
  rw [k, div_sub' q.ne', abs_div, abs_of_pos q, inv_mul_eq_div]

end Leaf.Marked

namespace Integers
variable (up : SitedFieldEmbedding E K) (down : SitedFieldEmbedding E 𝔽) (w : Weight P) (A : P → K.Sub Unit) (X : Leaf.Marked 𝓛)

structure IsPencil (ε : ℝ) (T : Set Site) {n : ℕ} (B : G → E.Sub (Fin n)) : Prop where
  countable : T.Countable
  on (g) : On (T ∪ X.sites) (B g)
  share {Y} : On Tᶜ Y → Mostly ε fun g => |exc (Y.pow _) (up (B g)) / n - w.share A Y|
  jets {K' : Lin} [Tensor K'] (ψ : SitedFieldEmbedding 𝔽 K') {Y} : On Tᶜ Y → Mostly ε fun g => |exc (Y.pow _) (ψ (X.jet g n)) / n - exc (Y.pow _) (ψ (down (B g))) / n|

structure HasPencils : Prop where
  on (z) : On X.sites (A z)
  out : ∀ ε > 0, ∀ᶠ n in atTop, ∀ S : Set Site, S.Countable → Disjoint 𝒜.sites S → ∃ T B, Disjoint S T ∧ IsPencil up down w A X ε T (n := n) B

theorem exists_packed [IsRich E] {n : ℕ} (p : 0 < n) (B : G → E.Sub (Fin n)) [l : HasLim B] {S T : Set Site} (s : S.Countable) (t : T.Countable)
    (d : Disjoint S T) {𝒰 : Ultrafilter ℝ} (u : (𝒰 : Filter ℝ) ≤ atTop) : ∃ (v : Weight (Equiv.Perm Site × G)) (C : _ → E.Sub Unit),
      ∀ {K : Lin} [Tensor K] (σ : SitedFieldEmbedding E K) {Y f δ}, Bdd f → (∀ π : Equiv.Perm Site, (∀ s ∈ S, π s = s) → On Tᶜ (perm π Y) →
        Mostly δ fun g => |exc ((perm π Y).pow _) (σ (B g)) / n - f g|) → |v.share (σ <| C ·) Y - Rows.mean 𝒰 f| ≤ δ := by
  have := NeZero.of_pos p; have := freshPerms_neBot s
  obtain ⟨V, v, b⟩ := l.out
  obtain ⟨Φ, k, -⟩ := (rich_top (Ω := E)).packings (Fin n)
  obtain ⟨ρ, U, -, c, -, e, o⟩ := exists_perm_fresh Set.countable_empty (s.union v) Φ
  rw [Set.empty_union] at o; rw [Set.disjoint_union_left] at e
  refine ⟨(ultrafilterLimitMean (.of (freshPerms S))).prod (Rows.mean 𝒰), fun z => perm z.1⁻¹ (pack (perm ρ Φ) (B z.2)), fun σ Y f δ bdd h => ?_⟩
  refine le_of_tendsto ((tendsto_ultrafilterLimitMean (Ultrafilter.of (freshPerms S)) fun π =>
    Rows.mean 𝒰 fun g => exc Y (σ (perm π⁻¹ (pack (perm ρ Φ) (B g))))).sub_const _).abs (Ultrafilter.of_le _ ?_)
  filter_upwards [eventually_fix S, eventually_on_off S (t.union c) Y] with π fix y
  have i : Indep (perm π Y) (σ (perm ρ Φ)) := by sites [σ.on o, e.1]
  have q := (k.perm ρ).hom σ.toHom
  refine (Weight.abs_sub_le _).trans (Mostly.mean_le ((h π fix (by sites)).of_le fun g => le_of_eq ?_) u)
  have := q.excess_pack_eq_div_card (X := (perm π Y).pow _) (X' := σ (B g)) (by sites [σ.on o, e.1]) (by sites [σ.on o, σ.on (b g), e.2])
  rw [q.packs.pack_pow i.symm, Nat.card_fin] at this
  rw [← this, ← (perm π).excess_hom_eq Y, σ.map_perm π⁻¹, ← perm_mul, mul_inv_cancel, perm_one, Hom.map_pack]
  congr 3; ext; simp [Unique.forall_iff]

theorem share_perm_eq {S} {π : Equiv.Perm Site} (o : ∀ z, On S (A z)) (h : ∀ s ∈ S, π s = s) (Y) : w.share A (perm π Y) = w.share A Y :=
  congrArg w (funext fun z => by rw [← (perm π).excess_hom_eq Y, On.fixed (o z) h])

namespace HasPencils
variable {up down w A X} (h : HasPencils up down w A X)
include h

theorem share (Z) (e : 0 < ε) : Mostly ε fun g => |X.leafShare (down Z) g - w.share A (up Z)| := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨n, k, j⟩ := ((h.out _ p).and (X.eventually_leafShare p)).exists
  obtain ⟨π, S, fix, s, -, d, o⟩ := exists_perm_fresh X.countable 𝒜.countable Z
  obtain ⟨T, B, t, k⟩ := k _ (X.countable.union s) (X.disjoint.union_right d)
  have y := On.compl o t.symm
  have a := k.share (up.on y); have b := k.jets (.id 𝔽) (down.on y)
  have c (g) : exc ((up (perm π Z)).pow _) (up (B g)) = exc ((down (perm π Z)).pow _) (down (B g)) := by
    simpa using (up.excess_hom_eq ((perm π Z).pow _) (B g)).trans (down.excess_hom_eq ..).symm
  simp only [c] at a
  have := ((j _ (down.on (On.compl o (X.disjoint.union_right d)))).near_symm.near_trans b).near_trans a
  rw [down.map_perm, up.map_perm, X.leafShare_perm _ fix, share_perm_eq w A h.on fix] at this
  exact this.of_le fun _ => le_rfl

theorem share_le {K' : Lin} [Tensor K'] (ψ : SitedFieldEmbedding 𝔽 K') {D : SubField K} (y : Maass.PPoint D K') (c : ∀ n (Z : E.Sub (Fin n)), D (up Z) ∧ y (up Z) = ψ (down Z))
    (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ R (s : Retraction D.incl R) J, Disjoint (𝒜.sites ∪ X.sites) R → On (𝒜.sites ∪ R)ᶜ J →
      Mostly ε fun g => exc ((y.through s J).pow _) (ψ (X.jet g m)) / m - w.share A J := by
  filter_upwards [h.out _ (half_pos e)] with n k R r J off j
  obtain ⟨S, d, s, o⟩ := On.exists_countable j
  rw [Set.subset_compl_iff_disjoint_left] at d; rw [Set.disjoint_union_left] at d off
  obtain ⟨T, B, t, k⟩ := k _ (s.union r.countable) (d.1.union_right off.1)
  replace j := On.compl o d.2
  refine ((k.share (On.compl (On.inl o) t.symm)).plus (k.jets ψ (On.compl (y.through_on r j o) t.symm))).of_le fun g => ?_
  have b := up.on (On.compl (k.on g) ((Set.disjoint_union_left.1 t).2.union_right off.2.symm))
  have := div_le_div_of_nonneg_right ((y.through r).exc_value_le₂ (Class.pow (κ := Fin n) _ j) b) n.cast_nonneg
  rw [y.through_eq r (c ..).1 b, (c ..).2, (y.through r).map_pow j] at this
  grw [← le_abs_self, ← le_abs_self]; linarith

variable [IsRich E] [Complete E] [Complete K] {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Leaf.Pt} {Λ : ℝ}

theorem exists_weight (u : (𝒰 : Filter ℝ) ≤ atTop) (e : 0 < ε) : ∃ (v : Weight (Equiv.Perm Site × G)) (C : _ → E.Sub Unit),
    (∀ Y, |v.share (up <| C ·) Y - w.share A Y| ≤ ε) ∧ ∀ Y, |v.share (down <| C ·) Y - Rows.mean 𝒰 (X.leafShare Y)| ≤ ε := by
  obtain ⟨n, p, k, j⟩ := ((eventually_gt_atTop 0).and ((h.out _ (half_pos e)).and (X.eventually_leafShare (half_pos e)))).exists
  obtain ⟨T, B, t, k⟩ := k _ X.countable X.disjoint
  have : HasLim B := .of_on (k.countable.union X.countable) k.on
  obtain ⟨v, C, l⟩ := exists_packed p B X.countable (k.countable.union 𝒜.countable) (t.union_right X.disjoint.symm) u
  refine ⟨v, C, fun Y => ?_, fun Y => l down (X.bdd_leafShare Y) fun π fix o => ?_⟩
  · simpa using l up (Y := Y) (δ := ε) (.const (w.share A Y)) fun π fix o =>
      (k.share (Y := perm π Y) (by sites)).of_le fun _ => by rw [share_perm_eq w A h.on fix]
  · exact ((k.jets (.id 𝔽) (Y := perm π Y) (by sites)).near_symm.near_trans (j _ (by sites))).of_le fun _ => by rw [X.leafShare_perm _ fix]; rfl

theorem minimiser (Z) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ J ≤ Z, exc Z J + Λ * w.share A (up J) ≤ w.hull Λ (up Z) A + ε := by
  obtain ⟨δ, p, d⟩ := exists_pos_mul_lt (half_pos e) Λ
  obtain ⟨v, C, a, -⟩ := h.exists_weight (Ultrafilter.of_le atTop) p
  have := v.hull_le_hull_add (w' := w) (N := up Z) (A := (up <| C ·)) (B := A) (Λ := Λ) (ε := Λ * δ) (fun J _ => by nlinarith [(abs_le.1 (a J)).2]) l
  rw [v.hull_emb up] at this
  obtain ⟨J, i, k⟩ := v.exists_lt_of_hull_lt (this.trans_lt (add_lt_add_right d _))
  have := (abs_le.1 (a (up J))).1
  simp only [Weight.share, Emb.excess_hom_eq] at this k ⊢
  exact ⟨J, i, by nlinarith⟩

theorem hull [Complete 𝔽] (u : (𝒰 : Filter ℝ) ≤ atTop) (g : ↑𝒱 ≤ Leaf.generic) (Z) (l : 0 ≤ Λ) :
    ((Rows.mean 𝒰).prod (ultrafilterLimitMean 𝒱)).hull Λ (down Z) (fun z => X.fn z.1 z.2) = w.hull Λ (up Z) A := eq_of_forall_dist_le fun ε e => by
  obtain ⟨δ, p, d⟩ := exists_pos_mul_lt (half_pos e) Λ
  obtain ⟨v, C, a, b⟩ := h.exists_weight u p
  have k {K : Lin} [Tensor K] [Complete K] (σ : SitedFieldEmbedding E K) {P : Type} (w : Weight P) (A) (a : ∀ Y, |v.share (σ <| C ·) Y - w.share A Y| ≤ δ) :
      |v.hull Λ Z C - w.hull Λ (σ Z) A| ≤ Λ * δ := by
    rw [← v.hull_emb σ, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    constructor <;> exact Weight.hull_le_hull_add _ fun J _ => by nlinarith [abs_le.1 (a J)]
  have := k down ((Rows.mean 𝒰).prod (ultrafilterLimitMean 𝒱)) (fun z => X.fn z.1 z.2) fun Y => by
    convert b Y using 3
    exact congrArg (Rows.mean 𝒰) (funext fun x => tendsto_nhds_unique (tendsto_ultrafilterLimitMean 𝒱 fun z => exc Y (X.fn x z)) ((X.tendsto_leafShare Y x).mono_left g))
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [abs_le.1 this, abs_le.1 (k up w A a)]

end RankTwoForms.Integers.HasPencils
