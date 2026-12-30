import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SuperharmonicLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open Filling.Cells (apart)
open Divisor (deg)
open scoped MatrixGroups NNReal Pointwise
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)
  (𝒜 : Set (Set (Pt n))) (W : Finset (Wall n))

structure Poles : Prop where
  mem (B) : Leaf.Bounded B → 𝒜 ∈ Leaf.Potential.fine B
  lengths : ∀ D, ∀ a ∈ Y.regular D, Y.Integral D (limFun V a ∘ Y.pt) → ∃ p ∈ Y.units, ∃ q ∈ Y.regular D, (∃ W, HasLengths Y 𝒜 W q) ∧
    (∃ W, ∀ x, Y.pt x ∈ points 𝒰 Y.disc W → ‖limFun V q (Y.pt x)‖ ≤ (ℓ : ℝ) ^ Y.weight x D) ∧
      (∃ W, ∀ x ∈ points 𝒰 Y.disc W, Limited 𝒰 fun i => q i (x i)) ∧
        ∃ W : Set _, W.Countable ∧ ∀ x, Proper 𝒰 Y.disc x → Avoids 𝒰 W x → limFun V a x * limFun V p x = limFun V q x

def SubOff (f : I → G × Pt n → ℝ) : Prop := ∀ R < (1 : ℝ), ∀ d > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ U ∈ 𝒜, Leaf.Affinoid U →
  (∀ z ∈ U, ‖z.entry‖ ≤ R ∧ z.base ∈ Y.disc i ∧ ∀ l ∈ W, d ≤ l.abs z) → ∀ g, NearSub U ε fun z => -f i (g, z)

structure Super (f : I → G × Pt n → ℝ) (u : (I → G × Pt n) → ℝ) (κ : ℝ) : Prop where
  tendsto : ∀ x ∈ points 𝒰 Y.disc W, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (u x))
  top : ∃ T, ∀ i x, f i x ≤ T
  low : ∃ E ≥ 0, deg E 0 + deg E 1 ≤ κ ∧ ∀ x, Y.pt x ∈ points 𝒰 Y.disc W → Y.gauss.height E - Y.weight x E ≤ u (Y.pt x)
  near : ∃ (U : O → Set G) (r : O → ℝ), (∀ o, U o ∈ 𝓝 1 ∧ 0 < r o) ∧ ∀ x ∈ points 𝒰 Y.disc W, ∀ y ∈ points 𝒰 Y.disc W, ∀ γ ∈ Γ,
    (∀ᶠ i in 𝒰, (γ.1 * (x i).1)⁻¹ * (y i).1 ∈ U (out i) ∧ dist (γ.2 • (x i).2).entry (y i).2.entry < r (out i)) → u y = u x
  sub : SubOff Y 𝒜 W f

structure Graded (v : Y.Pt → ℝ) (κ : ℝ) : Prop where
  bdd : Bdd v
  mean (w : Walk O Γ) : w.mean Y 1 0 v = Y.gauss.mean v
  super : ∃ W f u, Super Y 𝒜 W f u κ ∧ ∀ᶠ x in Y.large, Tidy Y x → u (Y.pt x) = v x

variable {Y 𝒜 W} {W' : Finset (Wall n)} {f f' : I → G × Pt n → ℝ} {u u' : (I → G × Pt n) → ℝ} {v v' : Y.Pt → ℝ} {κ κ' c θ : ℝ}

namespace Super
theorem mono (h : Super Y 𝒜 W f u κ) (l : W ≤ W') (k : κ ≤ κ') : Super Y 𝒜 W' f u κ' :=
  let ⟨t, T, ⟨E, a, b, c⟩, ⟨U, r, p, e⟩, s⟩ := h
  ⟨(t · <| points_anti l ·), T, ⟨E, a, b.trans k, (c · <| points_anti l ·)⟩, ⟨U, r, p, fun x a y b => e x (points_anti l a) y (points_anti l b)⟩,
    fun R a d b ε c => (s R a d b ε c).mono fun _ h U a b c => h U a b fun z m => ⟨(c z m).1, (c z m).2.1, fun w k => (c z m).2.2 w (l k)⟩⟩

protected theorem zero : Super Y 𝒜 W 0 0 0 := ⟨fun _ _ => tendsto_const_nhds, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨⊤, 1, by simp⟩,
  fun _ _ _ _ _ e => .of_forall fun _ _ _ _ _ _ => (NearSub.const (-0)).mono e.le⟩

open Classical in
protected theorem add (h : Super Y 𝒜 W f u κ) (k : Super Y 𝒜 W' f' u' κ') : Super Y 𝒜 (W ∪ W') (f + f') (u + u') (κ + κ') := by
  obtain ⟨t, ⟨T, B⟩, ⟨E, a, b, c⟩, ⟨U, r, p, e⟩, s⟩ := h.mono (W' := W ∪ W') le_sup_left le_rfl
  obtain ⟨t', ⟨T', B'⟩, ⟨E', a', b', c'⟩, ⟨U', r', p', e'⟩, s'⟩ := k.mono (W' := W ∪ W') le_sup_right le_rfl
  refine ⟨fun x m => (t x m).add (t' x m), ⟨_, fun i x => add_le_add (B i x) (B' i x)⟩,
    ⟨E + E', add_nonneg a a', by simp; linarith, fun x m => by simp only [map_add, Pi.add_apply]; linarith [c x m, c' x m]⟩,
    ⟨U ⊓ U', r ⊓ r', by simp [p, p'], fun x a y b γ m h => congrArg₂ (· + ·) (e x a y b γ m (h.mono (by simp +contextual))) (e' x a y b γ m (h.mono (by simp +contextual)))⟩,
    fun R a d b ε c => ?_⟩
  filter_upwards [s R a d b _ (half_pos c), s' R a d b _ (half_pos c)] with i h k U a b c g using ((h U a b c g).add (k U a b c g)).mono.congr fun _ _ => neg_add ..

theorem const_mul (o : 0 ≤ c) (h : Super Y 𝒜 W f u κ) : Super Y 𝒜 W (c * f · ·) (c * u ·) (c * κ) :=
  let ⟨t, ⟨_, B⟩, ⟨E, a, b, l⟩, ⟨U, r, p, e⟩, s⟩ := h
  ⟨fun x m => (t x m).const_mul c, ⟨_, fun i x => mul_le_mul_of_nonneg_left (B i x) o⟩,
    ⟨c • E, smul_nonneg o a, by simp [← mul_add]; gcongr, fun x m => by simpa only [map_smul, mul_sub] using! mul_le_mul_of_nonneg_left (l x m) o⟩,
    ⟨U, r, p, fun x a y b γ m h => congrArg _ (e x a y b γ m h)⟩, fun R a d b _ e => let ⟨δ, p, l⟩ := exists_pos_mul_lt e c
      (s R a d b δ p).mono fun _ h U a b c g => (((h U a b c g).const_mul o).mono l.le).congr (by simp)⟩

theorem nonneg (h : Super Y 𝒜 W f u κ) {x} (t : Tidy Y x) : 0 ≤ u (Y.pt x) := let ⟨_, _, _, l⟩ := h.low; by simpa [t.weight] using l x ⟨t.proper, t.avoids _⟩
end Super

namespace Graded
theorem mono (h : Graded Y 𝒜 v κ) (l : κ ≤ κ') : Graded Y 𝒜 v κ' := let ⟨_, _, _, s, e⟩ := h.super; ⟨h.1, h.2, _, _, _, s.mono le_rfl l, e⟩
protected theorem zero : Graded Y 𝒜 0 0 := ⟨⟨0, by simp⟩, by simp [Pi.zero_def], ∅, _, _, .zero, by simp⟩
protected theorem add : Graded Y 𝒜 v κ → Graded Y 𝒜 v' κ' → Graded Y 𝒜 (fun x => v x + v' x) (κ + κ')
  | ⟨_, a, _, _, _, h, e⟩, ⟨_, b, _, _, _, k, f⟩ => ⟨by fun_prop, by simp [a, b], _, _, _, h.add k, by filter_upwards [e, f] with _ e f t using congrArg₂ _ (e t) (f t)⟩
theorem const_mul (o : 0 ≤ c) : Graded Y 𝒜 v κ → Graded Y 𝒜 (c * v ·) (c * κ)
  | ⟨_, a, _, _, _, h, e⟩ => ⟨by fun_prop, by simp [a], _, _, _, h.const_mul o, e.mono fun _ e t => congrArg _ (e t)⟩
theorem sum {α : Type} {v : α → _} {κ : α → ℝ} (s : Finset α) (h : ∀ j ∈ s, Graded Y 𝒜 (v j) (κ j)) : Graded Y 𝒜 (fun x => ∑ j ∈ s, v j x) (∑ j ∈ s, κ j) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons j s _ i => simpa only [Finset.sum_cons] using (h j (by simp)).add (i fun j m => h j (by simp [m]))
end Graded

theorem tidy_points {x} (t : Tidy Y x) (W) : Y.pt x ∈ points 𝒰 Y.disc W := ⟨t.proper, t.avoids _⟩

variable [IsScaled V]

theorem exists_super {D E q} (reg : q ∈ Y.regular D) (h : ∃ W, HasLengths Y 𝒜 W q) (lim : ∃ W, ∀ x ∈ points 𝒰 Y.disc W, Limited 𝒰 fun i => q i (x i)) (Z : Sized Y)
    (bd : ∃ W, ∀ x, Y.pt x ∈ points 𝒰 Y.disc W → ‖limFun V q (Y.pt x)‖ ≤ (ℓ : ℝ) ^ Y.weight x D) (le : D ≤ E) (pos : 0 ≤ E) (o : 0 ≤ θ) :
    ∃ W, Super Y 𝒜 W (fun i x => θ - (q i x).len (θ - Y.gauss.height D)) (fun x => θ - (limFun V q x).len (θ - Y.gauss.height D)) (deg E 0 + deg E 1) := by
  obtain ⟨⟨A, h⟩, ⟨B, lim⟩, ⟨C, bd⟩, F, U, r, p, near⟩ := And.intro h (And.intro lim (And.intro bd (Y.regular_near reg)))
  obtain ⟨W, l⟩ := Finite.exists_le ![A, B, C, F, (E - D).support, E.support]
  refine ⟨W, fun x m => (tendsto_len_limitBoundedOperator V _ (lim x (points_anti (l 1) m))).const_sub θ, ⟨θ, fun _ _ => sub_le_self _ (Bop.len_nonneg ..)⟩, ⟨E, pos, le_rfl, fun x m => ?_⟩,
    ⟨U, r, p, fun x a y b γ m e => by rw [near x y a.1 (fun w m => a.2 w (.inl (l 3 m))) b.1 (fun w m => b.2 w (.inl (l 3 m))) γ m e]⟩,
    fun R a d b ε c => (h R a d b |θ - Y.gauss.height D| ε c).mono fun i h U a b c g => ((h U a b (fun z m => ⟨(c z m).1, (c z m).2.1, fun w k => (c z m).2.2 w (l 0 k)⟩) g _
      (.const (θ - Y.gauss.height D)) (by simp)).add (.const (-θ))).mono.congr fun _ _ => by ring⟩
  have ge {E : Divisor n} (p : 0 ≤ E) (l : E.support ⊆ W) : Y.gauss.height E ≤ Y.weight x E := by
    rw [← E.sum_single, map_finsuppSum, map_finsuppSum]; refine Finset.sum_le_sum fun w k => ?_
    dsimp only; rw [← Finsupp.smul_single_one, map_smul, map_smul]; refine mul_le_mul_of_nonneg_left ?_ (p w)
    have t := (Y.tendsto_ord m.1 (l := w) fun _ e => m.2 _ (.inl (e ▸ l k))).neg
    have := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (ℓ : ℝ))).rpow t (.inl Leaf.ell_gt_zero.ne'))
      ((tendsto_const_nhds (x := ‖w.form‖)).rpow (Z.based.tendsto_size m.1 w.side) (.inl (by simp [w.ne_zero]))) <| by
        filter_upwards [Z.based.off m.1, m.2.pos (.inl (l k))] with i o p
        rw [Wall.ord, neg_neg, Real.rpow_logb Leaf.ell_gt_zero Leaf.ell_gt.ne' (mod_cast p)]; exact Wall.abs_le o w
    simpa [← Z.height, Real.rpow_le_rpow_left_iff Leaf.ell_gt, Forms.weight] using this
  have a := ge (sub_nonneg.2 le) (l 4); have := ge pos (l 5); simp only [map_sub] at a
  have := (Bop.small_of_rank (θ := θ - Y.gauss.height D) (limFun V q (Y.pt x)).rank_le_one).len_le (s := Y.gauss.height E - Y.weight x E - Y.gauss.height D)
    (Deep.mono (t := -Y.weight x D) (by simpa [Deep] using bd x (points_anti (l 2) m)))
  linarith

namespace Poles
variable [Unbounded (𝒰 : Filter I)] (P : Poles Y 𝒜) (S : Y.Stationary) (Z : Sized Y)
include P S Z

theorem graded {D E a} (h : Y.Integral D a) (le : D ≤ E) (pos : 0 ≤ E) (o : 0 ≤ θ) :
    Graded Y 𝒜 (fun x => θ - lenIn (-Y.gauss.height D) (θ - Y.gauss.height D) (a x)) (deg E 0 + deg E 1) := by
  obtain ⟨p, u, q, reg, e⟩ := Y.fraction h.mem
  replace e : ∀ᶠ x in Y.large, (limFun V q (Y.pt x)).lattice = (a x).lattice := by filter_upwards [e, large_unit u] with x e u using e ▸ Bop.lattice_mul_unit u _
  obtain ⟨p, u, s, reg, len, bd, lim, _, c, eq⟩ := P.lengths D q reg ⟨Y.regular_mem reg, (h.le.and e).mono fun x h => by
    rw [← neg_neg (Y.weight x D), ← Deep, Bop.deep_iff] at h ⊢; exact h.2.trans_le h.1⟩
  obtain ⟨W, sup⟩ := exists_super reg len lim Z bd le pos o
  refine ⟨by fun_prop, fun w => by simpa [Y.toric.vertex_zero] using w.mean_form S 1 0 ⟨D, h.mem⟩ _ _, _, _, _, sup, ?_⟩
  filter_upwards [e, large_unit u, large_proper c] with x e u p t
  rw [lenIn, ← e, ← Bop.lattice_mul_unit u, eq _ p.1 p.2, inf_eq_left.2 (Bop.deep_iff.1 (by simpa [Deep, t.weight] using bd.choose_spec x (tidy_points t _)))]; rfl

theorem graded_vanishes {D a t} (m : a ∈ Y.forms D) (h : Y.gauss.Vanishes D t a) : ∃ κ, ∀ θ ≥ 0,
    Graded Y 𝒜 (fun x => θ - lenIn (t - Y.gauss.height D) (θ + (t - Y.gauss.height D)) (a x)) κ := by
  refine ⟨deg (D ⊔ 0) 0 + deg (D ⊔ 0) 1, fun θ o => ?_⟩
  convert P.graded S Z (a := pw (-t) * a) ⟨Y.mul_mem' (Y.const_mem _) m, h.le.mono fun x h => by
    simpa [Deep] using (Deep.power (-t)).mul (t := t - Y.weight x D) (θ := -Y.weight x D) (b := a x) (by simpa [Deep, Frames.List.weight, Y.gauss_metric] using h)⟩
    le_sup_left le_sup_right o using 3
  simp [lenIn, FilledFibreForms.len_twist_inf_ball]; ring_nf

theorem cost_exists_graded_of_mem_cone {v} (h : v ∈ integralFormColengthConeCost Y.toFibre) (o : 0 ≤ θ) : ∃ κ, Graded Y 𝒜 (v θ) κ :=
  Submodule.span_induction (p := fun v _ => ∃ κ, Graded Y 𝒜 (v θ) κ) (forall_mem_image.2 fun a ⟨⟨D, m⟩, h⟩ =>
    (P.graded_vanishes S Z m ((Y.gauss.vanishes_iff_ae (t := Y.gauss.height D) m).2 (h.mono fun _ h => Bop.deep_iff.1 (by simpa)))).imp fun _ h => by simpa [cost] using h θ o)
    ⟨_, .zero⟩ (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) (fun c _ _ ⟨_, h⟩ => ⟨_, h.const_mul c.2⟩) h

theorem defect {d} (h : d ∈ defects Y.toFibre) : ∀ ε > 0, ∃ v, Graded Y 𝒜 v ε ∧ d ≤ v ∧ Y.gauss.mean v ≤ Y.gauss.mean d + ε := by
  refine Submodule.span_induction (forall_mem_image.2 ?_) (fun _ e => ⟨0, .mono .zero e.le, le_rfl, by linarith⟩) ?_ ?_ h
  · rintro a ⟨D, m⟩ ε e
    obtain ⟨t, h⟩ := Y.gauss.exists_vanishes m
    obtain ⟨κ, h⟩ := P.graded_vanishes S Z m h
    generalize t - _ = s at h
    have T := tendsto_atTop_add_const_right _ s tendsto_id
    obtain ⟨θ, o, p, c, b⟩ := ((eventually_gt_atTop 0).and <| (T.eventually_gt_atTop 0).and <| ((tendsto_id.const_div_atTop κ).eventually_le_const e).and <|
      (((Y.gauss.tendsto_length m s).comp T).mul ((tendsto_id.const_div_atTop s).const_add 1)).eventually_const_le (u := Y.gauss.rank a - ε) (by simpa)).exists
    simp only [id, Function.comp, one_add_div o.ne', div_mul_div_cancel₀ (show θ + s ≠ 0 from p.ne')] at c b
    rw [div_eq_inv_mul] at c b
    refine ⟨_, ((h θ o.le).const_mul (inv_pos.2 o).le).mono c, fun x => (le_inv_mul_iff₀ o).2 ?_, ?_⟩
    · have r := (Bop.rank_mul_le_right (Bop.power V.K (-s)).1 (a x))
      dsimp only; grw [← r]; simpa [cost, lenIn, FilledFibreForms.len_twist_inf_ball] using corank_le o.le ((Bop.power V.K (-s)).1 * a x)
    simp only [Frames.List.length, Frames.List.rank] at b
    simp [mul_sub, o.ne']; linarith
  · rintro _ _ - - h k ε e
    obtain ⟨⟨_, h, a, b⟩, _, k, c, d⟩ := And.intro (h _ (half_pos e)) (k _ (half_pos e))
    exact ⟨_, (h.add k).mono (by simp), add_le_add a c, by simp [Pi.add_def]; linarith⟩
  rintro c _ - h ε e
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e c
  obtain ⟨_, h, a, b⟩ := h δ p
  exact ⟨_, (h.const_mul c.coe_nonneg).mono l.le, fun x => mul_le_mul_of_nonneg_left (a x) c.2, by simp [Pi.smul_def, NNReal.smul_def]; nlinarith [c.coe_nonneg]⟩

theorem saturate {A : I → Set (G × Pt n)} (tidy : ∀ x, (∀ᶠ i in 𝒰, Y.pt x i ∈ A i) → Tidy Y x) (h : ∀ᶠ x in Y.large, ∀ᶠ i in 𝒰, Y.pt x i ∉ A i) (M : ℝ) :
    ∃ W f u, Super Y 𝒜 W f u 0 ∧ (∀ᶠ x in Y.large, u (Y.pt x) = 0) ∧ ∀ᶠ i in 𝒰, ∀ z ∈ A i, M ≤ f i z := by
  obtain ⟨_, U, -, c, l, h⟩ := Y.mem_large.1 h
  have H (p) : ∃ W f u, Super Y 𝒜 W f u 0 ∧ (∀ᶠ x in Y.large, u (Y.pt x) = 0) ∧ ∀ x, Tidy Y x → u (Y.pt x) ≤ 0 → p ∈ U → (limFun V p (Y.pt x)).lattice = ball 0 := by
    by_cases m : p ∈ U; swap; · exact ⟨∅, _, _, .zero, by simp, by simp [m]⟩
    obtain ⟨reg, -, W, c, int⟩ := Y.mem_units.1 (l m)
    obtain ⟨r, unit, q, reg, len, bd, lim, _, c, eq⟩ := P.lengths 0 p reg ⟨Y.regular_mem reg, (large_proper c).mono fun x h => by simpa using int _ h.1 h.2⟩
    obtain ⟨W, sup⟩ := exists_super reg len lim Z bd le_rfl le_rfl zero_le_one
    refine ⟨_, _, _, sup.mono le_rfl (by simp), ?_, fun x t z _ => ?_⟩
    · filter_upwards [large_unit unit, large_unit (l m), large_proper c] with x a b t
      simp [Bop.len, ← eq _ t.1 t.2, Bop.lattice_mul_unit a, b, len_ball_ball]
    obtain ⟨-, -, _, -, int'⟩ := Y.mem_units.1 unit
    have d : Deep 0 (limFun V q (Y.pt x)) := by simpa using bd.choose_spec x (tidy_points t _)
    exact (Bop.deep_iff.1 (Bop.deep_zero_iff.2 (int _ t.proper (t.avoids _)))).antisymm ((Limit.lattice_eq_ball d ((sub_nonneg.1 (cost_potential_mem_Icc zero_le_one _).1).antisymm
      (by simpa [lenIn, inf_eq_left.2 (Bop.deep_iff.1 d), Bop.len] using z))).ge.trans (eq _ t.proper (t.avoids _) ▸ Bop.lattice_mul_le _ (int' _ t.proper (t.avoids _))))
  choose W f u sup zero unit using H
  obtain ⟨e, l⟩ := countable_iff_exists_subset_range.1 c
  suffices ∃ N : ℕ, ∀ᶠ i in 𝒰, ∀ z ∈ A i, ∃ k < N, M + 1 ≤ N * f (e k) i z by
    obtain ⟨N, h⟩ := this
    obtain ⟨W, s⟩ : ∃ W, Super Y 𝒜 W (∑ k ∈ .range N, f (e k)) (∑ k ∈ .range N, u (e k)) 0 :=
      N.rec ⟨∅, .zero⟩ fun N ⟨_, h⟩ => ⟨_, by simpa only [Finset.sum_range_succ, add_zero] using h.add (sup (e N))⟩
    refine ⟨_, _, _, (s.const_mul N.cast_nonneg).mono le_rfl (by simp), (eventually_countable_forall.2 (zero <| e ·)).mono (by simp +contextual), ?_⟩
    have : Nonempty (Pt n) := ⟨.torsion _ 0⟩
    refine Weight.eventually_forall <| Y.pt.surjective.forall.2 fun x => Ultrafilter.eventually_imp.2 fun m => ?_
    have t := tidy x m
    obtain ⟨k, l, o⟩ := (𝒰.eventually_exists_mem_iff (finite_lt_nat N)).1 (m.mp (h.mono fun _ h => h _))
    refine ((s.tendsto _ (tidy_points t _)).const_mul _).eventually_const_le ((lt_add_one M).trans_le ((ge_of_tendsto (((sup _).tendsto _ (tidy_points t _)).const_mul _) o).trans ?_))
    rw [Finset.sum_apply]; gcongr; exact Finset.single_le_sum (fun j _ => (sup (e j)).nonneg t) (Finset.mem_range.2 l)
  by_contra k
  have := Stokes.Grows.mk (Unbounded.out (l := 𝒰.1)); have : Nonempty (Pt n) := ⟨.torsion _ 0⟩
  obtain ⟨N, t, k⟩ := Stokes.exists_slow fun N => Ultrafilter.eventually_not.2 (not_exists.1 k N)
  push Not at k
  obtain ⟨x, k⟩ := Y.pt.surjective.exists.1 k.choice
  have m := k.mono fun _ => And.left; have T := tidy x m
  refine Ultrafilter.eventually_not.1 (h x T.proper (T.avoids _) fun p o => unit p x T
    (le_of_tendsto_of_tendsto ((sup p).tendsto _ (tidy_points T _)) ((tendsto_const_div_atTop_nhds_zero_nat (M + 1)).comp t) ?_) o) m
  obtain ⟨j, rfl⟩ := l o
  filter_upwards [k, t.eventually_gt_atTop j] with i k l using (le_div_iff₀' (Nat.cast_pos.2 l.pos)).2 (k.2 j l).le

end Poles
end SteinbergForms.Atom
