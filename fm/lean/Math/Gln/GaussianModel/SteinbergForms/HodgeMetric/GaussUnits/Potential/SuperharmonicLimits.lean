import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.GaussBall
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.UnitsLargeSets
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingsTheorem

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Filling.Cells (apart)
open scoped MatrixGroups NNReal
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b) {a : Bop K} {θ Θ : ℝ}

theorem cost_potential_mem_Icc (p : 0 ≤ θ) (a : Bop K) : cost θ a ∈ Icc 0 θ := by simpa [cost, and_comm] using Filling.Ergodic.lenIn_mem a p

theorem lenIn_zero (p : 0 ≤ θ) (a : Bop K) : lenIn 0 θ a = a.len θ - a.len 0 := by simp [Limit.lenIn_eq_max, a.len_depth_mono p]

theorem cost_parameter_antitone_bound (p : 0 ≤ θ) (l : θ ≤ Θ) (a : Bop K) : θ * cost Θ a ≤ Θ * cost θ a := by
  rw [cost, cost, lenIn_zero p, lenIn_zero (p.trans l)]
  linarith [mul_le_mul_of_nonneg_left (a.len_sub_len_mem l).1 p, mul_le_mul_of_nonneg_left (a.len_sub_len_mem p).2 (sub_nonneg.2 l)]

theorem corank_le (p : 0 ≤ θ) (a : Bop K) : θ * (1 - a.rank) ≤ cost θ a := by
  grw [cost, lenIn_zero p, (a.len_sub_len_mem p).2, sub_zero, a.count_le_rank, mul_one_sub]

theorem cost_tendsto_potential_div (d : Deep 0 a) : Tendsto (fun θ => cost θ a / θ) atTop (𝓝 (1 - a.rank)) := by
  have := (Stokes.tendsto_len_atTop (Bop.deep_iff.1 d)).const_sub 1
  rw [Bop.span_lattice] at this
  exact this.congr' ((eventually_ne_atTop 0).mono fun θ o => by simp [cost, lenIn, inf_eq_left.2 (Bop.deep_iff.1 d), sub_div, o])

structure HasGaussianSequences (A : I → Set (Pt n)) : Prop where
  entry : ∃ R < 1, ∀ᶠ i in 𝒰, ∀ z ∈ A i, ‖z.entry‖ ≤ R
  gaussian (z : I → Pt n) : (∀ᶠ i in 𝒰, z i ∈ A i) → Gaussian Y z

structure IsTest (𝒜 : Set (Set (Pt n))) (f : ℝ → I → G × Pt n → ℝ) (v : ℝ → Y.Pt → ℝ) : Prop where
  mem : ∃ B, ∀ θ ≥ 0, ∀ i x, f θ i x ∈ Icc 0 (B * θ)
  anti {θ Θ : ℝ} (i x) : 0 ≤ θ → θ ≤ Θ → θ * f Θ i x ≤ Θ * f θ i x
  tendsto (θ : ℝ) {x : Y.Pt} : Tidy Y x → Tendsto (fun i => f θ i (Y.pt x i)) 𝒰 (𝓝 (v θ x))
  sub {A C} (H) : HasGaussianSequences Y A → IsCompact C → ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ U ∈ 𝒜, Leaf.Affinoid U → U ⊆ A i → ∀ g ∈ C, ∀ w ∈ Schwarz.logs U,
    (∀ z ∈ U, w z ∈ Icc 0 H) → NearSub U ε fun z => -f (w z) i (g, z)

def IsTestFunctionOnLargeSet (𝒜 : Set (Set (Pt n))) (v : ℝ → Y.Pt → ℝ) : Prop := ∃ f u, IsTest Y 𝒜 f u ∧ ∀ᶠ x in Y.large, Tidy Y x → ∀ θ ≥ 0, u θ x = v θ x

structure Charts (𝒜 : Set (Set (Pt n))) : Prop where
  mem (B) : Leaf.Bounded B → 𝒜 ∈ fine B
  lengths : ∀ D, ∀ a ∈ Y.regular D, Y.Integral D (limFun V a ∘ Y.pt) → ∃ p ∈ Y.units, ∃ q ∈ Y.regular D, (∃ W, HasLengths Y 𝒜 W q) ∧
    ∀ x, Proper 𝒰 Y.disc (Y.pt x) → Avoids 𝒰 .univ (Y.pt x) →
      limFun V a (Y.pt x) * limFun V p (Y.pt x) = limFun V q (Y.pt x) ∧ ‖limFun V q (Y.pt x)‖ ≤ (ℓ : ℝ) ^ Y.weight x D

variable {Y} {𝒜 : Set (Set (Pt n))} {f f' : ℝ → I → G × Pt n → ℝ} {v v' : ℝ → Y.Pt → ℝ} {c : ℝ}

theorem Potentials.exists_charts (h : Potentials Y) : ∃ 𝒜, Charts Y 𝒜 := h.lengths.imp fun _ h => ⟨h.1, h.2⟩

namespace IsTest
protected theorem zero : IsTest Y 𝒜 0 0 := ⟨⟨0, by simp⟩, by simp, by simp, fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ => (NearSub.const (-0)).mono⟩

protected theorem add (h : IsTest Y 𝒜 f v) (k : IsTest Y 𝒜 f' v') : IsTest Y 𝒜 (f + f') (v + v') where
  mem := let ⟨B, h⟩ := h.mem; let ⟨C, k⟩ := k.mem
    ⟨B + C, fun θ p i x => ⟨add_nonneg (h θ p i x).1 (k θ p i x).1, add_mul B C θ ▸ add_le_add (h θ p i x).2 (k θ p i x).2⟩⟩
  anti i x p l := by simpa [mul_add] using add_le_add (h.anti i x p l) (k.anti i x p l)
  tendsto θ _ t := (h.tendsto θ t).add (k.tendsto θ t)
  sub H a c ε p := by
    filter_upwards [h.sub H a c _ (half_pos p), k.sub H a c _ (half_pos p)] with i h k U m a l g c w o b
    exact ((h U m a l g c w o b).add (k U m a l g c w o b)).near (c := 0) (by simp [add_comm])

theorem const_mul (h : IsTest Y 𝒜 f v) (o : 0 ≤ c) : IsTest Y 𝒜 (c * f · · ·) (c * v · ·) where
  mem := let ⟨B, h⟩ := h.mem; ⟨c * B, fun θ p i x => ⟨mul_nonneg o (h θ p i x).1, by grw [(h θ p i x).2, mul_assoc]⟩⟩
  anti i x p l := by linear_combination c * h.anti i x p l
  tendsto θ _ t := (h.tendsto θ t).const_mul c
  sub H a k ε p := let ⟨_, p, e⟩ := exists_pos_mul_lt p c
    (h.sub H a k _ p).mono fun i h U m a l g k w x b => by simpa using ((h U m a l g k w x b).const_mul o).mono e.le

theorem scale (h : IsTest Y 𝒜 f v) (o : 0 < c) : IsTest Y 𝒜 (f <| c * ·) (v <| c * ·) where
  mem := let ⟨B, h⟩ := h.mem; ⟨B * c, fun θ p => mul_assoc B c θ ▸ h _ (by positivity)⟩
  anti i x p l := by simpa [mul_assoc, o] using h.anti i x (mul_nonneg o.le p) (mul_le_mul_of_nonneg_left l o.le)
  tendsto _ := h.tendsto _
  sub H a k ε p := (h.sub (c * H) a k ε p).mono fun i h U m a l g k w x b => h U m a l g k _ (Submodule.smul_mem _ c x) (by simpa [o] using b)

theorem sum {α : Type*} {f : α → _} {v : α → _} (s : Finset α) (h : ∀ j ∈ s, IsTest Y 𝒜 (f j) (v j)) : IsTest Y 𝒜 (∑ j ∈ s, f j) (∑ j ∈ s, v j) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons j s _ I => rw [Finset.forall_mem_cons] at h; simpa using h.1.add (I h.2)

theorem nonneg (h : IsTest Y 𝒜 f v) (p : 0 ≤ θ) (i x) : 0 ≤ f θ i x := (h.mem.choose_spec θ p i x).1
theorem at_zero (h : IsTest Y 𝒜 f v) (i x) : f 0 i x = 0 := by simpa only [mul_zero, Icc_self, mem_singleton_iff] using h.mem.choose_spec 0 le_rfl i x
end IsTest

namespace IsTestFunctionOnLargeSet
protected theorem zero : IsTestFunctionOnLargeSet Y 𝒜 0 := ⟨_, _, .zero, by simp⟩
protected theorem add : IsTestFunctionOnLargeSet Y 𝒜 v → IsTestFunctionOnLargeSet Y 𝒜 v' → IsTestFunctionOnLargeSet Y 𝒜 (v + v')
  | ⟨_, _, h, a⟩, ⟨_, _, k, b⟩ => ⟨_, _, h.add k, by filter_upwards [a, b] with x a b t θ p using congrArg₂ _ (a t θ p) (b t θ p)⟩
theorem const_mul (o : 0 ≤ c) : IsTestFunctionOnLargeSet Y 𝒜 v → IsTestFunctionOnLargeSet Y 𝒜 (c * v · ·) | ⟨_, _, h, a⟩ => ⟨_, _, h.const_mul o, a.mono fun _ a t θ p => congrArg _ (a t θ p)⟩
theorem scale (o : 0 < c) : IsTestFunctionOnLargeSet Y 𝒜 v → IsTestFunctionOnLargeSet Y 𝒜 (v <| c * ·) | ⟨_, _, h, a⟩ => ⟨_, _, h.scale o, a.mono fun _ a t _ p => a t _ (mul_nonneg o.le p)⟩
end IsTestFunctionOnLargeSet

theorem large_proper {W} (c : W.Countable) : ∀ᶠ x in Y.large, Proper 𝒰 Y.disc (Y.pt x) ∧ Avoids 𝒰 W (Y.pt x) :=
  Y.mem_large.2 ⟨W, ∅, c, by simp, by simp, fun _ a b _ => ⟨a, b⟩⟩

theorem large_unit {p} (h : p ∈ Y.units) : ∀ᶠ x in Y.large, (limFun V p (Y.pt x)).lattice = ball 0 := Y.mem_large.2 ⟨∅, {p}, by simp [h]⟩

variable [IsScaled V] (S : Y.Stationary)
include S

theorem isTest_lengthDefect_for_cost {D q W} (reg : q ∈ Y.regular D) (h : HasLengths Y 𝒜 W q) (int : ∀ x, Tidy Y x → Deep 0 (limFun V q (Y.pt x))) :
    IsTest Y 𝒜 (fun θ i x => cost θ (q i x)) fun θ x => cost θ (limFun V q (Y.pt x)) := by
  obtain ⟨_, -, lim⟩ := S.limited reg
  refine ⟨⟨1, fun θ p _ _ => by simpa using cost_potential_mem_Icc p _⟩, fun _ _ p l => cost_parameter_antitone_bound p l _,
    fun θ _ t => (Limit.tendsto_lenIn V (lim _ t.proper (t.avoids _)) 0 θ).const_sub θ, fun {A C} H calm c ε e => ?_⟩
  have : Nonempty (Pt n) := ⟨.torsion _ 0⟩
  obtain ⟨R, l, entry⟩ := calm.entry
  obtain ⟨d, d0, small⟩ := (W.eventually_all.2 fun l _ => eventually_lt_nhds (Leaf.negPower_pos (Y.gauss.height (.single l 1)))).exists_gt
  have inside := Limit.uniform (𝒰 := 𝒰) (p := fun i (z : Pt n) => z.base ∈ Y.disc i ∧ ∀ l ∈ W, d ≤ l.abs z) fun z m => (calm.gaussian z m).base.and <|
    W.eventually_all.2 fun l k => (NNReal.tendsto_coe.1 (Leaf.Potential.coe_power₂ _ ▸ (calm.gaussian z m).abs l)).eventually_const_le (small l k)
  have low := Limit.uniform (𝒰 := 𝒰) (Y := (C ×ˢ A ·)) (p := fun i x => (q i x).len 0 ≤ ε / 2) fun x m => by
    obtain ⟨x, rfl⟩ := Y.pt.surjective x
    have t : Tidy Y x := ⟨calm.gaussian _ (m.mono fun _ => And.right), C, c, m.mono fun _ => And.left⟩
    exact (tendsto_len_limitBoundedOperator V 0 (lim _ t.proper (t.avoids _))).eventually_le_const ((int x t).len.trans_lt (half_pos e))
  filter_upwards [h R l d d0 (H + 1) _ (half_pos e), entry, inside, low] with i h entry inside low U m aff l g k w logs bd
  obtain ⟨N, o, u, wt, slow, eq⟩ := exists_weight logs
  refine ((h U m aff (fun z m => ⟨entry z (l m), inside z (l m)⟩) g u ⟨N, o, by simpa using (wt 1).1⟩ (((slow.map continuous_abs).lt
    (fun z m => by rw [eq z m, abs_of_nonneg (bd z m).1]; exact (bd z m).2) (lt_add_one H)).mono fun _ => le_of_lt)).add_logs (neg_mem logs)).near (c := ε / 2) fun z m => ?_
  grw [cost, lenIn_zero (bd z m).1, eq z m, ← low (g, z) ⟨k, l m⟩, Pi.neg_apply]
  exact abs_le.2 ⟨by linarith, by linarith [Bop.len_nonneg (q i (g, z)) 0]⟩

namespace Charts
variable (P : Charts Y 𝒜)
include P

omit S [IsScaled V] in
theorem exists_seq {D a} (h : Y.Integral D a) : ∃ q ∈ Y.regular D, (∃ W, HasLengths Y 𝒜 W q) ∧
    (∀ x, Proper 𝒰 Y.disc (Y.pt x) → Avoids 𝒰 .univ (Y.pt x) → ‖limFun V q (Y.pt x)‖ ≤ (ℓ : ℝ) ^ Y.weight x D) ∧
    ∀ᶠ x in Y.large, Avoids 𝒰 .univ (Y.pt x) → (limFun V q (Y.pt x)).lattice = (a x).lattice := by
  obtain ⟨u, unit, r, reg, eq⟩ := Y.fraction h.mem
  replace eq : ∀ᶠ x in Y.large, (limFun V r (Y.pt x)).lattice = (a x).lattice := by filter_upwards [eq, large_unit unit] with x e u using e ▸ Bop.lattice_mul_unit u _
  obtain ⟨p, unit, q, m, w, H⟩ := P.lengths D r reg ⟨Y.regular_mem reg, (h.le.and eq).mono fun _ h => by
    rw [← neg_neg (Y.weight _ D), ← Bop.Deep, Bop.deep_iff] at h ⊢; exact h.2.trans_le h.1⟩
  refine ⟨q, m, w, fun x a b => (H x a b).2, ?_⟩
  filter_upwards [eq, large_unit unit, large_proper countable_empty] with x e u p a
  rw [← (H x p.1 a).1, Bop.lattice_mul_unit u, e]

theorem cost_tested_lengthDefect {a} (m : a ∈ Y.ring) (h : ∀ᶠ y in Y.gauss.mean.ae, ‖a y‖ ≤ 1) : IsTestFunctionOnLargeSet Y 𝒜 fun θ x => cost θ (a x) := by
  obtain ⟨D, m, zero⟩ : ∃ D, a ∈ Y.forms D ∧ Y.gauss.height D = 0 := by
    obtain ⟨D, m⟩ := m
    have wall (k : ℤ) : ∃ l, Y.gauss.height (.single l 1) = k := by
      let l : Wall n := ⟨0, (ℓ : ℚ_[ℓ]) ^ k • Pi.single 0 1, by simp [zpow_ne_zero, Leaf.ell_prime.ne_zero]⟩
      obtain ⟨y, a, b, c⟩ := ((Y.gauss.ae_weight (.single l 1)).and ((Y.gauss.ae_weight (.single (.coord 0 0) 1)).and
        (Y.gauss.ae_le (Y.toric.ord_smul (l := .coord 0 0) (l' := l) rfl rfl)))).exists
      simp only [Frames.List.weight, Forms.weight, Y.gauss_metric, Y.gauss_height] at a b; simp at a b
      exact ⟨l, by simp [← a, c, b, Y.size_zero]⟩
    obtain ⟨l, e⟩ := wall (-SignType.sign (Y.gauss.height D))
    exact ⟨D + |Y.gauss.height D| • .single l 1, Y.forms_mono (by simp) m, by rw [map_add, map_smul, e]; simp⟩
  obtain ⟨q, reg, ⟨W, w⟩, le, eq⟩ := P.exists_seq ⟨m, by
    simpa [Frames.List.weight, Y.gauss_metric] using ((Y.gauss.vanishes_iff_ae (t := 0) m).2 (h.mono fun _ h => Bop.deep_iff.1 (by simpa [zero]))).le⟩
  exact ⟨_, _, isTest_lengthDefect_for_cost S reg w fun x t => by simpa [t.weight, zero] using le x t.proper (t.avoids _),
    eq.mono fun x e t θ _ => by simp only [cost, lenIn, e (t.avoids _)]⟩

theorem isTestFunctionOnLargeSet_of_mem (h : v ∈ integralFormColengthConeCost Y.toFibre) : IsTestFunctionOnLargeSet Y 𝒜 v :=
  Submodule.span_induction (forall_mem_image.2 fun _ h => P.cost_tested_lengthDefect S h.1 h.2) .zero (fun _ _ _ _ => .add) (fun c _ _ h => h.const_mul c.2) h

theorem defect {d} (h : d ∈ defects Y.toFibre) : ∃ v, IsTestFunctionOnLargeSet Y 𝒜 v ∧ ∀ᶠ x in Y.large, Tidy Y x → (∀ θ ≥ 0, θ * d x ≤ v θ x) ∧ Tendsto (fun θ => v θ x / θ) atTop (𝓝 (d x)) := by
  refine Submodule.span_induction (forall_mem_image.2 ?_) ⟨0, .zero, by simp⟩ ?_ ?_ h
  · rintro a ⟨D, m⟩
    obtain ⟨t, h⟩ := Y.gauss.exists_vanishes m
    have deep : ∀ᶠ x in Y.large, Y.gauss.weight x D = Y.gauss.height D → Deep 0 ((Bop.power V.K (Y.gauss.height D - t)).1 * a x) :=
      h.le.mono fun x h e => (Deep.power _).mul (t := t - Y.gauss.height D) (by simpa [Deep, e] using h)
    refine ⟨_, P.cost_tested_lengthDefect S ⟨D, Y.mul_mem' (Y.const_mem (Bop.power V.K (Y.gauss.height D - t)).1) m⟩
      (by simpa using (Y.gauss.ae_weight D).mp (Y.gauss.ae_le deep)), deep.mono fun x d t => ?_⟩
    have e (u : (Bop V.K)ˣ) : (u.1 * a x).rank = (a x).rank := (Bop.rank_mul_le_right ..).antisymm (by simpa using Bop.rank_mul_le_right u⁻¹.1 (u.1 * a x))
    dsimp only; rw [← e]; exact ⟨fun θ p => corank_le p _, cost_tendsto_potential_div (d (by simp [Frames.List.weight, Y.gauss_metric, t.weight]))⟩
  · rintro _ _ - - ⟨_, h, a⟩ ⟨_, k, b⟩
    refine ⟨_, h.add k, ?_⟩
    filter_upwards [a, b] with x a b t using ⟨fun θ p => by simpa [mul_add] using add_le_add ((a t).1 θ p) ((b t).1 θ p), by simpa [add_div] using (a t).2.add (b t).2⟩
  rintro c _ - ⟨_, h, a⟩
  exact ⟨_, h.const_mul c.coe_nonneg, a.mono fun x a t => ⟨fun θ p => (mul_left_comm θ c _).trans_le (by grw [(a t).1 θ p]),
    by simpa only [mul_div_assoc] using! (a t).2.const_mul (c : ℝ)⟩⟩

theorem exists_units {s} (h : s ∈ Y.large) : ∃ (f : ℕ → _) (u : ℕ → _), (∀ k, IsTest Y 𝒜 (f k) (u k) ∧ ∀ᶠ x in Y.large, Tidy Y x → ∀ θ ≥ 0, u k θ x = 0) ∧
    ∀ x, Tidy Y x → ∀ θ > 0, (∀ k, u k θ x ≤ 0) → x ∈ s := by
  obtain ⟨W, U, -, c, l, h⟩ := Y.mem_large.1 h
  have H (p) : ∃ f u, (IsTest Y 𝒜 f u ∧ ∀ᶠ x in Y.large, Tidy Y x → ∀ θ ≥ 0, u θ x = 0) ∧
      ∀ x, Tidy Y x → ∀ θ > 0, u θ x ≤ 0 → p ∈ U → (limFun V p (Y.pt x)).lattice = ball 0 := by
    by_cases m : p ∈ U; swap; · exact ⟨_, _, ⟨.zero, by simp⟩, by simp [m]⟩
    obtain ⟨reg, -, W, c, int⟩ := Y.mem_units.1 (l m)
    obtain ⟨r, unit, q, reg, ⟨_, w⟩, H⟩ := P.lengths 0 p reg ⟨Y.regular_mem reg, (large_proper c).mono fun x h => by simpa using int _ h.1 h.2⟩
    replace H {x} (t : Tidy Y x) := H x t.proper (t.avoids _)
    have d (x) (t : Tidy Y x) : Deep 0 (limFun V q (Y.pt x)) := by simpa using (@H x t).2
    refine ⟨_, _, ⟨isTest_lengthDefect_for_cost S reg w d, ?_⟩, fun x t θ o z _ => ?_⟩
    · filter_upwards [large_unit unit, large_unit (l m)] with x a b t θ o
      simp [cost, lenIn, ← (H t).1, Bop.lattice_mul_unit a, b, len_ball_ball o]
    obtain ⟨-, -, _, -, int'⟩ := Y.mem_units.1 unit
    refine (Bop.deep_iff.1 (Bop.deep_zero_iff.2 (int _ t.proper (t.avoids _)))).antisymm ((Limit.lattice_eq_ball (d x t) ?_).ge.trans
      ((H t).1 ▸ Bop.lattice_mul_le _ (int' _ t.proper (t.avoids _))))
    generalize limFun V q _ = a at z
    refine (sub_eq_zero.1 ((cost_potential_mem_Icc zero_le_one a).1.antisymm' ?_)).symm
    obtain l | l := le_total θ 1
    · exact nonpos_of_mul_nonpos_right ((cost_parameter_antitone_bound o.le l a).trans (by simpa)) o
    have := (a.len_sub_len_mem l).2.trans (mul_le_of_le_one_right (sub_nonneg.2 l) ((a.count_le_rank _).trans a.rank_le_one))
    rw [cost, lenIn_zero o.le] at z; rw [cost, lenIn_zero zero_le_one]; linarith
  choose f u a b using H
  obtain ⟨e, l⟩ := countable_iff_exists_subset_range.1 c
  exact ⟨f ∘ e, u ∘ e, fun _ => a _, fun x t θ o z => h x t.proper (t.avoids _) fun p m => let ⟨k, e⟩ := l m; b p x t θ o (e ▸ z k) m⟩

theorem saturate [Unbounded (𝒰 : Filter I)] {A : I → Set (G × Pt n)} (tidy : ∀ x, (∀ᶠ i in 𝒰, Y.pt x i ∈ A i) → Tidy Y x) (o : 0 < θ)
    (h : ∀ᶠ x in Y.large, ∀ᶠ i in 𝒰, Y.pt x i ∉ A i) (M : ℝ) :
    ∃ f u, IsTest Y 𝒜 f u ∧ (∀ᶠ x in Y.large, Tidy Y x → ∀ θ ≥ 0, u θ x = 0) ∧ ∀ᶠ i in 𝒰, ∀ z ∈ A i, M ≤ f θ i z := by
  obtain ⟨f, u, test, mem⟩ := P.exists_units S h
  suffices ∃ N : ℕ, ∀ᶠ i in 𝒰, ∀ z ∈ A i, M ≤ N * ∑ k ∈ .range N, f k θ i z by
    obtain ⟨N, h⟩ := this
    exact ⟨_, _, (IsTest.sum (.range N) fun k _ => (test k).1).const_mul N.cast_nonneg,
      (eventually_countable_forall.2 (test · |>.2)).mono fun x h t θ p => by simp [h _ t θ p], by simpa using h⟩
  by_contra k
  have := Stokes.Grows.mk (Unbounded.out (l := 𝒰.1)); have : Nonempty (Pt n) := ⟨.torsion _ 0⟩
  obtain ⟨N, t, k⟩ := Stokes.exists_slow fun N => Ultrafilter.eventually_not.2 (not_exists.1 k N)
  push Not at k
  obtain ⟨x, k⟩ := Y.pt.surjective.exists.1 k.choice
  have m := k.mono fun _ => And.left
  refine Ultrafilter.eventually_not.1 (mem x (tidy x m) θ o fun j =>
    le_of_tendsto_of_tendsto ((test j).1.tendsto θ (tidy x m)) ((tendsto_const_div_atTop_nhds_zero_nat M).comp t) ?_) m
  filter_upwards [k, t.eventually_gt_atTop j] with i k l
  refine (le_div_iff₀' (Nat.cast_pos.2 l.pos)).2 (le_trans ?_ k.2.le); gcongr
  exact Finset.single_le_sum (fun j _ => (test j).1.nonneg o.le ..) (Finset.mem_range.2 l)

end Charts
end SteinbergForms.Atom
