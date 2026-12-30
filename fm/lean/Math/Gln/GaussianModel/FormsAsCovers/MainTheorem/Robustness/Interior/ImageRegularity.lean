import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NearbySubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Ranks (koszulHomologyLength₃)
open Tests.Filtration

variable {P ι : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {η x a ε ε' w k : ℝ} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {B B' D p β : ∀ i, Deg (C i).H}
  {R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}

theorem Cover.operator_act {C : Cover X} {R s a b a' b' t t'} {f : (C.Γ.mod R).obj b → (C.Γ.mod R).obj b'} (e : ∀ ξ ξ', C.ρ s ξ.1 = ξ'.1 → f (Sub.cls b ξ) = Sub.cls b' ξ')
    (m : t ∈ C.Y.all.deg C.H (b - a)) (n : t' ∈ C.Y.all.deg C.H (b' - a')) {ξ ξ'} (k : C.ρ s (C.φ t ξ.1) = C.φ t' ξ'.1) :
    f ((C.Γ.mod R).act a b t (Sub.cls a ξ)) = (C.Γ.mod R).act a' b' t' (Sub.cls a' ξ') := by
  rw [Sub.act_cls m, Sub.act_cls n]; exact e _ _ k

def room (d j : ℕ) : ℕ := (d + 2) * ((d + 1) * j + 2) + 4 * ((d + 1) * j) + d + 3

namespace IsImage
variable (h : IsImage 𝒰 C K η a x ε β R)
  (base : ∀ B : ∀ i, Deg (C i).H, (∀ᶠ i in 𝒰, (C i).InNefDegreeRange 2⁻¹ (K - (d + 2)) (B i)) → ∀ᶠ i in 𝒰, koszulHomologyLength₃ (C i).ample.axes ((C i).Γ.sp (R i)) (B i) ≤ ε')
include h base

theorem eventually_koszulDefect_le_of_based (big : (d + 2 : ℝ) ≤ K) (b : Based 𝒰 C x 2⁻¹ (K - (d + 2)) B D) : ∀ᶠ i in 𝒰, koszulHomologyLength₃ (C i).ample.axes ((C i).Γ.sp (R i)) (D i) ≤ ε' + 2 ^ (d + 1) * ((d + 2) * (8 * ε)) := by
  have pair {D} (b : Based 𝒰 C x 2⁻¹ (K - (d + 2)) B D) := (Finset.range (d + 2)).eventually_all.2 fun n l =>
    have l : (n : ℝ) ≤ d + 1 := mod_cast Finset.mem_range_succ_iff.1 l; h.pair (b.step .polar n).mono
  filter_upwards [base B b.1, h.tight, pair b, pair (.self b.1 (by simp) (sub_nonneg.2 big))] with i base tight p q
  obtain ⟨N, u, v, k⟩ := tight.exists_maps (A := shift (C i).Γ (D i)) (A' := shift (C i).Γ (B i)) (fun _ => (C i).finite _) (fun _ => (C i).finite _) (shift (R i) (D i)) (shift (R i) (B i))
  have s := Finset.sum_le_card_nsmul (.range (d + 2)) _ _ fun n l => k (D := 0 + n • (C i).ample.axes.h) (p n l).1
    (by simpa [add_comm] using (p n l).2.2) (by simpa [add_comm] using (q n l).2.2)
  simp only [Finset.sum_add_distrib, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at s
  have e g : koszulHomologyLength₃ (C i).ample.axes ((shift (C i).Γ g).sp (shift (R i) g)) 0 = koszulHomologyLength₃ (C i).ample.axes ((C i).Γ.sp (R i)) g := by
    rw [Ranks.koszulHomologyLength_eq_of_iso (nonempty_shift (C i).finite ..).some, koszulHomologyLength_twist, zero_add]
  linarith [abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (C i).ample.axes) (c := 0) u), abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (C i).ample.axes) (c := 0) v), e (D i), e (B i),
    mul_le_mul_of_nonneg_left s (pow_nonneg zero_le_two (d + 1))]

set_option maxHeartbeats 1000000 in
theorem irregularity_nearby_polarisation_le {j : ℕ} (am : ∀ i, IsAmple (C i).A (p i)) (near : Based 𝒰 C x 0 j B' p) (b : Based 𝒰 C x 2⁻¹ k B D) (k0 : 0 ≤ k) (large : k + room d j ≤ K) (ε0 : 0 ≤ ε)
    (pos : 0 ≤ ε') : ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).Γ.sp (R i)) (D i) ≤ flawCostConstant d ((d + 1) * j) * (ε' + 2 ^ (d + 1) * ((d + 2) * (8 * ε)) + 2 * ε) := by
  unfold room at large
  generalize eq : (d + 1) * j = m at large ⊢
  replace eq : (m : ℝ) = (d + 1) * j := mod_cast eq.symm
  push_cast at large
  have x0 := h.nonneg; have m0 := m.cast_nonneg (α := ℝ); have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨θ, ⟨θ0, θ1⟩, late⟩ := (Eventually.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 4⁻¹ by simp)) h.late).exists
  have rest : Based 𝒰 C x 0 m (fun i => (d + 1 : ℝ) • ((j : ℝ) • (C i).p - B' i)) _ := .self (near.1.mono fun i w =>
    (Cover.InNefDegreeRange.smul (w := 0) (k := j) ⟨by simpa using w.2, by simpa using w.nef⟩ (by positivity)).mono)
  have edge : Based 𝒰 C x 0 m 0 fun i => (m * x) • (C i).e := based_of_slight (.of_forall fun i => (((C i).mem_interval_p.smul le_rfl).mono).congr (by simp))
    (.of_forall fun i => (C i).A.nef.smul_mem (by positivity) (C i).e_nef) m0 le_rfl <| (h.edge.smul (x := 2 * (m * x)) (by positivity)).mono <| .of_forall fun i y => by
      change |m * x * (C i).e.1 y - 0| - m * (x * (C i).e.1 y) ≤ max (2 * (m * x) * -(C i).e.1 y) 0
      rw [abs_eq_max_neg, ← max_sub_sub_right, max_comm]; apply max_le_max <;> linarith
  let t i := (d + 1 : ℝ) • ((j : ℝ) • (C i).p - B' i) + (m * x) • (C i).e + θ • (C i).q + (d + 1) • p i
  have low := (rest.add edge).add (.self (w := 0) (k := 1) (.of_forall fun i => ((C i).mem_interval_q.smul θ0.le).mono))
  have far : Based 𝒰 C x 0 (3 * m + 1) (fun i => m • (C i).p + θ • (C i).q) t := by
    convert (low.step near (d + 1)).mono (w' := 0) (k' := 3 * m + 1) (by simp) (by push_cast; linarith) using 1
    exact funext fun i => by dsimp; linear_combination (norm := module) eq • (C i).p
  have grid := (finite_Iic ((d + 2) * (m + 2))).eventually_all.2 fun n a => (finite_Iic (d + 1)).eventually_all.2 fun l c =>
    have a : (n : ℝ) ≤ (d + 2) * (m + 2) := mod_cast a
    have c : (l * j : ℝ) ≤ m := eq ▸ mul_le_mul_of_nonneg_right (mod_cast c) j.cast_nonneg
    have b := (b.step .polar n).step near l
    (h.eventually_koszulDefect_le_of_based base (by linarith [n.cast_nonneg (α := ℝ)]) b.mono).and ((h.pair (b.step .polar m).mono).and ((h.pair (b.add far).mono).and b.2))
  have eff := ((near.slight h.edge j.cast_nonneg x0).smul (x := d + 1) (by positivity)).sup h.edge θ θ0
  filter_upwards [grid, late, eff, h.tight, far.2, low.2, h.based.2] with i grid late eff tight nef low convex
  replace late := late _ (posPart_nonneg _) (le_sup_right.trans (le_posPart _)) eff
  obtain ⟨s, unit, broad⟩ := eff (C i).Y
  have wide : (C i).Y.IsBroad ((t i).1 - m • (C i).p.1) s := broad.mono <| (sub_le_sub_left (le_sup_left.trans (le_posPart _)) _).trans fun y => by
    simp [t, eq]; linarith [mul_le_mul_of_nonneg_left (neg_abs_le ((p i).1 y - (B' i).1 y)) (add_nonneg d0 zero_le_one)]
  have op {n l} (a : n ≤ (d + 2) * (m + 2)) (c : l ≤ d + 1) := tight.exists_operator (D := D i + n • (C i).p + l • p i + m • (C i).p) (D' := D i + n • (C i).p + l • p i + t i)
    late h.mem (by positivity) (by linarith [h.small]) unit (late.top.broad broad) convex (h.row i) (grid n a l c).2.1.1 (grid n a l c).2.1.2
    (by simpa only [Pi.add_apply, Pi.smul_apply, add_assoc] using (grid n a l c).2.2.1.2) (by simpa using wide)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), koszulHomologyLength_eq_sum_homology, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, flawCostConstant_def]
  refine (Finset.sum_le_card_nsmul _ _ ((d + 2) ^ m * (axesCostRecursionConstant d m (d + 2) * ENNReal.ofReal (ε' + 2 ^ (d + 1) * ((d + 2) * (8 * ε)) + 2 * ε)) : ℝ≥0∞) fun o le => ?_).trans_eq
    (by simp [mul_assoc])
  replace le : o + 1 ≤ d + 2 := Finset.mem_range.1 le
  have more := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (a := 2 * ε) (b := ε' + 2 ^ (d + 1) * ((d + 2) * (8 * ε))) (by positivity))
  grw [← axesCostRecursionConstant_mono d m le, homology_subquotient_eq_mod (C i).finite]
  refine homol_le (𝔸 := (C i).ample.axes) (fun n q l a c => (homology_subquotient_eq_mod (C i).finite ..).ge.trans ((homology_le_koszulDefect q).trans (ENNReal.ofReal_le_ofReal
    (le_add_of_le_of_nonneg (grid n (a.trans (by gcongr)) l (show l ≤ _ by omega)).1 (by positivity))))) fun n a l c => ?_
  grw [le] at a
  obtain ⟨f, e, ker, -⟩ := op a (show l ≤ _ by omega)
  refine reached_le f (fun w mem => ?_) ((Frame.gauge_eq ..).trans_le (ker.trans more)) fun _ => ?_
  · have sec : s * (C i).Y.all.value w ∈ (C i).Y.all.sec (t i) := one_mul (s * _) ▸
      (wide.mul (.of_mem (nsmul_mem (C i).ample.nef m) (value_mem mem))).mem nef (by simp) ((C i).Y.all.one le_rfl)
    exact ⟨_, mem_span (A := (C i).A) (am i).nef (by simpa [t] using low) (of_mem (t i) (s * (C i).Y.all.value w)), (Sub.cls_surjective _).forall.2 fun ξ =>
      Cover.operator_act e (by simpa using mem) (by simpa using of_mem (t i) _) (by simp [(C i).eq, value_of sec])⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < l by omega)
  obtain ⟨u, e', -, coker⟩ := op a (show l ≤ _ by omega)
  refine ⟨_, _, by simp only [IsAmple.axes_h]; module, by rw [IsAmple.axes_h]; module, u, (Frame.gauge_eq ..).trans_le (coker.trans more), fun z => (Sub.cls_surjective _).forall.2 fun ξ => ?_⟩
  have g := (grid n a l (show l ≤ _ by omega)).2
  rw [e' ξ ⟨_, (C i).keeps (D := D i + n • (C i).p + l • p i + m • (C i).p) (D' := D i + n • (C i).p + l • p i + t i) g.1.2.1 g.2.1.2.1 (s := s) (by simpa using wide) ξ.2⟩ rfl]
  refine Cover.operator_act e ?_ ?_ ?_
  iterate 2 convert (am i).axes.mem z using 2; simp only [IsAmple.axes_h]; module
  rw [(C i).eq, ← Module.End.mul_apply, ← map_mul, Subring.mem_center_iff.1 (Frame.value_central ((am i).axes.central z)), map_mul]; rfl

end IsImage
end FormsAsCovers.Summit.Robustness.Inner
