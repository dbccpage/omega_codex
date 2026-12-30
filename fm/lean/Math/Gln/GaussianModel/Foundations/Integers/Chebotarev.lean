import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.LargeExtensions.Defs
import Gln.GaussianModel.Foundations.Zeros.Defs

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Set Metric

class HasFrobenius : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ (p₀ : ℕ) (Fr : ℕ → Z),
    (∀ p, Z.pos (Fr p) = Real.log p) ∧ (∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) ∧ Zeros.EulerProducts p₀ Fr

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow}

theorem Cover.dense_periods [HasFrobenius] (N : Cover Θ Z) (lie : Z.Lie) {Q : Z → Prop}
    (h : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → Q u) (z : Z) {r : ℝ} (r0 : 0 < r) :
    ∀ᶠ t in atTop, ∃ u w, Q u ∧ IsConj z w ∧ dist (u * Z.real (-t)) w < r := by
  obtain ⟨p₀, Fr, pos, conj, -, cheb⟩ := HasFrobenius.out N lie
  have bad : HoldsForMostPlaces Θ.primes fun x => ∃ u, Q u ∧ IsConj (Fr x.1) u := most_iff.2 <| by
    filter_upwards [h, most_le_likely conj] with x h ⟨u, m, c⟩
    exact ⟨u, h u m (by obtain ⟨w, rfl⟩ := isConj_iff.1 c; simp [pos]), c⟩
  let f (y : Z) := max 0 (r - infDist y (conjugatesOf z))
  have ne : (conjugatesOf z).Nonempty := ⟨z, IsConj.refl z⟩
  have near {y} (h : f y ≠ 0) : ∃ w, IsConj z w ∧ dist y w < r := (infDist_lt_iff ne).1 (by simpa [f] using h)
  have slab {y} (h : f y ≠ 0) : |Z.pos y - Z.pos z| < r := by
    obtain ⟨_, c, l⟩ := near h
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    simpa using (Z.abs_pos_sub_le ..).trans_lt l
  have c : Continuous f := by fun_prop
  have s : HasCompactSupport f := .of_support_subset_isCompact (Z.isCompact_preimage_pos (isCompact_closedBall _ _)) fun _ h => (slab h).le
  have move {w} (c : IsConj z w) x : IsConj z (x * w * x⁻¹) := c.trans (isConj_iff.2 ⟨x, rfl⟩)
  have le x y : infDist (x * y) (conjugatesOf z) ≤ infDist (y * x) (conjugatesOf z) := (le_infDist ne).2 fun w m =>
    (infDist_le_dist_of_mem (s := conjugatesOf z) (move m x)).trans_eq (by rw [← dist_mul_right _ _ x]; simp [mul_assoc])
  have mass : 0 < ∫ y, f y := c.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun _ => le_max_left ..) (x := z)
    (by simpa [f, infDist_zero_of_mem (show z ∈ conjugatesOf z from .refl z)])
  have small := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (bad (2 * r))).comp (tendsto_atTop_add_const_right _ (Z.pos z - r) tendsto_id)).mul_const r
  filter_upwards [small.eventually_lt (cheb f c s fun x y => by simp only [f, (le x y).antisymm (le y x)]) (by simpa)] with t l
  contrapose! l
  rw [tsum_eq_sum (s := primesIn (2 * r) (t + (Z.pos z - r))) fun p m => mul_eq_zero_of_right _ (by_contra fun h => m (by
    have := slab h; simp [pos, abs_lt] at this ⊢; constructor <;> linarith))]
  simp only [Function.comp, id, window_apply]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness), Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : f (Fr p * Z.real (-t)) = 0
  · rw [h, mul_zero]; positivity
  obtain ⟨w, c, d⟩ := near h
  have n u (q : Q u) : ¬IsConj (Fr p) u := fun k => by
    obtain ⟨x, rfl⟩ := isConj_iff.1 k
    refine (l _ _ q (move c x)).not_gt ?_
    rwa [mul_assoc _ x⁻¹, ← Z.real_comm _ x⁻¹, ← mul_assoc, dist_mul_right, mul_assoc, dist_mul_left]
  simp only [mem_ofPred_eq, eq_true n, not_false_eq_true, ofPred_true, measure_univ, mul_one, ENNReal.toReal_ofReal (weight_pos p).le]
  exact mul_le_mul_of_nonneg_left (max_le r0.le (sub_le_self _ infDist_nonneg)) (weight_pos p).le

theorem eq_top_of_isConj {G : Type} [Group G] [Finite G] {H : Subgroup G} (h : ∀ g, ∃ k ∈ H, IsConj k g) : H = ⊤ := by
  have s : Function.Surjective fun x : (G ⧸ H) × H => x.1.out * x.2 * x.1.out⁻¹ := fun g => by
    obtain ⟨k, m, c⟩ := h g
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul H w
    exact ⟨(w, j⁻¹ * ⟨k, m⟩ * j), by simp [e, mul_assoc]⟩
  have i := (s.bijective_of_nat_card_le (by rw [Nat.card_prod, ← H.card_eq_card_quotient_mul_card_subgroup])).1
  exact QuotientGroup.subgroup_eq_top_of_subsingleton H ⟨fun a b => congrArg Prod.fst (@i (a, 1) (b, 1) (by simp))⟩

end GaussianFoundations.Integers
