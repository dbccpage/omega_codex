import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.Algebra.Polynomial.Bivariate

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter

variable [Datum] {𝕜 : Coef} {t : Cl}

open Polynomial IsUltrametricDist

def Coef.General (𝕜 : Coef) (t : Cl) : Prop := ∀ a ∈ 𝕜, ∀ b ∈ 𝕜, ‖a * t + b‖₊ = ‖a‖₊ ⊔ ‖b‖₊

namespace Coef

theorem exists_far (𝕜 : Coef) : ∃ t, ∀ s ∈ 𝕜, ‖s‖₊ ≤ 1 → ‖t + s‖₊ = 1 := by
  let W := 𝕜.field.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[ℓ] W := 𝕜.finite
  have := FiniteDimensional.proper ℚ_[ℓ] W
  obtain ⟨T, i, f, c⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : W) 1) one_pos
  lift T to Finset W using f
  replace i (s) (m : s ∈ T) : ‖s.1‖₊ ≤ 1 := mem_closedBall_zero_iff.1 (i m)
  replace c (s) (m : s ∈ 𝕜) (l : ‖s‖₊ ≤ 1) : ∃ u ∈ T, ‖s - u.1‖₊ < 1 :=
    let ⟨u, a, b⟩ := mem_iUnion₂.1 (@c ⟨s, m⟩ (mem_closedBall_zero_iff.2 l)); ⟨u, a, mem_ball_iff_norm.1 b⟩
  have n : T.card ≠ 0 := Finset.card_ne_zero.2 ((c 0 (by simp) (by simp)).imp fun _ h => h.1)
  obtain ⟨t, e⟩ := IsAlgClosed.eval_surjective (p := ∏ s ∈ T, (X + C s.1))
    (by rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simpa using n) 1
  replace e : ∏ s ∈ T, ‖t + s.1‖₊ = 1 := by simpa [eval_prod] using congrArg nnnorm e
  have l : ‖t‖₊ ≤ 1 := not_lt.1 fun h => by
    rw [Finset.prod_eq_pow_card (b := ‖t‖₊) fun s m => by
      rw [nnnorm_add_eq_max_of_nnnorm_ne_nnnorm ((i s m).trans_lt h).ne', max_eq_left ((i s m).trans h.le)]] at e
    exact (one_lt_pow₀ h n).ne' e
  rw [Finset.prod_eq_one_iff_of_le_one fun s m => (nnnorm_add_le_max ..).trans (max_le l (i s m))] at e
  refine ⟨t, fun s m l => ?_⟩
  obtain ⟨u, m, l⟩ := c s m l
  rw [← add_add_sub_cancel t s u.1, nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (e u m ▸ l.ne'), e u m, max_eq_left l.le]

theorem exists_general (𝕜 : Coef) : ∃ t, 𝕜.General t := by
  refine 𝕜.exists_far.imp fun t h a m b n => ?_
  obtain rfl | p := eq_or_ne a 0
  · simp
  have o : ‖t‖₊ = 1 := by simpa using h 0
  have e : ‖t + b / a‖₊ = 1 ⊔ ‖b / a‖₊ := by
    obtain l | l := le_or_gt ‖b / a‖₊ 1
    · rw [h _ (div_mem n m) l, max_eq_left l]
    · rw [nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (o ▸ l.ne), o]
  rw [← mul_div_cancel₀ b p, ← mul_add, nnnorm_mul, nnnorm_mul, e, mul_max, mul_one]

theorem General.nnnorm (h : 𝕜.General t) : ‖t‖₊ = 1 := by simpa using h 1 (by simp) 0 (by simp)

theorem eventually_coeff_le (p : Cl[X]) (r : Cl) : ∀ᶠ 𝕜 : Coef in atTop, ∀ t, 𝕜.General t → ∀ i, ‖p.coeff i‖₊ * ‖r‖₊ ^ i ≤ ‖p.eval (r * t)‖₊ := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => exact .of_forall fun _ _ _ i => by cases i <;> simp
  | cons a s h =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    generalize C p.leadingCoeff * _ = q at h
    filter_upwards [h, eventually_mem r, eventually_mem (-a)] with 𝕜 h m n t g i
    rw [eval_mul, eval_sub, eval_X, eval_C, nnnorm_mul, sub_eq_add_neg (r * t), g r m _ n, nnnorm_neg]
    obtain _ | i := i
    · grw [← h t g 0, ← le_max_right]; simp
    · grw [coeff_X_sub_C_mul, sub_eq_add_neg, nnnorm_add_le_max, max_mul, max_mul]
      exact max_le_max (by grw [← h t g i, pow_succ', mul_left_comm]) (by grw [← h t g (i + 1), nnnorm_neg, nnnorm_mul, mul_assoc])

end Coef

theorem exists_eval_le_term (p : Cl[X]) (x : Cl) : ∃ i, ‖p.eval x‖₊ ≤ ‖p.coeff i‖₊ * ‖x‖₊ ^ i := by
  obtain ⟨i, -, h⟩ := exists_norm_finsetSum_le (.range (p.natDegree + 1)) fun i => p.coeff i * x ^ i
  exact ⟨i, by rw [eval_eq_sum_range, ← nnnorm_pow, ← nnnorm_mul]; exact h⟩

theorem exists_evalEval_le_term (p : Cl[X][X]) (x y : Cl) : ∃ i j, ‖p.evalEval x y‖₊ ≤ ‖(p.coeff j).coeff i‖₊ * ‖x‖₊ ^ i * ‖y‖₊ ^ j := by
  obtain ⟨j, h⟩ := exists_eval_le_term (p.map (evalRingHom x)) y
  obtain ⟨i, k⟩ := exists_eval_le_term (p.coeff j) x
  exact ⟨i, j, by grw [← map_evalRingHom_eval, h, ← k, coeff_map, coe_evalRingHom]⟩

theorem exists_general_pair (p : Cl[X][X]) (r s : Cl) : ∃ x y : Cl, ‖x‖₊ = ‖r‖₊ ∧ ‖y‖₊ = ‖s‖₊ ∧
    (∀ (a : Fin 3 → ℚ_[ℓ]) (i), ‖a i‖₊ * ‖![x, y, 1] i‖₊ ≤ ‖∑ i, a i • ![x, y, 1] i‖₊) ∧
    ∀ i j, ‖(p.coeff j).coeff i‖₊ * ‖r‖₊ ^ i * ‖s‖₊ ^ j ≤ ‖p.evalEval x y‖₊ := by
  obtain ⟨𝕜, m, h⟩ := ((Coef.eventually_mem r).and (p.support.eventually_all.2 fun j _ => Coef.eventually_coeff_le (p.coeff j) r)).exists
  obtain ⟨t, g⟩ := 𝕜.exists_general
  obtain ⟨𝕜', ⟨n, o⟩, k⟩ := (((Coef.eventually_mem s).and (Coef.eventually_mem (r * t))).and
    (Coef.eventually_coeff_le (p.map (evalRingHom (r * t))) s)).exists
  obtain ⟨u, g'⟩ := 𝕜'.exists_general
  refine ⟨r * t, s * u, by simp [g.nnnorm], by simp [g'.nnnorm], fun a i => ?_, fun i j => ?_⟩
  · rw [show ∑ i, a i • ![r * t, s * u, 1] i = (a 1 • s) * u + (a 0 • (r * t) + algebraMap _ _ (a 2)) by
      simp [Fin.sum_univ_three, Algebra.smul_def]; ring,
      g' _ (𝕜'.field.smul_mem n) _ (add_mem (𝕜'.field.smul_mem o) (by simp)), ← smul_mul_assoc (a 0), g _ (𝕜.field.smul_mem m) _ (by simp)]
    fin_cases i <;> simp [nnnorm_smul, g.nnnorm, g'.nnnorm]
  · by_cases e : p.coeff j = 0
    · simp [e]
    · grw [← map_evalRingHom_eval, ← k u g' j, h j (by simpa) t g i, coeff_map, coe_evalRingHom]

end SteinbergRankThree.Half
