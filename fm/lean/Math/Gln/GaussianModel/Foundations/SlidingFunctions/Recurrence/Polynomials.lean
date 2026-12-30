import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open Polynomial Finset Filter Topology
variable {r : ℕ} {ε : ℝ}

def lagrange (r i : ℕ) (y : ℝ) : ℝ := (Lagrange.basis (range r) (Nat.cast : ℕ → ℝ) i).eval y

theorem dvd_lagrange (r s : ℕ) {k : ℕ} (p : k ≠ 0) : (X - C 1) ^ r ∣ X ^ s - ∑ i ∈ range r, monomial (i * k) (lagrange r i (s / k)) := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro d l
  have deg : ((descPochhammer ℝ d).comp (X * C (k : ℝ))).degree < #(range r) := degree_le_natDegree.trans_lt (by
    rw [natDegree_comp, natDegree_mul_C (by simpa)]; simpa)
  have := congrArg (eval (s / k : ℝ)) (Lagrange.eq_interpolate Nat.cast_injective.injOn deg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X, div_mul_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).2 p)] at this
  simp [coeff_X_add_one_pow, Nat.cast_choose_eq_descPochhammer_div, this, sum_div, lagrange, mul_div_assoc', mul_comm]

theorem root_sum_le {I : Type*} (s : Finset I) (f : I → ℝ) : |∑ i ∈ s, f i| ^ (3⁻¹ : ℝ) ≤ ∑ i ∈ s, |f i| ^ (3⁻¹ : ℝ) :=
  le_sum_of_subadditive (fun x : ℝ => |x| ^ (3⁻¹ : ℝ)) (by simp) (fun x y => by
    grw [abs_add_le]; exact Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by simp) (by norm_num)) s f

theorem exists_small (r : ℕ) (e : 0 < ε) : ∃ q : ℝ[X], ∀ K, ∑ m ∈ range K, |(X - 1 - (X - C 1) ^ r * q).coeff m| ^ (3⁻¹ : ℝ) < ε := by
  have : Tendsto (fun y => ∑ i ∈ range r, |lagrange r i y - lagrange r i 0| ^ (3⁻¹ : ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by unfold lagrange; fun_prop (disch := simp)) _ _ (by simp)
  obtain ⟨k, l, p⟩ := (((this.comp tendsto_one_div_atTop_nhds_zero_nat).eventually_lt_const e).and (eventually_ne_atTop 0)).exists
  obtain ⟨q, h⟩ := (dvd_lagrange r 1 p).sub (dvd_lagrange r 0 p)
  have e : X - 1 - (X - C 1) ^ r * q = ∑ i ∈ range r, monomial (i * k) (lagrange r i (1 / k) - lagrange r i 0) := by
    rw [← h]; simp; ring
  refine ⟨q, fun K => lt_of_le_of_lt ?_ l⟩
  simp only [e, finsetSum_coeff, Function.comp]
  grw [sum_le_sum fun m _ => root_sum_le .., sum_comm]
  gcongr with i
  simp only [coeff_monomial, apply_ite (fun x : ℝ => |x| ^ (3⁻¹ : ℝ))]
  simp; split_ifs; exacts [le_rfl, by positivity]

theorem exists_small_near (r : ℕ) (e : 0 < ε) : ∃ K : ℕ, ∃ δ > 0, ∀ χ : ℝ[X], χ.Monic → χ.natDegree = r → (∀ z ∈ χ.aroots ℂ, dist z 1 < δ) →
    ∃ q : ℝ[X], r + q.natDegree + 2 = K ∧ ∑ m ∈ range K, |(X - 1 - χ * q).coeff m| ^ (3⁻¹ : ℝ) < ε := by
  obtain ⟨q, l⟩ := exists_small r e
  have c (s : Finset (Fin r)) (q : ℂ[X]) : ∀ m, Continuous fun z : Fin r → ℂ => ((∏ i ∈ s, (X - C (z i))) * q).coeff m := by
    induction s using Finset.cons_induction generalizing q with
    | empty => simp [continuous_const]
    | cons i s _ h =>
      simp only [prod_cons, mul_assoc, sub_mul, mul_left_comm X, coeff_sub, coeff_C_mul]
      exact fun m => (h _ m).sub ((continuous_apply i).mul (h _ m))
  let f (z : Fin r → ℂ) := ∑ m ∈ range (r + q.natDegree + 2), ‖(X - 1 - (∏ i, (X - C (z i))) * q.map (algebraMap ℝ ℂ)).coeff m‖ ^ (3⁻¹ : ℝ)
  have eq (χ : ℝ[X]) z (h : ∏ i, (X - C (z i)) = χ.map (algebraMap ℝ ℂ)) :
      f z = ∑ m ∈ range (r + q.natDegree + 2), |(X - 1 - χ * q).coeff m| ^ (3⁻¹ : ℝ) := sum_congr rfl fun m _ => by
    rw [h, show X - 1 - χ.map (algebraMap ℝ ℂ) * q.map (algebraMap ℝ ℂ) = (X - 1 - χ * q : ℝ[X]).map (algebraMap ℝ ℂ) by simp, coeff_map, norm_algebraMap']; rfl
  have : Continuous f := by have := c univ (q.map (algebraMap ℝ ℂ)); simp only [f, coeff_sub]; fun_prop (disch := simp)
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff.1 ((this.tendsto 1).eventually_lt_const ((eq _ 1 (by simp)).trans_lt (l _)))
  refine ⟨_, δ, d, fun χ monic deg near => ⟨q, rfl, ?_⟩⟩
  have s := IsAlgClosed.splits (χ.map (algebraMap ℝ ℂ))
  obtain ⟨z, hz⟩ : ∃ z : Fin r → ℂ, χ.aroots ℂ = List.ofFn z := by
    have : (χ.aroots ℂ).toList.length = r := by simp [← s.natDegree_eq_card_roots, deg]
    rw [← this]; exact ⟨List.get _, by rw [List.ofFn_get, Multiset.coe_toList]⟩
  refine (eq χ z ?_).ge.trans_lt (h ((dist_pi_lt_iff d).2 fun i => near _ (by rw [hz]; simp)))
  rw [s.eq_prod_roots_of_monic (monic.map _), ← aroots_def, hz]; simp [List.prod_ofFn]

def rounded (a : ℝ[X]) : ℤ[X] := ∑ m ∈ a.support, monomial m (round (a.coeff m))

@[simp] theorem coeff_rounded (a : ℝ[X]) (m) : (rounded a).coeff m = round (a.coeff m) := by
  simp +contextual [rounded, coeff_monomial]

theorem exists_return (r : ℕ) (e : 0 < ε) : ∃ K : ℕ, ∃ δ > 0, ∀ (Q : ℤ[X]) (ρ : ℝ), Q.Monic → Q.natDegree = r → 0 < ρ → (∀ z ∈ Q.aroots ℂ, dist (z / ρ) 1 < δ) →
    ∃ b B : ℕ → ℝ, ∑ m ∈ range K, |b m| ^ (3⁻¹ : ℝ) < ε ∧ ∀ x : ℝ, ∃ a : ℕ → ℤ, (∀ m, |a m - x * b m / ρ ^ m| ≤ B m) ∧
      Q ∣ monomial 1 (round (x / ρ)) - monomial 0 (round x) - ∑ m ∈ range K, monomial m (a m) := by
  obtain ⟨K, δ, d, h⟩ := exists_small_near r e
  refine ⟨K, δ, d, fun Q ρ monic deg p near => ?_⟩
  let Q' : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have deg' : Q'.natDegree = r := (monic.natDegree_map _).trans deg
  obtain ⟨q, hK, small⟩ := h (Q'.scaleRoots ρ⁻¹) ((monic_scaleRoots_iff _).2 (monic.map _)) (by simpa) fun z m => by
    rw [aroots_def, map_scaleRoots _ _ _ (by simp [Q', (monic.map _).leadingCoeff]), roots_scaleRoots _ (by simp [p.ne']), ← aroots_def, aroots_map] at m
    obtain ⟨z, k, rfl⟩ := Multiset.mem_map.1 m
    simpa [inv_mul_eq_div] using near z k
  let q' := (ρ ^ r)⁻¹ • q.comp (C ρ⁻¹ * X)
  have e m : (X - 1 - Q'.scaleRoots ρ⁻¹ * q).coeff m / ρ ^ m = (monomial 1 ρ⁻¹ - 1 - Q' * q').coeff m := by
    have : (Q'.scaleRoots ρ⁻¹).comp (C ρ⁻¹ * X) = (ρ ^ r)⁻¹ • Q' := Polynomial.funext fun y => by simp [scaleRoots_eval_mul, deg']
    rw [div_eq_mul_inv, ← inv_pow, ← comp_C_mul_X_coeff, sub_comp, mul_comp, this]; simp [q', C_mul_X_eq_monomial]
  refine ⟨_, fun m => 1 + ∑ i ∈ antidiagonal m, |Q'.coeff i.1| * (1 / 2), small, fun x => ?_⟩
  let a := monomial 1 (round (x / ρ)) - monomial 0 (round x) - Q * rounded (x • q')
  refine ⟨a.coeff, fun m => ?_, ?_⟩
  · rw [mul_div_assoc, e, coeff_sub, coeff_sub _ (Q' * q'), mul_sub, Int.cast_sub, sub_sub_sub_comm]
    have r (y : ℝ) : |round y - y| ≤ 1 / 2 := (abs_sub_comm ..).trans_le (abs_sub_round y)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · obtain _ | _ | m := m <;> simp [-monomial_zero_left, coeff_monomial, coeff_one, ← div_eq_mul_inv] <;> grind [r x, r (x / ρ)]
    rw [coeff_mul, coeff_mul, Int.cast_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    grw [← r (x * q'.coeff i.2), ← abs_mul]; simp [Q', mul_sub, mul_left_comm]
  have : (rounded (x • q')).natDegree ≤ q.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun m l => by
    simp [q', coeff_eq_zero_of_natDegree_lt l]
  rw [← a.as_sum_range' K, sub_sub_cancel]; exact dvd_mul_right ..
  unfold a; grw [natDegree_sub_le, natDegree_sub_le, natDegree_mul_le, natDegree_monomial_le, natDegree_monomial_le]; omega

end GaussianFoundations.SlidingFunctions.RecurrentFamily
