import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Binomials.NewtonExpansion
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Binomials
open MvPolynomial Half Thin Matrix

variable [Datum] {ρ : Cl} {d n H : ℕ} (M : Matrix (Fin 3) (Fin 3) Cl) (g : Pol (Pol Cl))

theorem exists_linear_le : ∃ B ≥ (1 : ℝ), ∀ (g : Pol (Pol Cl)) (e ε : Fin 3 →₀ ℕ) (r : ℝ),
    (∀ n : Fin 3 →₀ ℕ, n.degree = e.degree → ‖(g.coeff n).coeff ε‖ ≤ r) → ‖((aeval (linear M) g).coeff e).coeff ε‖ ≤ B ^ e.degree * r := by
  let q (j) : Pol Cl := ∑ l, C (M j l) * X l
  obtain ⟨B, hB⟩ := Finite.exists_le fun j => gauss 1 (q j)
  refine ⟨max 1 B, le_max_left .., fun g e ε r h => ?_⟩
  have r0 := (norm_nonneg _).trans (h e rfl)
  have k (n : Fin 3 →₀ ℕ) : ∏ j, linear M j ^ n j = (∏ j, q j ^ n j).map C := by simp [linear, q]
  rw [aeval_def, eval₂_eq', coeff_sum, coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
  rw [algebraMap_eq, coeff_C_mul, k, coeff_map, mul_comm, coeff_C_mul, norm_mul]
  by_cases c : n.degree = e.degree
  · refine mul_le_mul ?_ (h n c) (norm_nonneg _) (by positivity)
    calc _ ≤ gauss 1 (∏ j, q j ^ n j) := by simpa using le_gauss 1 (∏ j, q j ^ n j) e
      _ ≤ ∏ j, max 1 B ^ n j := (gauss_prod_le ..).trans <| by
        gcongr with j
        exacts [fun _ _ => gauss_nonneg .., (gauss_pow_le ..).trans (pow_le_pow_left₀ (gauss_nonneg ..) (le_max_of_le_right (hB j)) _)]
      _ = _ := by rw [← c, Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
  · have : (∏ j, q j ^ n j).IsHomogeneous (∑ j, 1 * n j) := .prod _ _ _ fun j _ => .pow (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X ..) _
    rw [this.coeff_eq_zero (by simpa [Finsupp.degree_eq_sum n] using Ne.symm c), norm_zero, zero_mul]; positivity

theorem aeval_linear_inv (h : M.det ≠ 0) : aeval (linear M⁻¹) (aeval (linear M) g) = g := by
  have k (N j) : aeval (linear N) (linear M j) = linear (M * N) j := by
    simp only [linear, mul_apply, Fin.sum_univ_three, map_add, _root_.map_mul, aeval_C, aeval_X, algebraMap_eq]; ring
  have : linear 1 = X := funext fun j => by simp [linear, one_apply, apply_ite C]
  simp only [comp_aeval_apply, k, mul_nonsing_inv M h.isUnit, this]; exact aeval_X_left_apply g

theorem shifted_linear (h : ρ ≠ 0) (v : Fin 3 → Pol Cl) :
    shifted v (aeval (linear M) g) = aeval (linear (ρ⁻¹ • M)) (aeval (fun j => C (C ρ) * X j + C (∑ l, C (M j l) * v l)) g) := by
  have k (j) : C (C ρ) * linear (ρ⁻¹ • M) j = linear M j := by
    simp only [linear, Finset.mul_sum, ← mul_assoc, ← C_mul, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel₀ h, one_mul]
  rw [comp_aeval_apply, comp_aeval_apply]; refine congrArg (aeval · g) (_root_.funext fun j => ?_)
  rw [map_add, _root_.map_mul, aeval_C, aeval_C, aeval_X, algebraMap_eq, k]
  simp [linear, mul_add, Finset.sum_add_distrib]

theorem moving_site (z : Fin 3 → Cl) (v : Fin 3 → Fin 3 → Cl) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (j) :
    ∑ k, C (M j k) * ∑ l, a k l • moving z v l = moving (M *ᵥ site z a) (fun k => M *ᵥ site (v k) a) j := by
  simp only [moving, mulVec, dotProduct, site_apply, dot_apply, Fin.sum_univ_three, Algebra.smul_def, MvPolynomial.algebraMap_apply, C_add, C_mul]; ring

def toSeries (ρ : Cl) : Pol (Pol Cl) →+* Series Cl := eval₂Hom (eval₂Hom MvPowerSeries.C fun k => .C ρ * .X (.inr k)) fun j => .X (.inl j)

theorem toSeries_monomial (a b : Fin 3 →₀ ℕ) (c) :
    toSeries ρ (monomial a (monomial b c)) = .C (ρ ^ b.degree * c) * (∏ k, .X (.inr k) ^ b k) * ∏ j, .X (.inl j) ^ a j := by
  simp only [toSeries, eval₂Hom_monomial, Finsupp.prod_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum,
    _root_.map_mul, _root_.map_pow, Finsupp.prod_mul]
  ring

theorem coeff_toSeries (r : Box H × Box n) : (toSeries ρ g).coeff (exps r) = ρ ^ (expo r.2).degree * (g.coeff (expo r.1)).coeff (expo r.2) := by
  induction g using induction_on' with
  | add f g a b => simp [a, b, mul_add]
  | monomial a c =>
    induction c using induction_on' with
    | add f g a b => rw [map_add, map_add, map_add, a, b]; simp [mul_add]
    | monomial b c =>
      have e : exps r = ∑ k, .single (.inr k) (b k) + ∑ j, .single (.inl j) (a j) ↔ a = expo r.1 ∧ b = expo r.2 := by
        simp [Finsupp.ext_iff, Finsupp.single_apply, eq_comm]
      simp only [toSeries_monomial, mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.prod_monomial,
        MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial, e]
      by_cases p : a = expo r.1 <;> by_cases q : b = expo r.2 <;> simp [coeff_monomial, p, q]

variable (x : Box d × Box n → Cl)

def lift (ρ : Cl) (u : Box d) : Pol Cl := ∑ e, monomial (expo e) (ρ⁻¹ ^ (expo e).degree * x (u, e))

def whole (ρ : Cl) : Pol (Pol Cl) := ∑ u, monomial (expo u) (lift x ρ u)

theorem coeff_lift (u) (e : Box n) : (lift x ρ u).coeff (expo e) = ρ⁻¹ ^ (expo e).degree * x (u, e) := by
  simp [lift, coeff_monomial, boxExponent_inj₂]

theorem coeff_whole (u : Box d) : (whole x ρ).coeff (expo u) = lift x ρ u := by simp [whole, coeff_monomial, boxExponent_inj₂]

theorem aeval_whole (q : Fin 3 → Pol (Pol Cl)) : aeval q (whole x ρ) = ∑ u, C (lift x ρ u) * ∏ j, q j ^ (u j).1 := by
  simp only [whole, map_sum, aeval_monomial, Finsupp.prod_pow]; rfl

theorem plain_mulVec {R S : Type} [CommRing R] (𝒢 : Grid R S) (f : R →+* Cl) (h : f 𝒢.ρ ≠ 0) (s r) :
    ((𝒢.plain d H n s).map f *ᵥ x) r = f 𝒢.ρ ^ (expo r.2).degree * ((aeval (fun j => C (C (f 𝒢.ρ)) * X j +
      C (moving (f ∘ 𝒢.pos s) (fun k => f ∘ 𝒢.vel s k) j)) (whole x (f 𝒢.ρ))).coeff (expo r.1)).coeff (expo r.2) := by
  have a (j) : toSeries (f 𝒢.ρ) (C (C (f 𝒢.ρ)) * X j + C (moving (f ∘ 𝒢.pos s) (fun k => f ∘ 𝒢.vel s k) j)) = (𝒢.coord s j).map f := by
    simp [toSeries, moving, Grid.coord, Grid.slide, Fin.sum_univ_three]; ring
  have b (u) : toSeries (f 𝒢.ρ) (C (lift x (f 𝒢.ρ) u)) = ∑ e : Box n, .C (x (u, e)) * ∏ k, .X (.inr k) ^ (e k).1 := by
    rw [lift, map_sum, map_sum]; congr! 1 with e
    rw [C_apply, toSeries_monomial, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ h)]; simp
  rw [← coeff_toSeries, aeval_whole]
  simp only [map_sum, (toSeries _).map_mul, map_prod, _root_.map_pow, a, b, Finset.sum_mul, mul_assoc, MvPowerSeries.coeff_C_mul, mulVec, dotProduct,
    Fintype.sum_prod_type]
  congr! 2 with u _ e
  rw [mul_comm, map_apply, Grid.plain, cube, of_apply, ← MvPowerSeries.coeff_map]
  simp only [_root_.map_mul, map_prod, _root_.map_pow, MvPowerSeries.map_X]

open Classical in
theorem thick_mulVec {σ : Maass.Scale} {α : Type} (z) (v : Fin 3 → Fin 3 → Cl) (T m w) (A : α → Addr → ℝ) (a) (i : σ) (y e r) :
    (thick z v T m w A a i *ᵥ cut _ y) (e, r) = if r ∈ jetsOf (m i) (σ.N i) (A a) then ((shifted (fun j => ∑ l, matL r.1 j l • moving z v l)
      (∑ k : Idx m w i, C (y k * C (denominatorInv z (m i) (k ·))) * monic (moving z v) (m i) 0 (k ·))).coeff r.2).coeff (expo e) else 0 := by
  refine (congrFun (onBox_mulVec (jetTestFamily (moving z v) m w _ A a i) y) (e, r)).trans ?_
  simp only [cut, mulVec, dotProduct, jetTestFamily, of_apply, map_sum (shifted _), _root_.map_mul (shifted _), shifted_C, shifted_monic, coeff_sum, coeff_C_mul]
  split
  · simp only [mul_comm _ (y _), mul_assoc]
  · simp

end SteinbergRankThree.Coordinates.Many.Thick.Binomials
