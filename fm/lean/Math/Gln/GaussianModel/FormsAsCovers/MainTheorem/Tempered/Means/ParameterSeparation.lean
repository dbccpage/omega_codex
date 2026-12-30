import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.Diagonal

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Polynomial Mean
open Capelli (Weights leftFunDerivation)

variable {k : ℕ} {σ δ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

variable (σ μ δ) in
def Mean.gainingOperators (N : ℕ) : Submodule ℂ (Module.End ℂ (Weights (k + 2))) where
  carrier := {D | Gains σ μ δ N D}
  zero_mem' _ _ _ := ⟨0, by simp [mean]⟩
  smul_mem' c _ h _ _ _ _ _ a b d := let ⟨C, h⟩ := h a b d; ⟨‖c‖ * C, fun i => by
    simpa only [mean, LinearMap.smul_apply, Weights.smul_apply, mul_left_comm _ c, MeasureTheory.integral_const_mul, mul_assoc] using norm_mul_le_of_le le_rfl (h i)⟩
  add_mem' x y _ _ _ R l a b d := let ⟨C, x⟩ := x a b d; let ⟨B, y⟩ := y a b d; ⟨C + B, fun i => by
    have int (u : Weights (k + 2)) := (b.bump i).integrable (f := fun w => u (Matrix.of.symm (unip (R i • w) * pair (l i) (l i : ℂ)⁻¹))) <|
      ((smooth_row (g := Matrix.of.symm (pair (l i) (l i : ℂ)⁻¹)) u (by simp [Newton.invertibles, pair, (one_pos.trans_le (d i).1).ne'])).continuous.comp
        (continuous_const_smul (R i))).congr fun w => congrArg (u ∘ Matrix.of.symm) (of_shear (R i • w) _)
    simp only [mean, LinearMap.add_apply, Weights.add_apply, mul_add (_ : ℂ), MeasureTheory.integral_add (int _) (int _), add_mul]
    exact norm_add_le_of_le (x i) (y i)⟩

theorem Mean.goal_ge (le : δ ≤ 1) (s t l) (m : Tied s t l) : -(2 * (k + 1) : ℕ) * s.re ≤ goal k δ s t l := by
  rw [m.1, Complex.ofReal_re, goal]; linarith [mul_nonneg (show 0 ≤ t + 2 * l + l by linarith [m.2]) (sub_nonneg.2 le)]

theorem Mean.separates_of (o : 0 ≤ σ) (pδ : 0 < δ) (room : 4 * σ + 4 * δ ≤ 1) {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))}
    (fin : ∀ a, ρ a ∈ finiteOrder σ μ) [Module.Finite ℂ (A ⧸ small fin Tied (goal k δ))] {a tr : Bool → A} {det Z : A} (left : ∀ e, ρ (a e) = leftFunDerivation e 0 0)
    (trace : ∀ e, ρ (tr e) = rightF e 0 0 + rightF e 1 1) (minor : ρ det = block (rightF (n := k + 2) false) 0) (turn : ρ Z = stretch (2 * Real.pi * .I))
    (honest : ∀ χ : A →ₐ[ℂ] ℂ, (∀ D ∈ small fin Tied (goal k δ), χ D = 0) → ∀ ν : ℂ, ν ^ 2 - (χ (tr false) - 1) * ν + χ det = 0 →
      ∃ b ≤ 2 * σ, ((2 * ν.re + b : ℝ) * (2 * Real.pi * Complex.I)).exp = χ Z ∧ -(χ (tr false) + χ (tr true)).re ≤ -2 * k + b + 2 * σ) : Separates σ μ := fun j => by
  let T : A[X] := C (a false) + C (algebraMap ℂ A 2⁻¹) * (C (algebraMap ℂ A j) + X)
  have value c : T.eval (algebraMap ℂ A c) = a false + algebraMap ℂ A ((j + c) / 2) := by simp [T, div_eq_inv_mul]
  obtain ⟨Q, one, mem⟩ := exists_relation (small fin Tied (goal k δ)) (T ^ 2 - C (tr false - 1) * T + C det) fun χ zero root => by
    obtain ⟨b, le, phase, sum⟩ := honest χ zero (χ (a false) + 2⁻¹ * j) (by simpa [T] using root)
    obtain ⟨low, same⟩ := source_le fin o (by linarith) left (χ := χ) (K := 2 * (k + 1)) (by omega) (fun D m => zero D (Small.mono m fun s t l m => ⟨trivial, goal_ge (by linarith) s t l m⟩)) turn
    obtain ⟨m, e⟩ := Complex.exp_eq_exp_iff_exists_int.1 (phase.trans same)
    rw [← add_mul, mul_left_inj' Complex.two_pi_I_ne_zero] at e
    replace e := congrArg Complex.re e
    have fast := le_speed o pδ room fin zero (b := (2 : ℂ) • (a false + a true) - (tr false + tr true)) (by simp [speed, left, trace, map_ofNat]; module) (.of_finite ..)
    simp at e fast low sum
    have : (m - j + (k + 1) : ℝ) ≤ 0 := mod_cast Int.le_of_lt_add_one (b := 0) (mod_cast (by linarith : (m - j + (k + 1) : ℝ) < 1))
    linarith
  obtain ⟨S, span⟩ : ∃ S : Finset A, (∀ x ∈ S, x ∈ small fin Tied (goal k δ)) ∧ ∀ c : ℂ,
      aeval ((T ^ 2 - C (tr false - 1) * T + C det).eval (algebraMap ℂ A c)) (Q.eval (C c)) ∈ Submodule.span ℂ S := by
    generalize T ^ 2 - C (tr false - 1) * T + C det = B at mem
    obtain ⟨P, e⟩ : ∃ P : A[X], ∀ c, aeval (B.eval (algebraMap ℂ A c)) (Q.eval (C c)) = P.eval (algebraMap ℂ A c) :=
      ⟨Q.sum fun i q => aeval B q * X ^ i, fun c => by
        simp only [eval_eq_sum (p := Q), Polynomial.sum, map_sum, eval_finsetSum, map_mul, map_pow, aeval_C, eval_mul, eval_pow, eval_X]
        congr! 2; exact aeval_algHom_apply ((aeval (R := A) (algebraMap ℂ A c)).restrictScalars ℂ) B _⟩
    obtain ⟨S, eq⟩ : ((small fin Tied (goal k δ)).restrictScalars ℂ ⊓ .span ℂ P.coeffs).FG := (Submodule.fg_span P.coeffs.finite_toSet).of_le inf_le_right
    refine ⟨S, fun x m => (eq.le (Submodule.subset_span m)).1, fun c => eq.ge ⟨mem c, ?_⟩⟩
    rw [e, eval_eq_sum]
    exact Submodule.sum_mem _ fun i m => by
      dsimp only; rw [← map_pow, mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (coeff_mem_coeffs (mem_support_iff.1 m)))
  obtain ⟨N, gains⟩ := (S.eventually_all.2 fun x m => Small.gains (span.1 x m)).exists
  refine ⟨Q, one, δ, pδ, N, fun c => ?_⟩
  have eq : block (rightF (n := k + 2) false) (leftFunDerivation false 0 0 + algebraMap ℂ _ ((j + c) / 2)) = ρ ((T ^ 2 - C (tr false - 1) * T + C det).eval (algebraMap ℂ A c)) := by
    have comm := ((commute_rightF (leftF_mem_envelope (n := k + 2) false 0 0) false 1 1).add_left (Algebra.commute_algebraMap_left ((j + c) / 2) _)).eq
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, value]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, left, trace, minor, AlgHom.commutes, block]
    generalize leftFunDerivation false 0 0 + algebraMap ℂ (Module.End ℂ (Weights (k + 2))) _ = t at comm
    linear_combination (norm := noncomm_ring) -comm
  rw [eq, aeval_algHom_apply]
  intro _ _ _ _ _
  exact (Submodule.span_le (p := (gainingOperators σ δ μ N).comap ρ.toLinearMap)).2 gains (span.2 c)

end FormsAsCovers.Summit.Tempered
