import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.BoundedFourierSeries
import Gln.GaussianModel.Foundations.Hecke.CompactDual

noncomputable section
namespace Automorphic.Whittaker
open Finset MeasureTheory ComplexConjugate
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [ν.IsAddHaarMeasure] {Φ : X → ℂ} {C : ℝ}

theorem exists_coefficient [T2Space X] (c : Continuous Φ) (b : ∀ x, ‖Φ x‖ ≤ C) {x} (n : Φ x ≠ 0) :
    ∃ ψ : AddChar X Circle, Continuous ψ ∧ ∫ x, Φ x * ψ x ∂ν ≠ 0 := by
  have int {E : Type} [NormedAddCommGroup E] {g : X → E} (c : Continuous g) : Integrable g ν := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have pos : 0 < ∫ x, ‖Φ x‖ ^ 2 ∂ν := integral_pos_of_integrable_nonneg_nonzero (x := x) (by fun_prop) (int (by fun_prop)) (fun _ => sq_nonneg _) (by simpa)
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt pos (C * ν.real .univ)
  have q := (norm_pos_iff.2 n).trans_le (b x)
  have : T2Space (Multiplicative X) := ‹T2Space X›
  obtain ⟨P, m, -, near⟩ := GaussianFoundations.HeckeCharacters₂.exists_bounded_trigPolynomial_approx (G := Multiplicative X) (fun _ => GaussianFoundations.HeckeCharacters₂.exists_char) (g := fun x => conj (Φ x.toAdd))
    (Complex.continuous_conj.comp c) q (fun _ => by simp [b]) isCompact_univ p
  by_contra! H
  obtain ⟨d, z⟩ : Continuous (fun x => P (.ofAdd x)) ∧ ∫ x, Φ x * P (.ofAdd x) ∂ν = 0 := by
    clear near
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨χ, rfl⟩ := m
      exact ⟨continuous_subtype_val.comp χ.continuous, H (AddChar.toMonoidHomEquiv.symm χ.toMonoidHom) χ.continuous⟩
    | zero => simpa using continuous_const
    | add P Q _ _ p q =>
      refine ⟨p.1.add q.1, ?_⟩
      simp only [Pi.add_apply, mul_add]; rw [integral_add (int (c.fun_mul p.1)) (int (c.fun_mul q.1)), p.2, q.2, add_zero]
    | smul a P _ p => exact ⟨p.1.const_smul a, by simp [mul_left_comm _ a, integral_const_mul, p.2]⟩
  have := norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun x => norm_mul_le_of_le (b x) (near (.ofAdd x) trivial))
  simp only [mul_sub, toAdd_ofAdd, Complex.mul_conj', ← Complex.ofReal_pow] at this
  rw [integral_sub (int (by fun_prop)) (int (c.fun_mul d)), z, sub_zero, integral_complex_ofReal, Complex.norm_of_nonneg pos.le] at this
  linarith

theorem bdd_coefficients {Λ : Type} [AddCommGroup Λ] (c : Continuous Φ) (b : ∀ x, ‖Φ x‖ ≤ C) (e : Λ → AddChar X Circle) (d : ∀ i, Continuous (e i))
    (sub : ∀ i j x, e (i - j) x = e i x / e j x) (ne : ∀ i ≠ 0, ∃ x, e i x ≠ 1) : Bdd (C * ν.real .univ) fun μ => ∫ x, Φ x * e μ x ∂ν := by
  classical
  intro s t θ
  have int {E : Type} [NormedAddCommGroup E] {g : X → E} (c : Continuous g) : Integrable g ν := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  let A (s : Finset Λ) (x) : ℂ := ∑ i ∈ s, e i x * θ i
  have cA (s : Finset Λ) : Continuous (A s) := continuous_finsetSum _ fun i _ => by have := d i; fun_prop
  have key {Φ : X → ℂ} (c : Continuous Φ) (s t) : ∑ p ∈ s ×ˢ t, (∫ x, Φ x * e (p.1 - p.2) x ∂ν) * θ (p.1 - p.2) = ∫ x, Φ x * (A s x * conj (A t x)) ∂ν := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun p _ => int (by have := d (p.1 - p.2); fun_prop)]
    simp only [A, map_sum, sum_mul_sum, ← sum_product']
    simp only [mul_sum, sub, θ.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul]
    congr! 3; ring
  have orth (i : Λ) : ∫ x, (e i x : ℂ) ∂ν = if i = 0 then (ν.real .univ : ℂ) else 0 := by
    split_ifs with h
    · simp [h, show ∀ x, e 0 x = 1 by simpa using sub 0 0]
    obtain ⟨y, n⟩ := ne i h
    refine eq_zero_of_mul_eq_self_left (mt Circle.coe_eq_one.1 n) ?_
    simpa [AddChar.map_add_eq_mul, integral_const_mul] using integral_add_left_eq_self (μ := ν) (fun x => (e i x : ℂ)) y
  have sq (s : Finset Λ) : ∫ x, ‖A s x‖ ^ 2 ∂ν = #s * ν.real .univ := Complex.ofReal_injective <| by
    simpa [orth, sum_product, sub_eq_zero, Complex.mul_conj', ← integral_complex_ofReal] using (key continuous_one s s).symm
  have p := (norm_nonneg _).trans (b 0)
  rw [key c]
  refine (norm_integral_le_of_norm_le (g := fun x => C * (‖A s x‖ ^ 2 + ‖A t x‖ ^ 2)) (int (by fun_prop))
    (.of_forall fun x => norm_mul_le_of_le (b x) ?_)).trans_eq ?_
  · rw [norm_mul, Complex.norm_conj]; nlinarith [sq_nonneg (‖A s x‖ - ‖A t x‖)]
  · rw [integral_const_mul, integral_add (int (by fun_prop)) (int (by fun_prop)), sq, sq]; ring

end Automorphic.Whittaker
