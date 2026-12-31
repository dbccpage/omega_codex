import Mathlib

noncomputable section
namespace MainClauses.Defs
open MeasureTheory

structure IsTestRight (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  compact : HasCompactSupport f
  support : tsupport f ⊆ Set.Ioi 0

structure Exponents where
  ι : Type
  ρ : ι → ℂ
  re_bdd : ∃ C, ∀ i, |(ρ i).re| ≤ C
  summable : Summable fun i => ((1 + ‖ρ i‖) ^ 2)⁻¹

def Exponents.SelfDual (S : Exponents) : Prop := ∃ e : S.ι ≃ S.ι, ∀ i, S.ρ (e i) = 1 - S.ρ i

def Exponents.TraceFormula (S : Exponents) (m : Set.Ioi (0 : ℝ) → ℤ) : Prop := ∀ f, IsTestRight f →
  HasSum (fun x : Set.Ioi (0 : ℝ) × ℕ => (m x.1 : ℂ) * (x.1 : ℝ) * f ((x.2 + 1) * (x.1 : ℝ)))
    ((∫ t, f t * (1 + Real.exp t)) - (∑' i, ∫ t, f t * Complex.exp (S.ρ i * t)) - (∫ t, f t / (1 - Real.exp (-2 * t))))

def OrbitsSummable (m : Set.Ioi (0 : ℝ) → ℤ) : Prop := ∃ σ : ℝ, Summable fun l => |(m l : ℝ)| * Real.exp (-σ * (l : ℝ))

structure LefschetzDatum where
  zeros : Exponents
  mult : Set.Ioi (0 : ℝ) → ℤ
  finite (T : ℝ) : {l | mult l ≠ 0 ∧ (l : ℝ) ≤ T}.Finite
  trace : zeros.TraceFormula mult
  orbits : OrbitsSummable mult
  dual : zeros.SelfDual

def LefschetzDatum.Effective (X : LefschetzDatum) : Prop := ∀ l, 0 ≤ X.mult l

def St_exponents_summable : Prop := ∀ (S : Exponents) (f : ℝ → ℂ), IsTestRight f → Summable fun i => ∫ t, f t * Complex.exp (S.ρ i * t)

def St_orbits_growth : Prop := ∀ (S : Exponents) (m : Set.Ioi (0 : ℝ) → ℤ), S.TraceFormula m → (∀ l, 0 ≤ m l) →
  ∃ B C : ℝ, ∀ T ≥ (1 : ℝ), ∀ s : Finset (Set.Ioi (0 : ℝ)), (∀ l ∈ s, T ≤ (l : ℝ) ∧ (l : ℝ) ≤ T + 1) → ∑ l ∈ s, (m l : ℝ) ≤ C * Real.exp (B * T)

end MainClauses.Defs
