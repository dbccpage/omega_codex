import Gln.AbcConjecture.NumberFields.Vojta.GaussMap.Main

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

open NumberField Height MvPolynomial Module

def GaussAt (e : ℕ → ℕ) (F : Type) [Field F] [NumberField F] (err : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, GaussHyp.Small β n (ρ i)) →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ GaussHyp.Small (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, GaussHyp.blockHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, GaussHyp.blockHeight β x b + err n

def GaussLog : Prop := ∃ G : ℕ → ℕ, ∀ (F : Type) [Field F] [NumberField F], GaussAt G F fun n =>
  finrank ℚ F * (G n * ((1 + Real.log (finrank ℚ F)) ^ G n + Real.log |(discr F : ℝ)| / finrank ℚ F))

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
