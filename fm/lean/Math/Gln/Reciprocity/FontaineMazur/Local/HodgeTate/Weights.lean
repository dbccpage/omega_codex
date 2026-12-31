import Gln.Reciprocity.FontaineMazur.DeRham.Statement

noncomputable section

open TensorProduct

namespace FontaineMazurTheory.Local.Hodge

variable {ℓ r : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ))
  (e : Ω →+* PadicAlgCl ℓ)

def invariants : Set (DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → PadicAlgCl ℓ)) :=
  {d | ∀ (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (σ : Gal(Ω/ℚ)) (φ : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ),
    (∀ x, e (σ x) = g (e x)) → PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom →
    TensorProduct.map φ.toLinearMap ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d}

def hodgeStep (i : ℕ) : Submodule (PadicAlgCl ℓ) ((Fin r → PadicAlgCl ℓ) ⊗[ℚ_[ℓ]] DeRhamPeriods ℓ) :=
  .span _ {d | ∃ (n : ℕ) (a : Fin n → PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) (v : Fin n → Fin r → PadicAlgCl ℓ),
    (∀ j, a j ∈ PeriodRingTheory.fil ℓ _ i) ∧ ∑ j, PeriodRingTheory.toB ℓ _ (a j) ⊗ₜ v j ∈ invariants ρ e ∧ d = ∑ j, v j ⊗ₜ PeriodRingTheory.toB ℓ _ (a j)}

structure HasHodgeTateWeights (h : Multiset ℕ) : Prop where
  card : h.card = r
  rank : ∀ i, Module.rank (PadicAlgCl ℓ) (hodgeStep ρ e i) = h.countP (i ≤ ·)

end FontaineMazurTheory.Local.Hodge
