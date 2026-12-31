import Gln.Reciprocity.FontaineMazur.Boxes.Defs

noncomputable section

open NumberField Polynomial

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ]

structure Trace (W : FrobeniusSetting Γ) (B : Base) where
  τ : Γ → B.Adic
  determined : ∃ s : Finset Γ, ∀ f ∈ Submodule.span B.Adic (Set.range fun g x => τ (g * x)),
    (∀ x ∈ s, f x = 0) → f = 0
  primitive : ∃ g, IsUnit (τ g)
  χ : Γ →* B.Adic
  χ_frob : ∀ {p φ}, W.IsFrob p φ → χ φ = p
  w : ℕ
  bound : ℝ
  bound_pos : 0 < bound
  exists_value : ∀ {p φ}, W.IsFrob p φ → ∀ i : ℕ, ∃ a : 𝓞 B.E,
    algebraMap _ _ a = τ (φ ^ i) ∧ ‖B.emb a‖ ≤ bound * √p ^ (i * w)
  exists_dualValue : ∀ {p φ}, W.IsFrob p φ → ∀ i : ℕ, ∃ a : 𝓞 B.E,
    algebraMap _ _ a = p ^ (i * w) * τ (φ ^ i)⁻¹ ∧ ‖B.emb a‖ ≤ bound * √p ^ (i * w)
  degree : ℕ
  poly : ℕ → (𝓞 B.E)[X]
  monic : ∀ {p φ}, W.IsFrob p φ → (poly p).Monic
  natDegree_poly : ∀ {p φ}, W.IsFrob p φ → (poly p).natDegree = degree
  pure : ∀ {p φ}, W.IsFrob p φ → ∀ (σ : B.E →+* ℂ) (z : ℂ),
    (poly p).eval₂ (σ.comp (algebraMap _ _)) z = 0 → ‖z‖ = √p ^ w
  kills : ∀ {p φ}, W.IsFrob p φ → ∀ x y,
    ∑ i ∈ Finset.range (degree + 1), algebraMap _ _ ((poly p).coeff i) * τ (x * φ ^ i * y) = 0

end FontaineMazurTheory.Boxes
