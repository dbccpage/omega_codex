import Gln.GaussianModel.SteinbergForms.Variety.Defs

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P]

def Cell.HasBox (ψ φ : Cell G) (t : Width := φ.peak) : Prop := ∀ u ∈ φ.supp, (u, t) ∈ ψ

def Rotation.Turns (T : Fin 4 → Frame Ω G P) (x : P) (S : Finset G) (E E₁ E' α β β₁ φ : Cell G) (n ε : ℝ) : Prop := ∀ ⦃U Z : Ω.Sub Unit⦄,
  On (T 0).sitesᶜ U → On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z → Z ≤ (T 3).space → ∃ u ∈ S,
    letI N := ⨅ a, (T a).space
    letI M := N ⊓ Z ⊔ N ⊓ (T 0).D (T 3) α
    exc M ((T 0).K x E ⊔ (T 1).K x β ⊔ (T 2).K x β) + exc (N ⊓ U ⊓ (T 0).K x E') (M ⊔ ((T 0).K x E ⊔ (T 1).K x β ⊔ (T 2).K x φ)) / n ≤
      (1 + ε) * exc (N ⊓ U ⊔ M) (N ⊓ (T 0).K x E₁ ⊔ N ⊓ (T 1).K x (β₁.about u) ⊔ N ⊓ (T 0).D (T 2) (β₁.about u))

end SteinbergForms
