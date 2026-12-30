import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

namespace RamanujanBound
open CategoryTheory

variable (Λ K : Type) [CommRing Λ] [Field K] [Algebra Λ K] {𝓛 : Type} [SmallCategory 𝓛] [Preadditive 𝓛] [Linear Λ 𝓛]
  {D : Type*} [Category D] [Abelian D] [SemiLength D] [Linear K D]

structure IsBracket (ν : 𝓛 → ℝ) (S : Set (ShortComplex 𝓛)) {r : ℕ} (B : (Fin r → 𝓛) ⥤ D) (c : ℝ) : Prop where
  len_obj (E : Fin r → 𝓛) : len (B.obj E) = c * ∏ i, ν (E i)
  map_add {E E' : Fin r → 𝓛} (f g h : E ⟶ E') (i : Fin r) : h i = f i + g i → (∀ j ≠ i, f j = h j) → (∀ j ≠ i, g j = h j) →
    B.map h = B.map f + B.map g
  map_smul {E E' : Fin r → 𝓛} (f g : E ⟶ E') (i : Fin r) (a : Λ) : g i = a • f i → (∀ j ≠ i, f j = g j) → B.map g = algebraMap Λ K a • B.map f
  exact {E₁ E₂ E₃ : Fin r → 𝓛} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) (i : Fin r) (w : f i ≫ g i = 0) : .mk (f i) (g i) w ∈ S →
    (∀ j ≠ i, IsIso (f j)) → (∀ j ≠ i, IsIso (g j)) → ∃ w, (ShortComplex.mk (B.map f) (B.map g) w).ShortExact

end RamanujanBound
