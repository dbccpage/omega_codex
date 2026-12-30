import Gln.GaussianModel.Foundations.Sites.Independence

namespace GaussianFoundations.Points.Construction.Recording
variable {L : Lin} [Sited L] {ι : Type} [Finite ι] {R : ℕ}

def Simple (K : ℕ) (ε : ℝ) (A B : Fin R → Set Site) (Z : Fin R → Fin R → L.Sub ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (X Y : Fin R → L.Sub κ) (a b : ℝ), Nat.card κ ≤ K ∧ (∀ i, On (A i) (X i)) ∧ (∀ j, On (B j) (Y j)) ∧
    ∀ i j, dist (Z i j) ((X i ⊓ Y j).map f) ≤ ε ∧ rk (X i ⊓ Y j) = a ∧ rk ((X i ⊓ Y j).map f) = b

theorem Simple.mono {K K' : ℕ} {ε ε' : ℝ} {A B A' B' : Fin R → Set Site} {Z : Fin R → Fin R → L.Sub ι} (h : Simple K ε A B Z)
    (k : K ≤ K') (e : ε ≤ ε') (l : ∀ i, A i ⊆ A' i) (r : ∀ j, B j ⊆ B' j) : Simple K' ε' A' B' Z :=
  let ⟨κ, c, f, X, Y, a, b, hk, x, y, h⟩ := h
  ⟨κ, c, f, X, Y, a, b, hk.trans k, fun i => On.mono (x i) (l i), fun j => On.mono (y j) (r j), fun i j => (h i j).imp_left e.trans'⟩

end GaussianFoundations.Points.Construction.Recording
