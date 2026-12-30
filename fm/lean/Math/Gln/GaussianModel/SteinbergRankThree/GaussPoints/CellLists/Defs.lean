import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped ENNReal

def successive {α : Type*} (l : Filter α) : ℕ → Filter (List α)
  | 0 => pure []
  | r + 1 => (successive l r).bind fun E => l.map (· :: E)

@[simp] theorem eventually_successive_zero {α : Type*} {l : Filter α} {q : List α → Prop} : (∀ᶠ E in successive l 0, q E) ↔ q [] := .rfl

theorem eventually_successive_succ {α : Type*} {l : Filter α} {q : List α → Prop} {r : ℕ} :
    (∀ᶠ E in successive l (r + 1), q E) ↔ ∀ᶠ E in successive l r, ∀ᶠ y in l, q (y :: E) := eventually_bind

structure Shape (F : Lin) where
  (A C : F.Sub Unit)
  a : ℝ
  r : ℕ

namespace Shape
variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (σ : Shape F) (ζ : B.Pt)

def Kills (N A : F.Sub Unit) (a s e : ℝ) : Prop := ∃ O ∈ 𝓝 ζ.type, ∀ᶠ E in successive (comap Fibre.Rat.type (𝓝 ζ.type)) σ.r, ∃ Y ≤ B.c N,
  exc N A ≤ ζ.type (N ⊓ A, Y) + e ∧ ∀ y ∈ E, ∀ w : B.Arc, w.type ∈ O → w.centre.type ∈ O → ∀ θ > 0,
    .ofReal θ ≤ .ofReal s * w.ord a σ.A (y.x σ.C) → excMod θ (w.j Y) (w.x (N ⊓ A)) ≤ e

def Packs (X : Sys F) (s : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ N A, sys N A = X ^ n ∧ σ.Kills ζ N A σ.a (n * s) (ε * exc N A)

def radius (X : Sys F) : ℝ := sSup {s | σ.Packs ζ X s}

end Shape
end SteinbergRankThree.Gauss
