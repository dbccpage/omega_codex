import Gln.GaussianModel.SteinbergForms.Minors.Currents.UnitMultiples
import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntersectionNumbers

namespace SteinbergForms.Definite.Wang

open Minors Filter Topology MeasureTheory

variable [Datum] {ι J : Type} [Fintype ι] [Fintype J] {r : ℕ}

structure Slide where
  h : Gd
  d : D'ˣ
  move : LeafGroup → LeafGroup
  eq (g) : toTranslationGroup d * LeafGroup.toTranslationGroup (move g) = LeafGroup.toTranslationGroup g * h
  near : ∃ s ∈ deep, ∀ i, ∃ c : ℚ_[ℓ], (unitMat d i).1 = c • (s i).1

structure Linked (χ : J → Minors.Poly ι →ₗ[ℝ] ℝ) (f : J → (ι → LeafGroup) → ι → LeafGroup) : Prop where
  cycle (j) : IsCycle (χ j)
  tendsto {M : Mesh (ι × Fin 2) (Fin (m + 1))} {k F} {x : ℕ → _} : (∀ i, x i ∈ families M (k + 1)) → F ∈ negligible M (k + 1) →
    (∀ v p, Tendsto (fun q : ℕ × _ => ∑ j, (x q.1).1 (f j q.2) v p - F q.2 v p) (atTop.comap Prod.fst) (𝓝 0)) →
      Tendsto (fun i => ∑ j, χ j (x i).2) atTop (𝓝 0)

def Slide.Relates (t : J → Slide) (e : LeafGroup → ℝ) (c : Equiv.Perm (Fin r) → ℝ) : Prop :=
  ∀ χ (k : (Fin r → J) → Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ),
    Linked χ (fun (j : Fin r → J) (g : Fin r ⊕ Fin r → LeafGroup) => Sum.elim (fun i => (t (j i)).move (g (.inl i))) fun i => g (.inr i)) →
      (∀ j π, HasNumbers (χ j) (fun i => ![Sum.inl i.1, .inr (π i.1)] i.2) (k j π)) → (∀ j π, Measurable (k j π) ∧ ∃ C, ∀ u, |k j π u| ≤ C) →
        ∑ j, ∑ π, c π * ∫ u, (∏ i, e (u i)) * k j π u = 0

noncomputable def Slide.sum (t : J → Slide) (e : LeafGroup → ℝ) (g : Gd) : ℝ := ∑ j, Function.extend LeafGroup.toTranslationGroup e 0 (g * (t j).h)

end SteinbergForms.Definite.Wang
