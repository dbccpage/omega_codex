import Gln.GaussianModel.SteinbergForms.Definite.Defs

noncomputable section
namespace SteinbergForms.Definite.Wang
open GaussianFoundations.Ideles Filter MeasureTheory Crossing
variable [Datum] {U : Wide}

structure IsTurn (h : (Full D)ˣ) : Prop where
  unit : h ∈ CM.units
  norm : ∃ a : F, reducedNorm₂ h.1 = algebraMap F FullAdeleRing a ∧ ∀ v : Place F, (ℓ : NumberField.RingOfIntegers F) ∈ v.asIdeal → ∃ b : v.adicCompletion F, b ^ n = algebraMap F _ a
  real (w x) : Commute x ((realSplit D ∅ w).mat h)

variable (U) in
structure Turns where
  ι : Type
  [fintype : Fintype ι]
  [nonempty : Nonempty ι]
  h : ι → (Full D)ˣ
  mem (i) : h i ∈ U.group
  isTurn (i) : IsTurn (h i)
  inv : ι ≃ ι
  h_inv (i) : h (inv i) = (h i)⁻¹

attribute [instance] Turns.fintype Turns.nonempty

def Turns.Commutes (Q : Turns U) (e : LeafGroup → ℝ) : Prop :=
  ∀ i, ∀ k ∈ U.group, ∀ g : NormOneGroup D FullAdeleRing, g.1 = Q.h i * k * (Q.h i)⁻¹ * k⁻¹ → ∀ u, e (u * Full.toGc g) = e u

def turn (h : (Full D)ˣ) (x : NormOneGroup D FullAdeleRing) : NormOneGroup D FullAdeleRing := Classical.epsilon fun y => ∃ δ, Alg.unitOf FullAdeleRing δ * y.1 = x.1 * h

def turn' (h : (Full D)ˣ) (x : AllPlacesGroup) : AllPlacesGroup := Classical.epsilon fun y =>
  ∃ d, unitAddr d * y.1.1 = x.1.1 * Full.toAddr h ∧ ∀ i, ∃ c : ℚ_[ℓ], (unitMat d i).1 * (y.2 i).1 = c • (x.2 i).1

def Turns.steinberg (Q : Turns U) (e : LeafGroup → ℝ) : Submodule ℝ (AllPlacesGroup → ℝ) := (Definite.steinberg e).map (∑ i, .funLeft ℝ ℝ (turn' (Q.h i)))

def Turns.image (Q : Turns U) (e : LeafGroup → ℝ) : Submodule ℂ (NormOneGroup D FullAdeleRing → ℂ) := (Definite.image e).map (∑ i, .funLeft ℂ ℂ (turn (Q.h i)))

structure Turns.Family (Q : Turns U) (e : LeafGroup → ℝ) (a : Place F → ℂ) where
  r : ℕ
  b : Fin (r + 1) → Place F → ℂ
  φ : Fin (r + 1) → (Full D)ˣ → ℂ
  isForm (j) : IsForm (b j) (φ j)
  norm_eq (j) : ∀ᶠ v in cofinite, (pnorm v).Prime → ‖b j v‖ = ‖a v‖
  finrank_le : Module.finrank ℂ (Q.image e) ≤ r + 1
  independent : LinearIndependent ℂ fun j (x : NormOneGroup D FullAdeleRing) => act e (φ j) x
  first : b 0 = a
  lives {h} : h ∈ U.group → ∃ x : NormOneGroup D FullAdeleRing, act e (φ 0) (x * h) ≠ 0
  fixed {h} (i j g) : h ∈ U.group → φ j (g * Q.h i * h) = φ j (g * h)

end SteinbergForms.Definite.Wang
