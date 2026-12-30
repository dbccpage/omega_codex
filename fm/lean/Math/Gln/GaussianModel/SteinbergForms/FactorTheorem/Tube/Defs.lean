import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Defs

namespace SteinbergForms.Factor

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology
open SteinbergRankThree (AdicField)
open scoped NNReal

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def canonical₂ (w : Fin 2 → Width) : Cocycle σ (Fin 2 → Hs₂) (Fin 2 → Γ) := .pi fun k => canonical (w k)

def metric₂ (w : Fin 2 → Width) : σ → (Fin 2 → LeafGroup) → (Fin 2 → Hs₂) → ℝ≥0 := piWeight fun k => metric (w k)

def ball₂ (r : ℝ≥0) (y : Fin 2 → Hs₂) : Set (Fin 2 → Hs₂) := {z | ∀ k j, spread (y k j) (z k j) ≤ r}

def Meets (R : ℕ) (δ : D'ˣ) : Prop := ∃ z ∈ region Hs₂ R, unitMat δ • z ∈ region Hs₂ R

def Embeds (V₀ : Set Gd) : Prop := ∀ R, ∃ V ∈ 𝓝ˢ V₀, ∀ g g' δ δ', shift g g' δ ∈ V → shift g g' δ' ∈ V → Meets R δ → Meets R δ' →
  ∀ z : Hs₂, unitMat δ • z = unitMat δ' • z

def fibreKer (L : Cuts K (Fin 2 → Hs₂) (Fin 2 → LeafGroup)) (k : Fin 2) (z : Hs₂) (ψ : Cell 𝔾) : L.Sub := Edge.ker ⟨.inr (1, z), k⟩ L (SetLike.coe ψ : Set (𝔾 × Width))

def Row.Lies {L : Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup)} {n j μ} (R : Row L n j μ) (z : Hs₂) (β ψ : Cell 𝔾) (s w w' : Width) (ε : ℝ) :
    Prop :=
  realModuleDim₂ ((L.sections (canonical₂ ![w + s, w' + s]) ⊓ R.target ⊓ fibreKer L.toCuts 1 z ψ).map
    (R.image (canonical₂ ![w, w']) ⊔ fibreKer L.toCuts 0 z β).mkQ) ≤ ε * realModuleDim₂ (L.sections (canonical₂ fun _ => w + s) ⊓ R.target)

end

end SteinbergForms.Factor
