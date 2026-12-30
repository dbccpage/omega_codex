import Gln.GaussianModel.QuaternionForms.Spectral.Actions
import Gln.GaussianModel.QuaternionForms.Spectral.Points.Defs

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set MeasureTheory

variable {E R R' : Type} [VField E] [NRing R] [NRing R']

def IsMeasure (ρ : Act R (𝒪 E)) (μ : Measure (Pt R)) : Prop :=
  ∃ (A : Type) (_ : NRing A) (_ : HasConst A) (φ : R →ᵣ A) (ι : 𝒪 E →ᵣ A) (τ : Act A (𝒪 E)) (ν : Measure (Pt A)) (z : Frame),
    (∀ a, a ⫫ z → τ (φ a) = ρ a) ∧ (∀ c, c ⫫ z → τ (ι c) = c * ρ 1) ∧ ν.Regular ∧ (∀ᵐ x ∂ν, x ∈ Pt.above ι) ∧
      (∀ a, a ⫫ τ → len (τ.pad a : E) = ∫⁻ x, x.len a ∂ν) ∧ μ = ν.map (Pt.comap φ)

def measure (ρ : Act R (𝒪 E)) : Measure (Pt R) := Classical.epsilon ρ.IsMeasure

def measureAt (ρ : Act R R') (y : Pt R') : Measure (Pt R) := (y.hom.toAct.comp ρ).measure

def IsProj (ρ : Act R (𝒪 E)) (V : Set (Pt R)) (p : E) : Prop := p * ρ 1 = p ∧
  ∀ (τ : Act R (𝒪 E)) (f : E), τ.gen.Maps ρ.gen f → (τ.measure Vᶜ = 0 → p * f = f) ∧ (τ.measure V = 0 → p * f = 0)

open Classical in
def proj (ρ : Act R (𝒪 E)) (V : Set (Pt R)) : E := if h : ∃ p, ρ.IsProj V p then h.choose else 0

end QuaternionForms.Act
