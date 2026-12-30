import Gln.GaussianModel.QuaternionForms.Spectral.Actions
import Gln.GaussianModel.QuaternionForms.Specialisation.Defs

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set MeasureTheory

variable {K R : Type} [OpField K] [NRing R]

def IsSpectrum (ρ : Act R K) (ν : Measure (RankType R)) : Prop :=
  ν.Regular ∧ ∀ a, ν.real {x | x.rank a = 1} = sInf {r | ∃ n b, IsPow a n b ∧ b ⫫ ρ ∧ r = ‖ρ b‖}

open Classical in
def spectrum (ρ : Act R K) : Measure (RankType R) := if h : ∃ ν, ρ.IsSpectrum ν then h.choose else 0

instance regular_spectrum (ρ : Act R K) : ρ.spectrum.Regular := by
  unfold spectrum; split
  · exact (Exists.choose_spec ‹_› : ρ.IsSpectrum _).1
  · infer_instance

def IsEvent (ρ : Act R K) (V : Set (RankType R)) (p : K) : Prop := p * ρ 1 = p ∧
  ∀ (τ : Act R K) (f : K), τ.Maps ρ f → (τ.spectrum Vᶜ = 0 → p * f = f) ∧ (τ.spectrum V = 0 → p * f = 0)

open Classical in
def event (ρ : Act R K) (V : Set (RankType R)) : K := if h : ∃ p, ρ.IsEvent V p then h.choose else 0

end QuaternionForms.Act
