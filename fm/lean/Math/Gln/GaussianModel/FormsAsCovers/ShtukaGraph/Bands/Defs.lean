import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Defs
import Mathlib.NumberTheory.Cyclotomic.Basic

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 NumberField IsDedekindDomain MeasureTheory Real Tube
open scoped Matrix
noncomputable section

class IsGauss (F : Type) [Field F] [NumberField F] : Prop where
  out (F) : Module.finrank ℚ F = 1 ∨ IsCyclotomicExtension {4} ℚ F

class RankOne (n : ℕ) [HasField n] : Prop where
  out (n) : frank n = 1

variable {n : ℕ} [HasField n]

instance : RankOne (base n) := ⟨rfl⟩
instance [h : IsGauss (Fld n)] : IsGauss (Fld (base n)) := h
instance [h : IsPrincipalIdealRing (𝓞 (Fld n))] : IsPrincipalIdealRing (𝓞 (Fld (base n))) := h

def IsFinite (c : Chain n) : Prop := c.z = 0 ∧ c.mirror.z = 0

def spanOf (g : Matrix (Fin n) (Fin n) ℝ) : Set (Euc (Fin n)) := Set.range fun v => WithLp.toLp 2 (g *ᵥ ι v)

def timesAt (c : Chain n) (σ : ℝ) : Set ℝ := {t | c.z = 0 ∧ t ∈ c.times 1 ∧ ∃ g, |g.det| = exp (-σ) ∧ (points c t : Set (Euc (Fin n))) = spanOf g}

def step (v : HeightOneSpectrum (𝓞 (Fld n))) : ℝ := log (Ideal.absNorm v.asIdeal)

structure IsProgression (τ : ℝ → ℝ) (ℓ v v' : ℝ) : Prop where
  support : ∃ s, ∀ σ, τ σ ≠ 0 ↔ ∃ j : ℤ, σ = s + j * ℓ
  le {σ} : τ σ ≠ 0 → min v (exp (-σ) * v') ≤ τ σ
  eq {σ} : min v (exp (-σ) * v') < τ σ → exp (-σ) * v' = v

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

def graph (c : Chain n) (σ : ℝ) : ℝ := volume.real (timesAt (view c 1) σ)

def band (c : Chain n) (ψ : ℝ → ℝ) : ℝ := ∑' σ, graph c σ * ψ σ

theorem graph_nonneg (c : Chain n) (σ) : 0 ≤ graph c σ := measureReal_nonneg

theorem band_nonneg (c : Chain n) {ψ : ℝ → ℝ} (h : ∀ σ, 0 ≤ ψ σ) : 0 ≤ band c ψ := tsum_nonneg fun σ => mul_nonneg (graph_nonneg c σ) (h σ)

end
end FormsAsCovers.Graph
