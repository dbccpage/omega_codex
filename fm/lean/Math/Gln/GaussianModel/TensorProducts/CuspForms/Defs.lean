import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.AllRanks.CuspForms.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.AdeleComparison

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Filter Topology
open RamanujanBound.Cusp (GA)
open GaussianFoundations.Ideles (Place)
open scoped ContDiff BoundedContinuousFunction

variable {n : ℕ} (F : GL (Fin n) 𝔸 → ℂ)

def Cusp.old (g : GA n ℚ) : ℂ := F (toGL.symm g)⁻¹

def Cusp.IsSmooth : Prop := ∃ θ : (Fin n → Fin n → ℝ) → GL (Fin n) 𝔸 →ᵇ ℂ, ContDiffAt ℝ ∞ θ 0 ∧ ∀ᶠ x in 𝓝 0, ∀ h, θ x h = germ F h x

structure IsVector (N : ℕ) (α : Place ℚ → Fin n → ℂ) (F : GL (Fin n) 𝔸 → ℂ) : Prop where
  ne_zero : F ≠ 0
  level_ne : N ≠ 0
  level : HasLevel N F
  smooth : Cusp.IsSmooth F
  cusp : Grand.Cusp.IsCusp (Cusp.old F)
  decays : Grand.Cusp.Decays (Cusp.old F)
  satake (v : Place ℚ) : ↑N ∉ v.asIdeal → RamanujanBound.Statement.HasSatake v (Cusp.old F) (α v)

def Cusp.high (h : GL (Fin n) 𝔸) : ℝ := Grand.Cusp.height (toGL h⁻¹)

def Cusp.floor (R : ℝ) : ℝ := ⨆ h : {h : GL (Fin n) 𝔸 // Limit.big R ≤ Cusp.high h}, ‖F h‖

def cutoff (R : ℝ) (h : GL (Fin n) 𝔸) : ℝ := max (‖F h‖ - Cusp.floor F R) 0 / ‖F h‖

def trunc (R : ℝ) (h : GL (Fin n) 𝔸) : ℂ := cutoff F R h * F h

def cuspWeight (χ : ℝ → ℂ) (R a : ℝ) (h : GL (Fin n) 𝔸) : ℂ := χ (position h - a) * trunc F R h

end GaussianTensorProducts
