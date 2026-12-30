import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.ExponentDistribution

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

def IsScaleMean (m : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ f : ℝ → ℝ, (∃ C, ∀ s, |f s| ≤ C) →
  (∀ c, (∀ᶠ s in atTop, f s ≤ c) → m f ≤ c) ∧ ∀ t > 0, m (fun s => f (s * t)) = m f

def scaleMean : (ℝ → ℝ) →ₗ[ℝ] ℝ := Classical.epsilon IsScaleMean

variable {F : Lin} [Tensor F] (k : SubField F)

def systems : Submonoid (Sys F) := ⟨⟨{X | X.Over k ⊤}, Sys.Over.mul⟩, .one⟩

open Classical in
def asSystem (X : Sys F) : systems k := if h : X.Over k ⊤ then ⟨X, h⟩ else 1

def Letters.power (a : Letters F) (s : ℝ) : systems k := a.prod fun X t => asSystem k X ^ ⌊s * t⌋₊

namespace Fibre
variable {k} {B : Fibre k}

def Arc.cdf (w : B.Arc) (N A : F.Sub Unit) (I : B.κ.Sub Unit) : ℝ → ℝ := expProb (lat (w.x N) ⊔ sub (w.x (N ⊓ A))) (lat (w.j I))

def Arc.near (w : B.Arc) : Filter B.Arc :=
  ⨅ (A : F.Sub Unit) (Y) (θ > 0), (𝓝 (excMod θ (w.j Y) (w.x A))).comap fun w' : B.Arc => excMod θ (w'.j Y) (w'.x A)

def Under (φ : ℝ → B.Arc → ℝ → ℝ) (h : B.Arc → ℝ≥0∞) : Prop :=
  ∀ w c, h w < .ofReal c → Tendsto (fun p : ℝ × B.Arc => φ p.1 p.2 (p.1 * c)) (atTop ×ˢ w.near) (𝓝 1)

variable {V : Hodge.Variety F} (B : Fibre V.const) (a : Letters F)

structure Ideals (h : B.Arc → ℝ≥0∞) (I : ℝ → B.κ.Sub Unit) : Prop where
  le (s) : I s ≤ B.c (a.power V.const s).1.source
  under : Under (fun s w => w.cdf (a.power V.const s).1.source (a.power V.const s).1.kernel (I s)) h

def meanColength (I : ℝ → B.κ.Sub Unit) (ε : ℝ) : ℝ :=
  scaleMean fun s => B.colength (a.power V.const s).1.source (a.power V.const s).1.kernel (I s) ε / s ^ 2

@[irreducible] def mult (h : B.Arc → ℝ≥0∞) : ℝ := sSup {x | ∃ I, ∃ ε > 0, B.Ideals a h I ∧ B.meanColength a I ε = x}

end Fibre
end SteinbergRankThree.Gauss
