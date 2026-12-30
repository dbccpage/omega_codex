import Gln.GaussianModel.RationalPoints.Construction.Poincare.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology MeasureTheory Galois Poincare

namespace FlatSheafReading
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] {ι E : Type} [Finite ι] [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] {F : FlatSheaf k (Fin 2 → E) K}
  {F₀ : FlatSheaf k (Fin 2 → E) K₀} (y₀ : FlatSheafReading Unit F₀) (y : FlatSheafReading Unit F)

def pull (H : ℕ+) (P : (Fin 2 → M k) → Submodule k (ι → k)) : K.Sub ι := y.div H fun p => P fun i => p (i, ())

def Rounded (V : K.Sub Unit) (Y : Fin 2 → K.Sub ι) (t : Params) (w c δ : ℝ) : Prop :=
  ∃ (P : Fin 2 → (Fin 2 → M k) → Submodule k (ι → k)) (H : ℕ+) (θ : K.Map ι ι), Bundles (P 0) (P 1) t H w c ∧ Function.Bijective θ ∧
    (∀ x, F.Neutral x θ.graph) ∧ (∀ p, w * Module.finrank k (P 1 p) = t.ℓ * t.q₂) ∧ (∀ p q, p 1 = q 1 → P 1 p = P 1 q) ∧
    ∀ i, θ.image (Y i ⊓ V.pow ι) ≤ y.pull H (P i) ⊓ V.pow ι ∧ w * (rk (y.pull H (P i) ⊓ V.pow ι) - rk (Y i ⊓ V.pow ι)) ≤ δ * rk V

def Tests (γ : Label K₀ Chern) (g : Label K Chern) (gr : Spec K₀ K) (m : ℝ) (v : GaussianInt) (c ε : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (w ρ : ℝ) (Y₀ : Fin 2 → K₀.Sub ι) (Y : Fin 2 → K.Sub ι), 0 < w ∧ 0 < ρ ∧ w * Nat.card ι = (params 0 0 v n).ℓ ^ 2 ∧
    (∀ i, w * exc (Y i) (gr (Y₀ i)) ≤ 1 / n ^ 2) ∧ ∀ x : Chern, ‖x‖ ≤ ε * n ^ 2 → ∃ r, dist r x ≤ δ ∧ ∀ C φ, ∀ B ⊆ Metric.ball x ρ, MeasurableSet B →
      (γ.law (frontier B) = 0 → y₀.Rounded (γ B) Y₀ ((params C φ v n).shift m r) w (c / n ^ 2) δ) ∧
      (g.law (frontier B) = 0 → y.Rounded (g B) Y ((params C φ v n).shift m r) w (c / n ^ 2) δ)

def Testable (γ : Label K₀ Chern) (g : Label K Chern) (gr : Spec K₀ K) (m : ℝ) : Prop :=
  ∀ v, ∃ c, ∀ᶠ ε in 𝓝[>] 0, ∃ᶠ n in atTop, ∀ δ > 0, y₀.Tests y γ g gr m v c ε n δ

end FlatSheafReading

end GaussianFoundations.Points.Construction
