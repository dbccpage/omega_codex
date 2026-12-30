import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Zeros.Main

namespace GaussianFoundations.Motives.Conductors
open Filter Set MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (γ : Z →ₜ* GalQ)

def TrueMod (U : Subgroup GalQ) (p : ℕ) (H : Subgroup Z) : Prop := ∃ σ, IsFrobenius p σ ∧ ∀ u ∈ H, Z.pos u = Real.log p → σ⁻¹ * γ u ∈ U

variable {γ} in
theorem TrueMod.inertia {U p H u} (h : TrueMod γ U p H) (l : Z.HasLength H (Real.log p)) (m : u ∈ H) (z : Z.pos u = 0) : γ u ∈ U := by
  obtain ⟨σ, -, h⟩ := h
  obtain ⟨θ, t, e⟩ := l.mem
  simpa [mul_assoc] using mul_mem (inv_mem (h θ t e)) (h _ (mul_mem t m) (by simp [e, z]))

variable (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

structure Matches : Prop where
  arithmetic : c.Arithmetic
  large (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] : ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ (F : Lin) (_ : Tensor F) (x : c.Valued F), Z.HasLength (c.periods x) (Real.log p) ∧ TrueMod γ E.fixingSubgroup p (c.periods x)

class AllPrimes : Prop where
  out {γ : Z →ₜ* GalQ} : Matches γ c → ∀ᵐ v : L.Place, ∀ p : ℕ, p.Prime → Z.HasLength (c.stab v) (Real.log p) → TrueMod γ (inertia p) p (c.stab v)

class Strips : Prop where
  out {γ : Z →ₜ* GalQ} : Matches γ c → ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0,
    ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup}
      c.square.Fin ψ ∧ c.square.E ψ ≤ C * h * Rules.comass ψ * (genus E + Real.log ι⁻¹)

end GaussianFoundations.Motives.Conductors
