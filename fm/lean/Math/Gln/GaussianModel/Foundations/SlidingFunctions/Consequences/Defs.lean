import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.PrimeCounting

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Statement

def Continues (f : ℕ → ℂ → ℂ) (n r : ℕ) (z : ℝ → ℕ) : Prop :=
  ∃ a : ℝ → ℂ, Zeros.Zeta.Obeys a n r z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s : ℂ, 0 < s.re → factorAt a p s = f p s

theorem Continues.congr {f g n r z} (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s : ℂ, 0 < s.re → f p s = g p s) : Continues f n r z → Continues g n r z :=
  fun ⟨a, o, h⟩ => ⟨a, o, by filter_upwards [e, h] with p e h prime s l using e prime s l ▸ h prime s l⟩

class LFunctions : Prop where
  system {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ z, Continues (factorsOver .univ fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) (Module.finrank ℚ k * S.r) (poles S ι) z
  pole {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} : poles S ι ≠ 0 →
    ∃ j : ℤ, ∀ σ : k.fixingSubgroup, cyclo ι σ ^ j ∈ ((S.ρ σ).map ι).charpoly.roots

end GaussianFoundations.SlidingFunctions.Consequences
