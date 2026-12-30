import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter
open MeasureTheory hiding integral
open Automorphic.Tate (psi)

variable [Datum]

def IsRapid (Φ : AdelicAlgebra → ℂ) : Prop := Automorphic.Tate.Rapid fun y => Φ (Alg.coords.symm y)

def IsBruhat (Φ : AdelicAlgebra → ℂ) : Prop := Automorphic.Tate.Bruhat fun y => Φ (Alg.coords.symm y)

theorem IsBruhat.rapid {Φ} (h : IsBruhat Φ) : IsRapid Φ := h.toRapid

structure IsForm (φ : AdelicAlgebraˣ → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (δ g) : φ (rational δ * g) = φ g
  balanced : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m : ι → AdelicAlgebraˣ), (∀ i, det (m i) = 1) ∧ ∀ g, ∑ i, φ (g * m i) = 0

@[simp] theorem val_rational (δ : Dˣ) : (rational δ).1 = Alg.of _ δ.1 := rfl

theorem det_rational (δ : Dˣ) : det (rational δ) = diag (Units.map divisionReducedNorm δ) := Units.ext (reducedNorm_of _)

@[simp] theorem size_rational (δ : Dˣ) : size (rational δ) = 1 := by simp only [size, MonoidHom.comp_apply, det_rational, inorm_diag]

theorem IsForm.translate {φ} (h : IsForm φ) (y) : IsForm fun g => φ (g * y) where
  continuous := h.continuous.comp (continuous_mul_const y)
  bounded := h.bounded.imp fun _ b _ => b _
  left δ g := by rw [mul_assoc, h.left]
  balanced :=
    have ⟨ι, f, n, m, d, s⟩ := h.balanced
    ⟨ι, f, n, fun i => y * m i * y⁻¹, by simp [d], fun g => by simpa [mul_assoc] using s (g * y)⟩

theorem IsForm.twist {φ} (h : IsForm φ) (χ : Global) : IsForm fun g => χ (det g : Idele E) * φ g where
  continuous := (continuous_subtype_val.comp (χ.continuous.comp (QuotientGroup.continuous_mk.comp continuous_det))).mul h.continuous
  bounded := by simpa using h.bounded
  left δ g := by
    have : ((det (rational δ) : Idele E) : Class E) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨_, (det_rational δ).symm⟩
    rw [h.left, map_mul, QuotientGroup.mk_mul, this, one_mul]
  balanced :=
    have ⟨ι, f, n, m, d, s⟩ := h.balanced
    ⟨ι, f, n, m, d, fun g => by simp only [map_mul, d, mul_one, ← Finset.mul_sum, s, mul_zero]⟩

class HasTheta : Prop where
  right : (volume : Measure AdelicAlgebraˣ).IsMulRightInvariant
  inv : (volume : Measure AdelicAlgebraˣ).IsInvInvariant
  rapid {Φ} : IsBruhat Φ → IsRapid (transform psi Φ)
  integrable {Φ} {σ : ℝ} : IsRapid Φ → 4 < σ → Integrable fun g : AdelicAlgebraˣ => ‖Φ g‖ * size g ^ σ
  continues : ∃ c ≠ (0 : ℂ), ∀ φ Φ x, IsForm φ → IsBruhat Φ → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ R, ∃ C, ∀ s, |s.re| ≤ R → ‖Z s‖ ≤ C) ∧
    ∀ s, 3 < s.re → Z s = zeta Φ (fun g => φ (x * g)) s ∧ Z (1 - s) = c * zeta (transform psi Φ) (fun g => φ (x * g⁻¹)) s
  bounded (f : Statement.Eigenform E D) : ∃ C, ∀ g, ‖f.φ g‖ ≤ C
  isForm {f : Statement.Eigenform E D} : f.Steinberg lam → IsForm f.φ
  le (f : Statement.Eigenform E D) : ∀ v ∉ f.S, ∀ i, ‖f.α v i‖ ≤ (pnorm v : ℝ) ^ 3
  unitary (f : Statement.Eigenform E D) : ∀ v ∉ f.S, IsUnitary (f.α v)
  central (f : Statement.Eigenform E D) : ∃ ψ : Hecke E, ∀ᶠ v in cofinite, ∏ i, f.α v i = ψ.χ v.asIdeal

attribute [instance] HasTheta.right HasTheta.inv

end SteinbergRankThree.Analysis.Standard
