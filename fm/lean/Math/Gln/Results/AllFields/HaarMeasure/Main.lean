import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
import Gln.GaussianModel.ArthurParameters.Arithmetic.Completion

set_option autoImplicit false
namespace SectionsAndComplements.Close.SpecialLinearHaarMeasure
open NumberField IsDedekindDomain MeasureTheory Matrix

def Has (n : ℕ) (k : Type) [Field k] [TopologicalSpace k] : Prop :=
  ∃ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure

def Result : Prop := ∀ n : ℕ,
  (∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Has n (v.adicCompletion F)) ∧ Has n ℝ ∧ Has n ℂ

theorem has (n : ℕ) (k : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace k] : Has n k := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) k) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → k))
  have closed : IsClosed ((GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker : Set (GL (Fin n) k)) := by
    have : ((GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker : Set (GL (Fin n) k)) = {g | g.1.det = 1} :=
      Set.ext fun g => Units.ext_iff
    rw [this]
    exact isClosed_eq Units.continuous_val.matrix_det continuous_const
  have : LocallyCompactSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := closed.locallyCompactSpace
  have : BorelSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := ⟨rfl⟩
  exact ⟨Measure.haar, inferInstance⟩

theorem result : Result := fun n => ⟨fun _ _ _ _ => has n _, has n ℝ, has n ℂ⟩

theorem Has.exists_haar_memLp_matrixCoefficient {F : Type} [Field F] [NumberField F] {n : ℕ} {k : Type} [Field k] [TopologicalSpace k] (h : Has n k)
    {j : GL (Fin n) k →* RamanujanSelberg.G F n} {φ : RamanujanSelberg.G F n → ℂ} (l : RamanujanSelberg.HasAlmostSquareIntegrableCoefficient j φ) :
    ∃ (μ : Measure (RamanujanSelberg.G F n ⧸ RamanujanSelberg.RationalTimesCentre F n)) (ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker),
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ ∧ ν.IsHaarMeasure ∧ ∀ p : ℝ, 2 < p →
        MemLp (fun h => ∫ y, φ (y.out⁻¹ * j h.1) * star (φ y.out⁻¹) ∂μ) (ENNReal.ofReal p) ν :=
  let ⟨ν, p⟩ := h
  let ⟨μ, a, b, c⟩ := l
  ⟨μ, ν, a, b, p, c ν p⟩

end SectionsAndComplements.Close.SpecialLinearHaarMeasure
