import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.Foundations.Ideles.Adeles

noncomputable section
namespace Automorphic.Example
open NumberField MeasureTheory Matrix.GeneralLinearGroup RankTwoForms.Statement
open scoped AdeleRing
variable (F : Type) [Field F] [NumberField F]

abbrev Solenoid := 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F

theorem exists_haar : CompactSpace (Solenoid F) ∧ ∃ (_ : MeasurableSpace (Solenoid F)) (_ : BorelSpace (Solenoid F)) (μ : Measure (Solenoid F)),
    μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ := by
  borelize (Solenoid F)
  exact ⟨inferInstance, _, ‹_›, .addHaarMeasure ⊤, inferInstance, ⟨Measure.addHaarMeasure_self⟩⟩

variable {F} {φ : GL (Fin 2) 𝔸[F] → ℂ}

theorem map_upper {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) : map f (upperRightHom x) = upperRightHom (f x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

variable (left : ∀ (γ : GL (Fin 2) F) g, φ (map (algebraMap F 𝔸[F]) γ * g) = φ g)
include left

theorem apply_out (x : 𝔸[F]) (g) : φ (upperRightHom (x : Solenoid F).out * g) = φ (upperRightHom x * g) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) x
  rw [e, add_comm, AddChar.map_add_eq_mul, mul_assoc, ← map_upper, left]

theorem continuous_out (c : Continuous φ) (g) : Continuous fun x : Solenoid F => φ (upperRightHom x.out * g) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    ((c.comp (continuous_upperRightHom.mul continuous_const)).congr fun x => (apply_out left x g).symm)

theorem integrable_out (c : Continuous φ) [MeasurableSpace (Solenoid F)] [BorelSpace (Solenoid F)] (μ : Measure (Solenoid F))
    [μ.IsAddHaarMeasure] (g) : Integrable (fun x : Solenoid F => φ (upperRightHom x.out * g)) μ :=
  (continuous_out left c g).integrable_of_hasCompactSupport (.of_compactSpace _)

end Automorphic.Example
