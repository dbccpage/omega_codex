import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanParameters.SumsTensorsSymmetricPowers

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.Place.Hodge
open AdmissibleField.In (atEm)

theorem complexCharacter_eq_zpow_mul_star_zpow (p q : ℤ) {z : ℂ} (hz : z ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter (q - p) (-((p : ℂ) + q) / 2) z = z ^ (-p) * star z ^ (-q) := by
  have n : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have s : star z = ‖z‖ * ‖z‖ / z := by rw [eq_div_iff hz, ← sq]; exact Complex.conj_mul' z
  have a (m : ℤ) := zpow_ne_zero m n
  have b (m : ℤ) := zpow_ne_zero m hz
  rw [ArchimedeanLanglandsParameter.complexQuasiCharacter, show 2 * (-((p : ℂ) + q) / 2) = (-(p + q) : ℤ) by push_cast; ring, Complex.cpow_intCast, s]
  simp only [div_zpow, zpow_sub₀ hz, zpow_sub₀ n, zpow_neg, zpow_add₀ n, mul_zpow]
  field_simp [a, b]

theorem isHodgeBasis_iff {Γ : Subgroup (Quaternion ℝ)ˣ} {r : ℕ} {a : Representation ℂ Γ (Fin r → ℂ)} {b p q} :
    IsHodgeBasis a b p q ↔ ∀ (x : Γ) (z : ℂ) i, x.1.val = z → a x (b i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (q i - p i) (-((p i : ℂ) + q i) / 2) z • b i :=
  forall₂_congr fun x _ => forall_comm.trans (forall₂_congr fun _ e => by rw [complexCharacter_eq_zpow_mul_star_zpow _ _ fun o => x.1.ne_zero (e.trans (congrArg _ o))])

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] {r : ℕ} {τ : F →+* ℂ}

theorem atEm_eq {t : k →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin r → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (h : AutomorphicRepComparison.InfPar t a φ) {b : Module.Basis (Fin r) ℂ (Fin r → ℂ)} {l : Fin r → ℤ} {u : Fin r → ℂ}
    (d : ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) i, x.1.val = z → a x (b i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z • b i) : atEm φ t = Finset.univ.val.map fun i => (l i, u i) :=
  ArchimedeanWeilGroup.WeilRepDeterminant.param_eq_weights_of_trace_eq ArchimedeanWeilGroup.w5 a b l u d _ fun x c => (((ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.inf_iff a φ).1 h).2 x).trans (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.classFunction_eq_complexTrace t φ c)

theorem atEm_hodge [NumberField F] {σ : k ≃+* F} {ψ : AutomorphicRepresentation.Fam F r} {A : AutomorphicTensorProduct.Isob k} (h : Model.Has σ ψ A) {b p q} (d : IsHodgeBasis (ψ.inf τ) b p q) :
    atEm (Model.family A) (τ.comp σ.toRingHom) = Finset.univ.val.map fun i => (q i - p i, -((p i : ℂ) + q i) / 2) :=
  atEm_eq (h.2 τ) (isHodgeBasis_iff.1 d)

theorem exists_under {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (τ : F →+* ℂ) : ∃ e, under ι e = τ :=
  ⟨ι.symm.toRingHom.comp (ComplexEmbedding.lift _ τ), RingHom.ext fun a => (ι.apply_symm_apply _).trans (ComplexEmbedding.lift_algebraMap_apply _ τ a)⟩

end MainClauses.ArithmeticGeometry.Place.Hodge
