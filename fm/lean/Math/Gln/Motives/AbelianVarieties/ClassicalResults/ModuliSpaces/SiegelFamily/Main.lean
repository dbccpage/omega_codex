import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SmoothIrreducible
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.MultiplicationFormula
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.LevelSix
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.TranslatesGenerate
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.KoizumiNormalGeneration
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Lefschetz
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Chow
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.AdditionFormulas
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.EmbeddedTorusParameter
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.RegularMapMorphism
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.ClosedImage
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.DifferenceMorphism
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.GroupLaw
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Uniformisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.FramedAbelianVariety
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Main

namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian

theorem cited_holds : Cv.CitedThetaStatements := ⟨appellHumbertInputs_holds, AppellHumbert₂.isTheta, series_holds, basis_holds, period⟩
theorem normal_holds : ANormal :=
  aNormal basis_holds (Cv.kBase_of cited_holds Cv.kProduct_of) (Cv.kSum_of cited_holds Cv.kProduct_of)
theorem lefschetz_holds : ALefschetz := aLefschetz appellHumbertInputs_holds series_holds noBase_holds normal_holds
theorem siegelFamily_member_holds : GoodLevelThreeParametersRealised := an complexMultiplicationInputs_holds₂ points_holds series_holds hom_holds
  (aChow series_holds basis_holds noBase_holds normal_holds lefschetz_holds)
  (aSub series_holds basis_holds noBase_holds normal_holds) (aFrame series_holds basis_holds period lefschetz_holds)
  (sImage VersalFamily.coords) (sGroup (sSub VersalFamily.coords (sMor VersalFamily.coords))) sUnif
  (sFramed AppellHumbert₂.line AppellHumbert₂.unif AppellHumbert₂.stFunctor AppellHumbert₂.stSections AppellHumbert₂.stKernelIs AppellHumbert₂.stCount VersalFamily.coords VersalFamily.open_holds)
theorem principal_torus_mem_family : PrincipalTorusInLevelThreeFamily := principal_torus_mem_family_of_period AppellHumbert₂.symplectic period siegelFamily_member_holds

variable {ℓ : ℕ} [Fact ℓ.Prime] (W : VersalFamily.Witness ℓ 3)

theorem witness_torus {g : ℕ} (Ω : AppellHumbert₂.Period g) (h : AppellHumbert₂.Principal Ω) :
    ∃ (z : Pts (W.family g)) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (L : AppellHumbert₂.E g ≃ₗᵢ[ℂ] AppellHumbert₂.E g), IsUnit T ∧
      ∀ a, chg ((W.family g).period z) T a = L (Ω a) := by
  obtain ⟨Φ, ⟨L⟩⟩ := frames_holds ℓ g 3 _ _ _ (W.D g) (by norm_num) W.sign
  exact principal_torus_mem_family ℓ g 3 _ _ _ _ Φ (W.versal g) L rfl Ω h

theorem witness_nonempty (g : ℕ) : Nonempty (Pts (W.family g)) := by
  obtain ⟨Φ, ⟨L⟩⟩ := frames_holds ℓ g 3 _ _ _ (W.D g) (by norm_num) W.sign
  let e : Fin ((W.D g).family.n + 1) ≃ (Fin g → Fin 3) := Fintype.equivOfCardEq (by simpa using Φ.card)
  let τ : sym g := ⟨fun i j => if i = j then Complex.I else 0, fun i j => by simp [eq_comm]⟩
  have hτ : τ ∈ siegel g := fun a ha => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have : ∀ i, ∑ j, a i * (τ.1 i j).im * a j = a i * a i := fun i => by simp [τ, apply_ite Complex.im]
    simp only [this]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  obtain ⟨z, -⟩ := siegelFamily_member_holds ℓ g 3 _ _ _ _ Φ (W.versal g) L rfl (τ, 0, Pi.basisFun ℂ _ ∘ e)
    ⟨hτ, (Pi.basisFun ℂ _).linearIndependent.comp e e.injective⟩
  exact ⟨z⟩

theorem witness_level {g : ℕ} (hg : 0 < g) : Family.Level (W.family g) :=
  witness_level_of W (by norm_num) hg (witness_nonempty W g)

end AbelianMotives.ClassicalResults₂.SiegelFamily
