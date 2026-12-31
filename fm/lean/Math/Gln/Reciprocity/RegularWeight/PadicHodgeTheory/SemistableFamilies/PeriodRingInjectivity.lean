import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients

open scoped TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.PeriodRingInclusion
open PadicHodge PadicHodge.W PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ext_emb {E E' : PadicCoeffField p} (h : E ≤ E') (σ : Sg E) :
    ∃ τ : Sg E', τ.comp (IntermediateField.inclusion h) = σ := by
  refine ⟨(σ.liftNormal (Qp p)).comp E'.val, AlgHom.ext fun x => ?_⟩
  have := AlgHom.liftNormal_commutes σ (Qp p) x
  simpa using this

theorem periodRing_inclusion_injective {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') :
    Function.Injective (mx (inc h)).B := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => bmaxToDeRham_injective (integers_isCoefficientRing E) ?_
  rw [map_zero]
  refine deRhamProj_ext fun σ => ?_
  obtain ⟨τ, rfl⟩ := ext_emb h σ
  rw [← deRhamProj_coeffInclusion, map_zero]
  have := io_naturality (integers_isCoefficientRing E) (integers_isCoefficientRing E') (mx (inc h)) (fun _ h => h) b
  rw [hb, map_zero] at this
  exact (congrArg (piD τ) this).symm.trans (map_zero _)

end
end SemistableCompatibility.PeriodRingInclusion
