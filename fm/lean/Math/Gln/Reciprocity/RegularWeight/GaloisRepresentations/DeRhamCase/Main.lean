import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.GridArithmetic

open AutomorphicRepresentationsGL (Cusp)

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairPreparation

theorem deRhamAuxiliaryFormFromTensorForm_holds : DeRhamAuxiliaryFormFromTensorForm := by
  intro i p n _ ι K Y Y' μ r D L₂ M₁ M _ _ _ _ _ σ₁₂ σ₂₂ κ J _ e τ P L₃ _ _ _ σ₁₃ σ₂₃ e' Ψ α hr f₂ ps ext mv f₃ aΨ
    aα str fr
  have H : DeRhamUninductionHyp.Hy ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ τ P L₃ σ₁₃ σ₂₃ e' Ψ α :=
    ⟨i, hr, f₂, ps, ext, mv, f₃, aΨ, aα, str, fr⟩
  obtain ⟨β, mt, hsum⟩ := DeRhamUninduction.un H
  obtain ⟨alg, reg⟩ := DeRhamUninducedRegular.ar H β hsum
  obtain ⟨sw, ws⟩ := DeRhamUninducedWeightSum.sum H
  have ee : e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) + (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) = e' := by ring
  refine ⟨e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)),
    ⟨?_, ⟨α, aα⟩, UninducedDeRham.dr H, str, fr, sw, β, ?_, ?_, reg, ?_⟩⟩
  · exact Nat.mul_pos (DeRhamUninduction.d_pos ps) (by have := ps.m2; omega)
  · rw [ee]; exact mt
  · rw [ee]; exact alg
  · intro j
    rw [hsum j, ws j, ee]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairPreparation
