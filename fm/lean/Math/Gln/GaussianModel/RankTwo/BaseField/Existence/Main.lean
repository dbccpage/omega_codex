import Gln.GaussianModel.RankTwo.BaseField.OverClassField
import Gln.GaussianModel.RankTwo.Square.Kernels.Existence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces
import Gln.GaussianModel.MaassForms.HardSubspace.Existence

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Maass.HardSubspace₂ RayClassTheory

theorem exists_baseField (h : datum.HasBase) : ∃ (τ : Scale) (L : Lin) (_ : World L) (_ : GaussianFoundations.Integers.Large L) (W : AllFields τ L) (G : RayClassTheory.Ground W)
    (B : datum.Base (primeDiv W datum.emb)) (Θ : RankTwoForms.Integers.Theta L) (Q : Square Θ), B.Gives Θ ∧ Q.O.old = G.Θ ∧ Q.O.div = primeDiv W datum.emb ∧ Q.Swaps ∧
      HardSubspaces (constants L) ∧ Hybrid.Strong (constants L).lin ∧ Maass.Legs.HasPatterns L ∧ Motives.HasReadings L := by
  obtain ⟨τ, L₀, _, W, G, B, swaps, readings, sep⟩ := h
  obtain ⟨Θ, gives⟩ := B.exists_gives
  obtain ⟨L₁, _, φ, -, _⟩ := GaussianFoundations.Large.exists_large G.Θ.primes swaps
  obtain ⟨O, old, div⟩ := (gives.map φ).exists_over (G.map φ)
  obtain ⟨L, _, ψ, k, large, Q, q, e⟩ := O.exists_square
  let χ := ψ.comp φ
  obtain ⟨i, -⟩ := (constants L).incl.exists_lift (χ.toFieldEmbedding.comp (constants L₀).incl) (by
    simp only [Galois.SubField.range_incl]; exact fun _ _ X => χ.neutral_iff.2 ((constants L₀).incl_mem X))
  have hard : HardSubspaces (constants L₀) := Separating.hardSubspaces sep (hasPackings le_rfl) (halves W.rat)
  have strong : Hybrid.Strong (constants L₀).lin := Hybrid.strong_of_separating sep (hasPackings le_rfl) (halves W.rat)
  exact ⟨τ, L, _, large, _, (G.map φ).map ψ, _, _, Q, (gives.map φ).map ψ, e ▸ congr(($old).map ψ.weak), e ▸ congr(fun 𝔭 => ψ.div ($div 𝔭)), q,
    fun A => (hard A).map (·.map i), strong.map i, Maass.Legs.hasPatterns_of_hasReadings χ.toEmb fun _ => χ.neutral_iff.2,
    Motives.ChargedBitReadingsExist.emb χ.toEmb χ.map_perm χ.neutral_iff.2 readings⟩

end RankTwoForms
