import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrixLemmas
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {H : Subgroup (PadicHodge.Γ p)} {L : PadicHodge.LRep p r}

theorem DeR.isRepL (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (op : IsOpen (H : Set (PadicHodge.Γ p))) : PadicHodge.IsRepL H L :=
  ⟨op, h.mul, h.continuousOn (continuous_algebraMap _ _)⟩

theorem DeR.adm (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (f : PadicHodge.BdR p ≃+* FontaineMazurTheory.DeRhamPeriods p)
    (linear : ∀ c : ℤ_[p], f (algebraMap _ _ c) = algebraMap ℚ_[p] _ c) (moves : ∀ g x, f (PadicHodge.σD g x) = action g (f x)) : PadicHodge.Adm PadicHodge.σD H L := by
  obtain ⟨d, R, R', π, s, -, adm, one, comm, -⟩ := h
  obtain ⟨W, hW⟩ := DeR.exists_gl (k := PadicHodge.Qp p) f linear PadicHodge.σD moves (adm.quot one fun g hg => (comm g hg).2)
  refine ⟨W, fun g hg => ?_⟩
  rw [PadicHodge.act, (comm g hg).1]
  exact hW g hg

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
