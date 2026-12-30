import Gln.Reciprocity.FontaineMazur.BaseCurve.LimitConstruction
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Main
import Gln.Reciprocity.FontaineMazur.Gaussian.Main

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {G : Ground Λ}

theorem FirstCurve.Stairs.exists_baseCurve {P : PrimeDepths Λ} (S : Stairs G.toBundle P) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasBaseCurve (P.map φ) := by
  obtain ⟨_, _, _, later, _, first⟩ := S.exists_firstCurve
  obtain ⟨_, _, _, sub_le_comap_act, curve⟩ := first.exists_baseCurve
  exact ⟨_, _, _, later.trans sub_le_comap_act, curve⟩

theorem Ground.ReceivesAll.exists_baseCurve {V : Places Λ} (h : G.ReceivesAll V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasBaseCurve (V.primes.map φ) := by
  obtain ⟨_, _, _, later, ⟨S⟩⟩ := Gaussian.exists_stairs h
  obtain ⟨_, _, _, sub_le_comap_act, curve⟩ := S.exists_baseCurve
  exact ⟨_, _, _, later.trans sub_le_comap_act, curve⟩

end FontaineMazurTheory
