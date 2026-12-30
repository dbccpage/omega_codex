import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.FirstCurve
import Gln.Reciprocity.FontaineMazur.BaseCurve.Main02

namespace FontaineMazurTheory.FirstCurve

theorem Stairs.exists_firstCurve {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (T : Stairs G.toBundle P) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      ∃ S : (ℝ → ℝ) → G'.Sub, BaseCurve.IsFirstCurve (P.map φ) (1 / 10) 1 S := by
  obtain ⟨T'⟩ := T.dual G.dual.toDual
  obtain ⟨c, ⟨X⟩⟩ := T'.exists_roughJets
  exact X.exists_firstCurve G.dual

end FontaineMazurTheory.FirstCurve
