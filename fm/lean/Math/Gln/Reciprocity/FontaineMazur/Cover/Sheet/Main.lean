import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Tower
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem exists_weakCurve (base : G.HasBaseCurve P) (marks : G.HasMarks V Set.univ) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ HasWeakCurve G' (V.map φ) := by
  obtain ⟨_, _, _, tower⟩ := Sheet.exists_tower base marks
  exact tower.exists_weakCurve

end FontaineMazurTheory.Cover
