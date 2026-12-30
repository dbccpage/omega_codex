import Gln.Reciprocity.FontaineMazur.Model.Tower.Depths
import Gln.Reciprocity.FontaineMazur.Model.Tower.Extension
import Gln.Reciprocity.FontaineMazur.Model.Tower.Restriction

theorem FontaineMazurTheory.Model.nonempty_tower : Nonempty Tower := by
  obtain ⟨F, _, _, emb, Y, good, h⟩ := exists_models (AlgebraicClosure ℚ) (AlgebraicClosure.isAlgebraic ℚ)
  let T : FieldTower := ⟨F, emb, fun σ => (h σ).elim fun _ h => h.2.mono fun _ => .imp fun _ => And.left⟩
  obtain ⟨D⟩ := T.nonempty_depths
  exact ⟨T, D, Y, good, fun σ => (h σ).imp fun _ h =>
    ⟨h.1, h.2.mono fun _ => .imp fun _ => And.imp_right nonempty_extension⟩⟩
