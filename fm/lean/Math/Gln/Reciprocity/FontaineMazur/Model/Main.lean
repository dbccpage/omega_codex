import Gln.Reciprocity.FontaineMazur.Model.System
import Gln.Reciprocity.FontaineMazur.Model.Tower.Main

namespace FontaineMazurTheory

theorem exists_firstGround :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (V : Places Λ), Nonempty (Registers G) ∧ G.ReceivesAll V := by
  obtain ⟨T⟩ := Model.nonempty_tower
  obtain ⟨Λ, G, _, φ, ⟨J⟩⟩ := T.exists_realises
  refine ⟨Λ, G, T.places.map φ, ?_, fun F _ _ σ => ?_⟩
  · obtain ⟨X, -, ⟨R⟩⟩ := T.exists_isGood_towerReading (Rat.castHom _)
    exact ⟨J.registers R⟩
  · obtain ⟨X, -, ⟨R⟩⟩ := T.exists_isGood_towerReading σ
    exact ⟨⟨X⟩, ⟨Model.ReceivesFamilies.toReceives (X := ⟨X⟩) (J.families R)⟩⟩

end FontaineMazurTheory
