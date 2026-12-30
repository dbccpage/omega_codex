import Gln.Reciprocity.FontaineMazur.GrowingRank.LatticeLength
import Gln.Reciprocity.FontaineMazur.Model.System
import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.Main

noncomputable section

namespace FontaineMazurTheory.Model

theorem Tower.exists_formats (T : Tower) : ∃ (G : Ground T.Λ) (_ : G.Perms) (J : Realises T G (.id _)),
    ∀ {F : Type} [Field F] [NumberField F] {σ : F →+* AlgebraicClosure ℚ} {X : AdelicModel F} (R : TowerReading T σ X),
      ∃ Φ : Formats G ((T.places.map (.id _)).field σ), ∀ {α : ℝ → Type} [∀ h, Fintype (α h)]
        (p : ∀ h, Format.Placement (α h)), Nonempty (Φ.Beside (J.families R) p) := by
  obtain ⟨G, perms, ⟨Q⟩⟩ := (Classical.arbitrary (Format.Wide T)).exists_ground
  exact ⟨G, perms, Format.Wide.realises Q, fun R => ⟨Format.Wide.formats R Q, fun p => Format.Wide.nonempty_beside R p Q⟩⟩

end FontaineMazurTheory.Model
