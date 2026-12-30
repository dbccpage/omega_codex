import Gln.Reciprocity.FontaineMazur.Local.Towers.Main
import Gln.Reciprocity.FontaineMazur.Windows.LimitsAndExtensions

namespace FontaineMazurTheory.Local

theorem exists_galoisTower_hasWindows (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (_ : G.SplitPlaces) (K : Type) (_ : Group K) (_ : TowerGroup K)
      (T : Tower K Ω G) (M : Window.Models), T.rank = 0 ∧ T.bad = ∅ ∧ Window.HasWindows G T.places M := by
  obtain ⟨_, _, _, _, M, receives, windows⟩ := Window.exists_hasWindows
  obtain ⟨_, G, _, _, later, curves⟩ := exists_ground_hasLevelCurves Ω receives
  obtain ⟨_, windows⟩ := windows.hasWindows_of_iteratedLimit later
  obtain ⟨Λ', G', _, e, split, -⟩ := G.exists_extension_splitPlaces
  obtain ⟨registers, _⟩ := e.exists_keepsRegisters
  obtain ⟨K, _, _, T, rank, bad, places, -⟩ := (curves.extension e).exists_tower
  exact ⟨Λ', G', registers, split, K, _, _, T, M, rank, bad, places ▸ windows.extension e⟩

end FontaineMazurTheory.Local
