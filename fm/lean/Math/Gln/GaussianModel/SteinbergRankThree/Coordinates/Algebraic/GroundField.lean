import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.FaithfulAction
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Labels

namespace SteinbergRankThree
open Maass Half Coordinates MeasureTheory Set

theorem exists_open_window {H : Type} [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [Nonempty H] [MeasureSpace H] [OpensMeasurableSpace H]
    [(volume : Measure H).IsOpenPosMeasure] {B : Set H} (c : IsCompact B) : ∃ Z, IsOpen Z ∧ Z.Nonempty ∧ IsWindow Z ∧ B ⊆ Z := by
  obtain ⟨Z, o, s, b⟩ := exists_isOpen_superset_and_isCompact_closure (c.insert (Classical.arbitrary H))
  have n := (insert_nonempty ..).mono s
  exact ⟨Z, o, n, ⟨o.measurableSet, b, o.measure_ne_zero _ n⟩, (subset_insert ..).trans s⟩

namespace Ground
variable [Datum] {O : Origin} {T : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : Ground T 𝒱)

theorem exists_baseLabel {B : Set G} (c : IsCompact B) : ∃ L : Lam.Label 𝔊.K Hs Γ G, B ⊆ L.window :=
  let ⟨_, o, n, w, s⟩ := exists_open_window c
  ⟨.of (𝔊.labels _ (LeafTransversalData.base_separates w)).some o w.bounded n, s⟩

theorem exists_affineLabel {B : Set AffineTransversal} (c : IsCompact B) : ∃ L : Lam.Label 𝔊.K AffineLeaf Aff AffineTransversal, B ⊆ L.window :=
  let ⟨_, o, n, w, s⟩ := exists_open_window c
  ⟨.of (𝔊.labels _ (LeafTransversalData.affine_separates w)).some o w.bounded n, s⟩

theorem presents (S : Surface 𝔊.K 𝔾 Lam.Point) (f : Lam.frames 𝔊.K ⊆ S.frames) : Presents S :=
  let ⟨L, m⟩ := 𝔊.exists_baseLabel (isCompact_singleton (x := 1))
  Coordinates.presents S f L (m rfl) fun _ => 𝔊.exists_affineLabel

end Ground
end SteinbergRankThree
