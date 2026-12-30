import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AnomaliesEqualLegs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs

namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand FarHeightComposite

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem agrees_map (𝓖 : Setting L n) {ψ} {x : ℕ → Auto L} {σ : PartialFieldEmb (legField L n) _} (m : ∀ i, legField L n (x i).1.graph)
    (a : Sht.IsUnitOf atTop (fun i => (matrixClass (x i)).map σ) ψ) : ∃ y, 𝓖.isUnits.Agrees ψ y ∧ ∀ i, (y i).1.graph = σ (x i).1.graph := by
  simp only [InvertibleMatrixClass.map_matrixClass σ (m _)] at a
  exact ⟨_, forall_heights.2 fun s m => s.agree_of_gap ((a s.isFar).mono_left Nat.hyperfilter_le_atTop) ((𝓖.agrees m _).mono_left Nat.hyperfilter_le_atTop),
    fun i => Auto.graph_map σ.toPHom (m i)⟩

theorem shares_anomaly [Subsingleton (NumberField.InfinitePlace (Fld n))] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) {Ω : Lin} [Tensor Ω]
    {σ : SitedFieldEmbedding (Sht (matrices L) n) Ω} {τ : SitedFieldEmbedding (Sht (matrices L) (base n)) Ω}
    (e : ∀ Z : L.Sub (Unit ⊕ Unit), legField L n Z → σ (Sht.leg₁ L n Z) = τ (Sht.leg₁ L (base n) Z) ∧ σ (Sht.leg₂ L n Z) = τ (Sht.leg₂ L (base n) Z))
    (a : (Fld n)ˣ) : letI Same ψ χ := ∃ x y, 𝓖.isUnits.Agrees ψ x ∧ 𝓗.isUnits.Agrees χ y ∧ ∀ i, σ (x i).1.graph = τ (y i).1.graph
    Same (anomalyExponent a) (anomalyExponent (n := base n) a) ∧ Same (anomalyExponent a).exponentFieldMirror (anomalyExponent (n := base n) a).exponentFieldMirror := by
  obtain ⟨x, h⟩ := exists_imitates L (Base.isRound a.1)
  obtain ⟨x, rfl⟩ : ∃ y : ℕ → Auto L, (fun i => matrixClass (y i)) = x := ⟨fun i => (x i).rep, by simp⟩
  have m (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (h.1 i)
  have k := h.base
  have m' (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (k.1 i)
  constructor
  · obtain ⟨y, p, u⟩ := agrees_map 𝓖 m h.isUnitOf_first
    obtain ⟨z, q, v⟩ := agrees_map 𝓗 m' k.isUnitOf_first
    exact ⟨y, z, p, q, fun i => by rw [u, v, (e _ (m i)).1]⟩
  · obtain ⟨y, p, u⟩ := agrees_map 𝓖 m h.isUnitOf_second
    obtain ⟨z, q, v⟩ := agrees_map 𝓗 m' k.isUnitOf_second
    exact ⟨y, z, p, q, fun i => by rw [u, v, (e _ (m i)).2]⟩

end FormsAsCovers.Graph.JointVariety
