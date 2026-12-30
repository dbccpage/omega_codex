import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation.Main

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

theorem exists_trivial (κ : Lin) [Tensor κ] [Complete κ] [IsRich κ] : ∃ (L : Lin) (_ : Tensor L) (_ : ValuedField L) (j : SitedFieldEmbedding κ L),
    ∀ {ι : Type} [Finite ι] (X Y : κ.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y) :=
  let ⟨L, _, _, j, c⟩ := Trivial.exists_valued κ
  ⟨L, _, ‹_›, j, fun X Y => by rw [Hom.map_sup]; exact red_sup_const (c X) (c Y)⟩

end SteinbergRankThree.Gauss
