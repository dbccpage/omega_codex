import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergForms.ConstantLabels.DescentToConstants
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Transport

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers RankTwoForms SteinbergRankThree MeasureTheory

variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : GroundField S 𝒱) (Γ : Type) [Group Γ] [Countable Γ] {H : Type} [MulAction Γ H]
  [MeasureSpace H] [RamanujanBound.IsAdelic Γ H] [SMulInvariantMeasure Γ H volume] {Z₀ : Set H}

theorem exists_constLabel {K : Lin} [Tensor K] [ValuedField K] (e : PartialFieldEmb (constants O.L) K)
    (trivialValuation : ∀ X : O.L.Sub (Unit ⊕ Unit), Neutral X → ValuedField.test 1 .fst (e X) = rk (X.map .fst))
    (m : MeasurableSet Z₀) (pos : volume Z₀ ≠ 0) (fin : volume Z₀ ≠ ⊤) : ∃ 𝓛 : ConstLabel K Γ Z₀, 𝓛.LiesOverSubfield e.range := by
  obtain ⟨𝓛, S, c, h⟩ := Labels.exists_neutral O.L Γ m pos fin
  have g := 𝓛.graph_pmap e.toPartialRankEmbedding fun i => (h i).1
  refine ⟨(𝓛.pmap e.toPartialRankEmbedding fun i => (h i).1).toConst c (fun i => ?_) fun i => Labels.divisible_of_test ?_,
    fun Z => ⟨_, (h (.inl Z)).1, (g (.inl Z)).symm⟩, fun γ => ⟨_, (h (.inr γ)).1, (g (.inr γ)).symm⟩⟩ <;> rw [g]
  exacts [e.on (h i).1 (h i).2, (trivialValuation _ (h i).1).trans (by simp)]

namespace GroundField

theorem exists_label (m : MeasurableSet Z₀) (pos : volume Z₀ ≠ 0) (fin : volume Z₀ ≠ ⊤) : ∃ 𝓛 : ConstLabel 𝔊.K Γ Z₀, 𝓛.LiesOverSubfield 𝔊.const.range :=
  exists_constLabel Γ 𝔊.const (fun _ h => 𝔊.test_const _ h one_pos) m pos fin

instance : HasLabels 𝔊.K := ⟨fun Γ _ _ _ _ _ _ _ _ m pos fin => (𝔊.exists_label Γ m pos fin).nonempty⟩

end GroundField
end SteinbergForms
