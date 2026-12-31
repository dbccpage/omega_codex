import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.ExchangeAutomorphism

noncomputable section
namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι]

open Nullstellensatz.Constants

theorem generator_definedOver_range (a) : old R.emb.range (R.gen a) := exchangeable_of_dist_turn_perm_lt fun g ε p => by
  obtain ⟨_, ⟨Θ, -, rfl⟩, d⟩ := (R.reader a).exists_swap (k := j.range) (rich_top.image j)
    ⟨fun _ => ⟨_, trivial, rfl⟩, fun _ => ⟨_, trivial, rfl⟩⟩ g (half_pos p)
  have e {L : Lin} (Θ) (X : L.Sub Unit) : turn Θ X = Θ.relImage X := by ext; simp [mem_turn, Unique.forall_iff, Lin.Sub.Rel]
  simp only [e] at d ⊢
  exact ⟨R.emb Θ, ⟨_, trivial, rfl⟩, (((((R.hasValue a).comap _).inf (R.under.hasValue (j Θ))).map _).dist_le ((R.hasValue a).copy g)
    (.of_forall (Quotient.ind fun x => d x.1.1⁻¹ x.2))).trans_lt (half_lt_self p)⟩

theorem field_le_range_subfield : R.field ≤ old R.emb.range := SubField.adjoin_le.2 ⟨Nullstellensatz.Constants.le_baseConstantPart, R.generator_definedOver_range⟩

theorem swaps : R.emb.range.Swaps R.field := fun g _ c f _ _ X x _ p =>
  let ⟨Θ, m, o, k, d⟩ := (rich_top.image R.emb).exists_swap_family (X := fun _ : Unit => X) (fun _ => R.field_le_range_subfield x) g c f p
  ⟨Θ, m, o, k, d ()⟩

end SteinbergRankThree.GenericPointFieldData
