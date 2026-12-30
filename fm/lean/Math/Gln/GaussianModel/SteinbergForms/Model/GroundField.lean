import Gln.GaussianModel.SteinbergForms.Model.Scopes
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology
open RankTwoForms (IsPart)
open SteinbergRankThree (RankTest KeepsRanks)

theorem Model.exists_embedding_ultrapower_ultralimit {L L' : Lin} [Tensor L] [Complete L] [Tensor L'] {I : Type} [Countable I] {𝒰 : Ultrafilter I} {N : SubField L} (part : IsPart N)
    (j : SitedFieldEmbedding L (FieldUltrapower 𝒰 L')) : ∃ s : Set (RankTest L'), s.Countable ∧ ∀ {K : Lin} [Tensor K] (x : Point L' K), KeepsRanks (fun X => x X) s →
      ∃ c : PartialFieldEmb N (FieldUltrapower 𝒰 K), ∀ {ι : Type} [Finite ι] (X : L.Sub ι) (Z : I → L'.Sub ι) [HasLim Z], j X = ulim 𝒰 Z → c X = ulim 𝒰 fun i => x (Z i) := by
  obtain ⟨s, c, -, h⟩ := part.exists_countable_rank_conditions
  choose Z lim e using fun t : RankTest L => exists_ultralimit_eq (j t.2.2.2)
  refine ⟨⋃ i, (fun t => ⟨t.1, t.2.1, t.2.2.1, Z t i⟩) '' s, Set.countable_iUnion fun _ => c.image _, fun x k => ?_⟩
  obtain ⟨σ, e⟩ := h (((Point.uprod 𝒰 fun _ => x).comp j.toPoint).toPPoint N) fun t m => by
    change _ ≤ rk ((Point.uprod 𝒰 (fun _ => x) (j t.2.2.2)).map t.2.2.1)
    rw [← j.rk_eq, Hom.map_map, ← e, Point.uprod_ultralimit, ← ultralimit_map₂, ← ultralimit_map₂]
    exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit 𝒰 _) (tendsto_rk_ultralimit 𝒰 _) fun i => k _ (Set.mem_iUnion.2 ⟨i, t, m, rfl⟩)
  exact ⟨σ, fun X Z _ r => (e X).trans ((congrArg (Point.uprod 𝒰 (fun _ => x) ·) r).trans (Point.uprod_ultralimit ..))⟩

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] (𝔰 : Scope C E)
  {T : O.Stretch} {𝒱 : Ultrafilter ℕ}

namespace Scope

def Reduces (𝔊 : GroundField T 𝒱) (γ : C.Z) (c : SitedFieldEmbedding E (FieldUltrapower (hyperfilter ℕ) 𝔊.K)) : Prop :=
  ∀ {ι : Type} [Finite ι] (X : E.Sub ι) (A : ℕ → O.L.Sub ι) [HasLim A], (∀ i, C.N.field (A i)) →
    Tends (hyperfilter ℕ) (fun i : ℕ => γ * C.Z.real (.log (i + 1))) A (𝔰.incl X) → c X = ulim _ fun i => 𝔊.leg C.N (A i)

omit [Datum] in
theorem _root_.SteinbergForms.Model.tendsto_log : Tendsto (fun i : ℕ => Real.log (i + 1)) (hyperfilter ℕ) atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).mono_left Nat.hyperfilter_le_atTop

omit [Datum] in
theorem _root_.SteinbergForms.Model.tendsto_leg {Z : GaussianFoundations.Flow} (γ : Z) : Tendsto (fun i : ℕ => γ * Z.real (.log (i + 1))) (hyperfilter ℕ) (remote Z) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def, Z.pos_mul] using tendsto_atTop_add_const_left _ (Z.pos γ) Model.tendsto_log)

variable (T 𝒱) in
theorem exists_reduces (part : IsPart 𝔰.incl.range) (γ) : ∃ s : Set (RankTest T.L), s.Countable ∧
    ∀ 𝔊 : GroundField T 𝒱, KeepsRanks (fun X => 𝔊.point X) s → ∃ c, 𝔰.Reduces 𝔊 γ c := by
  have t := Model.tendsto_leg γ
  obtain ⟨s, c, h⟩ := Model.exists_embedding_ultrapower_ultralimit part ((PartialFieldEmb.uprod _ fun _ => T.leg C.N).after (Legs.ultra C.N _ _ t).emb fun _ _ X =>
    ⟨_, inferInstance, fun _ => Legs.germ_mem .., Legs.ultralimit_germ t X⟩)
  refine ⟨s, c, fun 𝔊 k => ?_⟩
  obtain ⟨c, h⟩ := h 𝔊.point k
  refine ⟨c.after 𝔰.incl fun _ _ => 𝔰.incl.range_self, fun X A _ m l => ?_⟩
  have : HasLim fun i => T.leg C.N (A i) := .partialFieldEmb_apply _ m
  exact h (𝔰.incl X) (fun i => T.leg C.N (A i)) ((PartialFieldEmb.after_apply ..).trans <| by rw [← l.ultralimit_eq_emb t, PartialFieldEmb.uprod_ultralimit _ m])

variable {𝔰} in
theorem Reduces.twist {𝔊 : GroundField T 𝒱} {γ c} (h : 𝔰.Reduces 𝔊 γ c) (z) : 𝔰.Reduces 𝔊 (z * γ) (c.comp (𝔰.base (1, z))) := fun X A _ m l =>
  h _ A m (by simpa [C.N.act.one_apply (m _), mul_assoc] using Tends.act l (1, z) (.of_forall m))

end Scope
end SteinbergForms
