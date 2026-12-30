import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.HullInvariance
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.Heights

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms.Slopes Filter

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow}

theorem frequently_exists_keepsHeights_embedding (N : Cover Θ Z) : ∃ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃k K : Lin⦄ [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K]
    (𝓔 : Enlargement 𝔽 k K), ∃ (K' : Lin) (_ : World K') (i : SitedFieldEmbedding K K'), (constants K').Swaps ⊤ ∧ KeepsHeights (push 𝓔.old i) ∧
      ∀ (ι : Type) [Finite ι] (X : k.Sub ι), Neutral (i (𝓔.const X)) := by
  refine ((frequently_good N).and_eventually (eventually_isFlat N)).mono fun 𝔽 ⟨good, flat⟩ k K _ _ _ _ _ 𝓔 => ?_
  let V : Padded L := ⟨_, _, inf_le_left, rich_const 𝔽, 𝔽.swaps, height 𝔽, good _⟩
  have swaps := flat.swaps 𝓔
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (x : V.const X) : 𝓔.const.range (𝓔.old X) := 𝓔.eq_const_base x.1 x.2 ▸ 𝓔.const.range_self _
  have r : 𝓔.const.range.Rich :=
    ⟨fun ι _ _ => (𝔽.packings ι).elim fun _ h => ⟨_, RankTwoForms.Change.isPacking_emb 𝓔.old h.2.1 h.1, const h.2⟩, swaps.mono le_rfl le_top⟩
  have : Plenty 𝓔.const.range := ⟨r, fun _ => r.swaps_iff_le_exchangeable.1 swaps trivial⟩
  let j : RankTwoForms.Slopes.Ext V.const V.field 𝓔.const.range := ⟨𝓔.old, V.le, const, fun n => rawHull_small 𝔽 𝓔.old 𝓔.act (fun _ x n => const ⟨x, n⟩)
    (by rintro z _ ⟨X, -, rfl⟩; exact 𝓔.act_const z X) (fun z _ => 𝓔.act_original z) n.1⟩
  let 𝓐 := j.frames V.frames
  let F : SubField K := ⟨𝓐.finiteHeightClass.closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X ⟨c, h⟩ => ⟨c, fun _ _ p q => ((Frames.gauge _ p q).perm g X).trans_le (h p q)⟩⟩
  have dense : ⊤ ≤ F := 𝓔.generate.ge.trans <|
    sup_le (fun _ _ _ c => Class.le_closure _ ⟨0, Frames.le_const _ c⟩) (𝓔.old.range_le.2 fun _ _ _ => Padded.mem_closure j)
  let w := 𝓐.world fun _ _ _ => dense trivial
  have H : 𝓐.Computes := Frames.height_le_iff _
  exact ⟨K, w, .id K, swaps.mono (fun _ _ _ => H.neutral) le_rfl,
    fun _ _ _ x b => have e := V.ht_eq j H x; ⟨e.1.2 b, e.2 (e.1.2 b)⟩, fun _ _ X => H.neutral (𝓔.const.range_self X)⟩

end SteinbergRankThree.Constants.Small
