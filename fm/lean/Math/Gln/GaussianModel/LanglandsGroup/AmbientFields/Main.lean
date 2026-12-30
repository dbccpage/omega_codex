import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.LanglandsGroup.AmbientFields.ImagesOfPrimes
import Gln.GaussianModel.LanglandsGroup.AmbientFields.RationalPoint
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.PrimeImages

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter SteinbergRankThree.Constants SteinbergRankThree.Constants.Small
open SteinbergRankThree (SmallField)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow}

theorem HostFields.eventually_theta (N : Cover Θ Z) (theta : ∀ t, finitary (Θ.A t)) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃K : Lin⦄ [World K] ⦃j : PartialFieldEmb 𝔽.field K⦄, (constants K).Swaps ⊤ → KeepsHeights j →
      ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (φ : SitedFieldEmbedding K L') (Θ' : Integers.Theta L'),
        KeepsHeights (φ.toPartialFieldEmb ⊤) ∧ ∀ t, Θ'.A t = φ (j (Θ.A t)) := by
  obtain ⟨J, disjoint, image⟩ := HostFields.exists_images N
  filter_upwards [eventually_countable_forall.2 fun p => eventually_imp_distrib_left.2
    (Small.Images.eventually_isImage (N := N) (V := Θ.primes.div p) (J := J p)), eventually_isCover N theta] with 𝔽 h cover K _ j swaps keeps
  obtain ⟨L', _, _, φ, D, heights, carries⟩ := exists_twists 𝔽.packings 𝔽.swaps (hasSwaps_of_swaps swaps) keeps disjoint (image.mono h)
  obtain ⟨Θ', e⟩ := HostFields.exists_theta (j := push j φ) (D := ⟨fun p => D.div (some p), fun _ => D.div_nonneg _, fun _ => D.divisorDegree_div _,
    fun ne => D.div_inf (by simpa)⟩) (fun _ _ _ x b => (heights trivial (keeps x b).1).imp_right (·.trans (keeps x b).2)) cover.theta carries
  exact ⟨L', _, ‹_›, φ, Θ', heights, e⟩

variable [CountablyMany]

theorem frequently_exists_hostField_of_enlargement (N : Cover Θ Z) (theta : ∀ t, finitary (Θ.A t)) :
    ∃ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃k K : Lin⦄ [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] (𝓔 : Small.Enlargement 𝔽 k K),
      ∃ (H : Host 𝔽) (i : SitedFieldEmbedding K H.L), ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : k.Sub ι, Neutral (i (𝓔.const X))) ∧ ∀ X : L.Sub ι, H.emb X = i (𝓔.old X) := by
  refine (frequently_exists_keepsHeights_embedding N).mp ?_
  filter_upwards [eventually_isFlat N, eventually_isCover N theta, HostFields.eventually_theta N theta] with 𝔽 flat cover twists world k K _ _ _ _ _ 𝓔
  obtain ⟨K', _, i, swaps, keeps, const⟩ := world 𝓔
  obtain ⟨L', _, _, φ, Θ', heights, eq⟩ := twists swaps keeps
  have neutral {ι : Type} [Finite ι] (X : k.Sub ι) : Neutral (φ (i (𝓔.const X))) := (heights trivial (const ι X).1).imp_right (·.trans (const ι X).2)
  have h : KeepsTheta (push 𝓔.old (φ.comp i)) Θ' := ⟨cover, flat, eq, fun x n => by rw [push_apply, 𝓔.eq_const_base x n]; exact neutral _⟩
  obtain ⟨Z', N', absolute⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨⟨Y, M⟩, le⟩ := h.eventually_le.exists
  obtain ⟨f, e⟩ := h.exists_extends (N' := N') (le.trans (IsClosure.le absolute ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨M.galExt⟩⟩))
  exact ⟨⟨L', Θ', Z', N', absolute, _, f, e, fun _ _ _ x b => (heights trivial (keeps x b).1).imp_right (·.trans (keeps x b).2)⟩, φ.comp i,
    fun _ _ => ⟨neutral, fun _ => rfl⟩⟩

instance : HasNeutralRetraction where
  host {_ _ _ _ _ N} _ theta := ((frequently_exists_hostField_of_enlargement N theta).and_eventually (eventually_isFlat N)).mono fun 𝔽 ⟨host, flat⟩ k _ _ _ ξ => by
    obtain ⟨K, _, _, 𝓔, base⟩ := flat.exists_enlargement ξ
    obtain ⟨H, i, h⟩ := host 𝓔
    exact ⟨H, i.comp 𝓔.const, fun ι _ => ⟨(@h ι _).1, fun X x n => by rw [(@h ι _).2, 𝓔.eq_const_base x n, base x n]; rfl⟩⟩
  point := HostFields.exists_point

end LanglandsGroupTheory
