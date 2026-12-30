import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Divisors
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Main

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem eventually_twists {F : Type} [Field F] [NumberField F] {A : Artin Z F} {div} (𝒜 : Arithmetic N A div) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃K : Lin⦄ [World K] ⦃j : PartialFieldEmb 𝔽.field K⦄, (constants K).Swaps ⊤ → KeepsHeights j →
      ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (φ : SitedFieldEmbedding K L') (D : PrimeDivisors L' (Option (Place F))),
        KeepsHeights (φ.toPartialFieldEmb ⊤) ∧ ∀ᶠ p in cofinite, Carries (push j φ) ((Module.finrank ℚ F : ℝ) • div p) (D.div (some p)) := by
  obtain ⟨J, disjoint, image⟩ := HasImages.out 𝒜
  have := Maass.Legs.countable_place (F := F)
  have := infinite_place F
  filter_upwards [eventually_countable_forall.2 fun p => eventually_imp_distrib_left.2
    (Images.eventually_isImage (N := N) (V := (Module.finrank ℚ F : ℝ) • div p) (J := J p))] with 𝔽 h K _ j swaps keeps
  exact exists_twists 𝔽.packings 𝔽.swaps (hasSwaps_of_swaps swaps) keeps disjoint (image.mono h)

end SteinbergRankThree.Constants.Small
