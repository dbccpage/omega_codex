import Gln.GaussianModel.LanglandsGroup.Models.Transfer
import Gln.GaussianModel.LanglandsGroup.Models.GL2
import Gln.GaussianModel.LanglandsGroup.Models.GL3
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Main
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Main
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Main

namespace LanglandsGroupTheory.Equipped
open GaussianFoundations GaussianFoundations.Integers Statement

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] {L : Lin} [World L]
  [large : Integers.Large L] (h : Equipped L) (Θ : Integers.Theta L) {E : Type} [Field E] [NumberField E] {α : Ideles.Place E → Multiset ℂ}
include h

theorem of_origins (k : ∀ O : SteinbergRankThree.Origin, Represents O.codes.Θ α) : Represents Θ α :=
  have ⟨O, copy⟩ := h.exists_origin large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ α) (k O))).represents h.hard Θ

theorem motive (m : IsMotive α) : Represents Θ α := h.of_origins Θ fun O => represents_motive O.codes m

theorem character (c : IsCharacter α) : Represents Θ α :=
  h.of_origins Θ fun O => represents_character (hasClassFields_ground O.codes (Classical.arbitrary _)) c

theorem cuspForm : IsCuspForm α → Represents Θ α := by
  rintro ⟨f, rfl⟩
  refine Reaches.represents ((h.reaches_traces f).mono ?_) h.hard Θ
  rintro _ _ _ _ ⟨_, _, _, _, rfl, t⟩
  exact represents_cuspForm t

theorem steinberg : IsSteinberg α → Represents Θ α := by
  rintro ⟨_, _, D, _, _, _, nine, f, w, r, st, n, rfl⟩
  exact Reaches.represents ((h.reaches_congruence nine r st).mono fun _ _ _ _ ⟨_, _, _, _, fields, codes, c⟩ =>
    represents_steinberg fields codes c nine r st n) h.hard Θ

theorem rankThree : IsRankThree α → Represents Θ α := by
  rintro ⟨Q, F, known, pub, π, ⟨K, D, _, _, _, _, _, _, _, three, nine, f, w, χ, r, st, char, base⟩, e⟩
  obtain ⟨L', _, _, Θ', same, _, _, _, _, fields, codes, c⟩ := (h.reaches_congruence nine r st).sameGroup h.hard Θ
  have rat := (represents_rankThree fields codes c nine r st (fun _ _ _ _ c => (h.character Θ c).transfer same.symm)
    (fun _ c => (h.cuspForm Θ c).transfer same.symm) known pub three char base).transfer same
  obtain ⟨_, _, Λ, -⟩ := h.character (E := E) Θ ⟨1, rfl⟩
  exact rat.restrict Λ (.of_forall fun p w m v k => by rw [Forms.pnorm_of_mem m]; exact e v p _ p.2 (pnorm_eq_pow k))

theorem carriesAll : CarriesAll Θ := .of_represents fun _ _ _ _ o => by
  obtain o | o | o | o | o := o
  exacts [h.motive Θ o, h.character Θ o, h.cuspForm Θ o, h.steinberg Θ o, h.rankThree Θ o]

end LanglandsGroupTheory.Equipped

theorem LanglandsGroupTheory.corollary_of_claims [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] :
    Statement.TensorProductRiemannHypothesis :=
  have ⟨_, _, _, ⟨Θ⟩, h⟩ := exists_equipped
  (h.carriesAll Θ).corollary
