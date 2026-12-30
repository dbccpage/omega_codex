import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.PrimeImages
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Codes
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers
import Gln.GaussianModel.Foundations.Places.Main

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem frequently_lifts {F I : Type} [Field F] [NumberField F] [Countable I] (div : I → Place F → L.Div) (theta : ∀ t, finitary (Θ.A t)) :
    ∃ᶠ 𝔽 : SmallField N in atTop, IsFlat 𝔽 ∧ ∀ {a} {A : Artin Z F} {W : Weil Z}, Arithmetic N A (div a) → A.IsTrue N (div a) → W.IsEuler N →
      ∀ ⦃k K : Lin⦄ [Tensor k] [Complete k] [IsRich k] [Tensor K] (𝓔 : Enlargement 𝔽 k K), Lifts 𝓔.act W A := by
  refine (frequently_exists_keepsHeights_embedding N).mp ?_
  choose A 𝒜 using fun a : {a // ∃ A, Arithmetic N A (div a)} => a.2
  filter_upwards [eventually_isFlat N, eventually_countable_forall.2 fun a => (eventually_twists (𝒜 a)).and (eventually_codes (𝒜 a) theta),
    eventually_lift N theta] with 𝔽 flat h lift world
  refine ⟨flat, fun {a A W} 𝒜 true euler k K _ _ _ _ 𝓔 M _ _ _ m closure s count => ?_⟩
  obtain ⟨twists, codes⟩ := h ⟨a, A, 𝒜⟩
  obtain ⟨K', _, i, swaps, keeps, const⟩ := world 𝓔
  obtain ⟨L', _, _, φ, D, heights, carries⟩ := twists swaps keeps
  obtain ⟨Θ', div', eq, arithmetic⟩ := codes (j := push (push 𝓔.old i) φ)
    (fun _ _ _ x b => (heights trivial (keeps x b).1).imp_right (·.trans (keeps x b).2)) carries
  have neutral (ι : Type) [Finite ι] (X : k.Sub ι) : Neutral (φ (i (𝓔.const X))) :=
    (heights trivial (const ι X).1).imp_right (·.trans (const ι X).2)
  obtain ⟨Z', N', 𝓛, emb, part⟩ := lift (Θ' := Θ') 𝓔 (i := φ.comp i) neutral eq closure count
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : push (push 𝓔.old i) φ X = 𝓛.emb (𝓛.base (𝓔.old X)) :=
    (congrArg (fun f : SitedFieldEmbedding K L' => f (𝓔.old X)) emb).symm
  have ext : Extends 𝔽 N' (push (push 𝓔.old i) φ) 𝓛.hom := ⟨𝓛.onto, 𝓛.pos, eq,
    fun x n => by rw [push_apply, push_apply, 𝓔.eq_const_base x n]; exact neutral _ _, fun _ => by rw [e]; exact 𝓛.mem _,
    fun z _ x => by rw [e, e, 𝓛.act_emb, 𝓛.act_base, 𝓔.act_original _ x]⟩
  exact ⟨L', _, _, _, ‹_›, Θ', Z', N', 𝓛, div', part, (arithmetic ext).1 A true, (arithmetic ext).2 W euler⟩

end SteinbergRankThree.Constants.Small

