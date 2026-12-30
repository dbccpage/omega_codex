import Gln.GaussianModel.RankTwo.Points.Legs.Main
import Gln.GaussianModel.RankTwo.Points.Legs.PrimeLaws
import Gln.GaussianModel.RankTwo.Arithmetic.FieldProperties

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y)

inductive Canonical (P : Arithmetic.Path W) : ∀ f : SitedFieldEmbedding S.const.lin P.K, Quadrics S f → Prop
  | mk {f} (good : P.IsGood R f) : Canonical P _ (good.mirrored (.exp P.ξ) 1)

variable {R}

noncomputable abbrev chosen (P : Arithmetic.Path W) {f} (good : P.IsGood R f) : P.Chosen R (Canonical R) :=
  ⟨_, good.embeds.mirrored (P.isFar_exp P.position), _, ⟨good⟩⟩

theorem exists_chosen {P : Arithmetic.Path W} : ∀ B : P.Chosen R (Canonical R), ∃ (f : _) (good : P.IsGood R f), chosen P good = B := by
  rintro ⟨_, _, _, ⟨good⟩⟩; exact ⟨_, good, rfl⟩

instance (P : Arithmetic.Path W) : Subsingleton (P.Chosen R (Canonical R)) := ⟨fun A B => by
  obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := And.intro (exists_chosen A) (exists_chosen B)
  obtain rfl := (Far.embeds_iff.1 a.embeds).unique (Far.embeds_iff.1 b.embeds)
  rfl⟩

theorem hasChosen {Θ : Integers.Theta L} (h : HasQuadrics R) (same : ∀ p, Θ.primes.div p = W.primes.div p) : Arithmetic.HasChosen R (Canonical R) Θ :=
  fun _ e => (Legs.exists_bad h same e).imp fun _ => .imp_right fun k P n => let ⟨_, good⟩ := k P.toFar n; ⟨chosen P good⟩

end RankTwoForms.Points
