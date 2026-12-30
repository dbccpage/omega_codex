import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)

section
variable {L L' k K M : Lin} [World L] [World L'] [Tensor k] [Complete k] [Tensor K] [Tensor M] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}
  {Z Z' : Flow} {N : Cover Θ Z}

structure Lift (𝓔 : Enlargement N k K) (m : SitedFieldEmbedding K M) (N' : Cover Θ' Z') where
  hom : Z' →ₜ* Z
  onto : Function.Surjective hom
  pos (z) : Z.pos (hom z) = Z'.pos z
  part : SubField M
  base : SitedFieldEmbedding K part.lin
  incl_base : part.incl.comp base = m
  act : Galois.Action Z' part.lin
  act_base {ι : Type} [Finite ι] (z) (X : K.Sub ι) : act z (base X) = base (𝓔.act (hom z) X)
  emb : SitedFieldEmbedding part.lin L'
  mem {ι : Type} [Finite ι] (X : part.lin.Sub ι) : N'.field (emb X)
  act_emb {ι : Type} [Finite ι] (z) (X : part.lin.Sub ι) : N'.act z (emb X) = emb (act z X)

def push {F : SubField L} (j : PartialFieldEmb F K) (i : SitedFieldEmbedding K M) : PartialFieldEmb F M := (i.toPartialFieldEmb ⊤).comp j fun _ _ _ _ => trivial

@[simp] theorem push_apply {F : SubField L} {ι : Type} [Finite ι] (j : PartialFieldEmb F K) (i : SitedFieldEmbedding K M) (X : L.Sub ι) : push j i X = i (j X) := rfl

def KeepsHeights {F : SubField L} (j : PartialFieldEmb F L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → Bdl X → Bdl (j X) ∧ ht (j X) = ht X

end

class HasImages : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {F : Type} [Field F]
    [NumberField F] {A : Artin Z F} {div} : Arithmetic N A div → ∃ J : Place F → L.Place → ℝ,
      (Pairwise fun p q => ∀ᵐ v, J p v = 0 ∨ J q v = 0) ∧ ∀ᶠ p in cofinite, IsImage N.field ((Module.finrank ℚ F : ℝ) • div p) (J p)

class HasTwists : Prop where
  out {L K : Lin} [World L] [Sheaves L] [Places L] [World K] {M : SubField L} {j : PartialFieldEmb M K} {P : Type} [Countable P] [Infinite P]
    {V : P → L.Div} {J : P → L.Place → ℝ} : constants L ≤ M → (constants L).Swaps M → (Neutral : Class K).HasSwaps → KeepsHeights j →
      (Pairwise fun p q => ∀ᵐ v, J p v = 0 ∨ J q v = 0) → (∀ᶠ p in cofinite, IsImage M (V p) (J p)) →
        ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (φ : SitedFieldEmbedding K L') (D : PrimeDivisors L' (Option P)),
          KeepsHeights (φ.toPartialFieldEmb ⊤) ∧ ∀ᶠ p in cofinite, Carries (push j φ) (V p) (D.div (some p))

class HasCodes : Prop where
  out {L L' : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [World L'] [Sheaves L'] [Places L'] [Integers.Large L']
    {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F] {A : Artin Z F} {div} {j : PartialFieldEmb N.field L'}
    {D : PrimeDivisors L' (Option (Place F))} : Arithmetic N A div → KeepsHeights j →
      (∀ᶠ p in cofinite, Carries j ((Module.finrank ℚ F : ℝ) • div p) (D.div (some p))) →
        ∃ (Θ' : Integers.Theta L') (div' : _), (∀ t, Θ'.A t = j (Θ.A t)) ∧
          ∀ ⦃Z' : Flow⦄ ⦃N' : Cover Θ' Z'⦄ ⦃f⦄ (e : Extends N N' j f), Arithmetic N' (A.comap f e.onto e.pos) div'
  euler {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'} {j f}
    {W : Weil Z} (e : Extends N N' j f) : W.IsEuler N → (W.comap f e.onto e.pos).IsEuler N'

class HasLifts : Prop where
  out {L L' k K M : Lin} [World L] [Integers.Large L] [World L'] [Integers.Large L'] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K]
    [Tensor M] [Complete M] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z : Flow} {N : Cover Θ Z} (𝓔 : Enlargement N k K) {i : SitedFieldEmbedding K L'}
    {m : SitedFieldEmbedding K M} {s : Set (M.Sub Unit)} : 𝓔.const.range ≤ (constants L').preimage i → (∀ t, Θ'.A t = i (𝓔.old (Θ.A t))) →
      IsClosure m.range ⊤ → s.Countable → ∃ (Z' : Flow) (N' : Cover Θ' Z') (𝓛 : Lift 𝓔 m N'), 𝓛.emb.comp 𝓛.base = i ∧ ∀ X ∈ s, 𝓛.part X

end SteinbergRankThree.Constants
