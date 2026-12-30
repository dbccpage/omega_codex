import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.Foundations.Motives.Crossings.Defs
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open SteinbergRankThree (SmallField)
open RankTwoForms (finitary)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι]

class CountablyMany : Prop where
  countable {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) : {F | ∃ (Z : Flow) (N : Cover Θ Z), Z.Lie ∧ N.field = F}.Countable
  exists_absolute {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) : ∃ (Z : Flow) (N : Cover Θ Z), IsAbsolute N

structure Host {L₀ : Lin} [World L₀] {Θ₀ : Integers.Theta L₀} {Z₀ : Flow} {N₀ : Cover Θ₀ Z₀} (𝔽 : SmallField N₀) where
  L : Lin
  [world : World L]
  [large : Integers.Large L]
  Θ : Integers.Theta L
  Z : Flow
  N : Cover Θ Z
  absolute : IsAbsolute N
  emb : PartialFieldEmb 𝔽.field L
  hom : Z →ₜ* Z₀
  contains : SteinbergRankThree.Constants.Small.Extends 𝔽 N emb hom
  heights : SteinbergRankThree.Constants.KeepsHeights emb

attribute [instance] Host.world Host.large

class HasNeutralRetraction : Prop where
  host {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} : IsAbsolute N → (∀ t, finitary (Θ.A t)) →
    ∃ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃k : Lin⦄ [Tensor k] [Complete k] [IsRich k] (ξ : PartialFieldEmb 𝔽.field k),
      ∃ (H : Host 𝔽) (e : SitedFieldEmbedding k H.L), ∀ ⦃ι : Type⦄ [Finite ι],
        (∀ X : k.Sub ι, Neutral (e X)) ∧ ∀ ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → H.emb X = e (ξ X)
  point {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (𝔽 : SmallField N) :
    ∃ ξ : PartialFieldEmb 𝔽.field L, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral (ξ X) ∧ (Neutral X → ξ X = X)

def DefinesPrimes (Θ : Integers.Theta L) (F : SubField L) : Prop :=
  ∀ ⦃Z : Flow⦄ ⦃N : Cover Θ Z⦄ ⦃D : Lin⦄ [World D] [Sheaves D] [Places D] (R : Realisation N D) [MovingDivisors R.curve] [Graphs R.curve]
    [GraphBoxes R.curve] (p : Nat.Primes) ⦃t : ℝ⦄, 0 ≤ t → SteinbergRankThree.Constants.Regular (F.image R.ext.toFieldEmbedding) (t • R.curve.ord p)

class KeepsPrimes : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} : IsAbsolute N → (∀ t, finitary (Θ.A t)) →
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ H : Host 𝔽, DefinesPrimes H.Θ H.emb.range ∧ IsMorphism H.N N H.hom

def StepsIn (F₀ F : SubField L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄, F₀ Y' → F₀ Y → IsSubbundlePair Y' Y → ∀ a, F (step Y' Y a)

class KeepsSteps : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (𝔼 : SmallField N) : (∀ t, finitary (Θ.A t)) →
    ∀ᶠ 𝔽 : SmallField N in atTop, StepsIn 𝔼.field 𝔽.field ∧ ∀ (H : Host 𝔽) ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄,
      𝔼.field Y' → 𝔼.field Y → IsSubbundlePair Y' Y → ∀ a, step (H.emb Y') (H.emb Y) a = H.emb (step Y' Y a)
  bdl {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (𝔼 : SmallField N) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ (H : Host 𝔽) ⦃ι : Type⦄ [Finite ι] ⦃Y : L.Sub ι⦄, 𝔼.field Y → Bdl (H.emb Y) → Bdl Y

structure Enlarges (M : Cover Θ Z) (φ : Ext L L') (M' : Cover (Θ.map φ.weak) Z) : Prop where
  field_eq : M'.field = constants L' ⊔ M.field.image φ.toFieldEmbedding
  act {ι : Type} [Finite ι] (z) {X : L.Sub ι} : M.field X → M'.act z (φ X) = φ (M.act z X)

def Steady (M : Cover Θ Z) (X : L.Sub ι) : Prop := ∀ η > 0, ∃ Y, rk Y ≤ rk X + η ∧ ∀ᶠ g : Z.ker in 𝓝 1, M.act g X ≤ Y

structure SteadyGenerator (F : SubField L) (M : Cover Θ Z) where
  L₁ : Lin
  [world : World L₁]
  [large : Integers.Large L₁]
  ext : Ext L L₁
  keeps : ext.KeepsSlopes
  M₁ : Cover (Θ.map ext.weak) Z
  enlarges : Enlarges M ext M₁
  {ι : Type}
  [finite : Finite ι]
  S : L₁.Sub ι
  mem : M₁.field S
  generates (g) : Z.pos g = 0 → M₁.act g S = S → g = 1
  steady : Steady M₁ S
  old : SubField L₁
  translate_mem_subfield (t) : old (M₁.act (Z.real t) S)
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  emb : PartialFieldEmb old (FieldUltrapower 𝒰 L)
  range_le : emb.range ≤ F.upow 𝒰
  extension_mem_subfield {ι : Type} [Finite ι] {X : L.Sub ι} : F X → old (ext X) ∧ emb (ext X) = udiag 𝒰 L X
  const_compatibility {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒰 L).Sub ι} : (F ⊓ constants L).upow 𝒰 X → ∃ C, old C ∧ Neutral C ∧ emb C = X

attribute [instance] SteadyGenerator.world SteadyGenerator.large SteadyGenerator.finite

class HasSteadyGenerators : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {F₀ F : SubField L} {Z : Flow} (M : Cover Θ Z) : Z.Lie → F₀ ≤ F →
    (F₀ ⊓ constants L).HasPackings → (F₀ ⊓ constants L).Swaps F₀ → Hard (F₀ ⊓ constants L) → DefinesPrimes Θ F₀ → StepsIn F₀ F →
      Nonempty (SteadyGenerator F M)

class NoNewCovers : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} : IsAbsolute N → (∀ t, finitary (Θ.A t)) →
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ H : Host 𝔽, (∀ ⦃Y : Flow⦄ (M : Cover H.Θ Y), Y.Lie → Nonempty (SteadyGenerator H.emb.range M)) →
      H.N.field = constants H.L ⊔ H.emb.range

class ConstantsDecide : Prop where
  out {L L' : Lin} [World L] [Integers.Large L] [World L'] [Integers.Large L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}
    {N : Cover Θ Z} {N' : Cover Θ' Z'} (e : PartialFieldEmb (constants L) L') : e.range ≤ constants L' → IsAbsolute N → IsAbsolute N' →
      ∃ f, IsMorphism N' N f

end LanglandsGroupTheory
