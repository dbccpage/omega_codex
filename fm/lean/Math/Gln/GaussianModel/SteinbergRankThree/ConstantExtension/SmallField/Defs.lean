import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z}

namespace Constants.Small

structure Enlargement (𝔽 : SmallField N) (k K : Lin) [Tensor k] [Complete k] [Tensor K] where
  base : PartialFieldEmb (𝔽.field ⊓ constants L) k
  old : PartialFieldEmb 𝔽.field K
  const : SitedFieldEmbedding k K
  act : Galois.Action Z K
  eq_const_base {ι : Type} [Finite ι] {X : L.Sub ι} : 𝔽.field X → Neutral X → old X = const (base X)
  generate : const.range ⊔ old.range = ⊤
  act_original {ι : Type} [Finite ι] (z) {X : L.Sub ι} : 𝔽.field X → act z (old X) = old (N.act z X)
  act_const {ι : Type} [Finite ι] (z) (X : k.Sub ι) : act z (const X) = const X

attribute [simp] Enlargement.act_const

variable {𝔽 : SmallField N} {k K M : Lin} [Tensor k] [Complete k] [Tensor K] [Tensor M]

def Enlargement.Over (𝓔 : Enlargement 𝔽 k K) {F : SubField L} (e : PartialFieldEmb F k) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → e X = 𝓔.base X

structure Extends (𝔽 : SmallField N) (N' : Cover Θ' Z') (j : PartialFieldEmb 𝔽.field L') (f : Z' →ₜ* Z) : Prop where
  onto : Function.Surjective f
  pos (z) : Z.pos (f z) = Z'.pos z
  theta (t) : Θ'.A t = j (Θ.A t)
  const {ι : Type} [Finite ι] {X : L.Sub ι} : 𝔽.field X → Neutral X → Neutral (j X)
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : 𝔽.field X → N'.field (j X)
  act {ι : Type} [Finite ι] (z) {X : L.Sub ι} : 𝔽.field X → N'.act z (j X) = j (N.act (f z) X)

structure Lift (σ : Galois.Action Z K) (m : SitedFieldEmbedding K M) (N' : Cover Θ' Z') where
  hom : Z' →ₜ* Z
  onto : Function.Surjective hom
  pos (z) : Z.pos (hom z) = Z'.pos z
  part : SubField M
  base : SitedFieldEmbedding K part.lin
  incl_base : part.incl.comp base = m
  act : Galois.Action Z' part.lin
  act_base {ι : Type} [Finite ι] (z) (X : K.Sub ι) : act z (base X) = base (σ (hom z) X)
  emb : SitedFieldEmbedding part.lin L'
  mem {ι : Type} [Finite ι] (X : part.lin.Sub ι) : N'.field (emb X)
  act_emb {ι : Type} [Finite ι] (z) (X : part.lin.Sub ι) : N'.act z (emb X) = emb (act z X)

def Lifts (σ : Galois.Action Z K) (W : Weil Z) {F : Type} [Field F] [NumberField F] (A : Artin Z F) : Prop :=
  ∀ ⦃M : Lin⦄ [Tensor M] [Complete M] [Complete K] ⦃m : SitedFieldEmbedding K M⦄, IsClosure m.range ⊤ → ∀ ⦃s : Set (M.Sub Unit)⦄, s.Countable →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (_ : Integers.Large L') (Θ' : Integers.Theta L') (Z' : Flow) (N' : Cover Θ' Z')
      (𝓛 : Lift σ m N') (div : _), (∀ X ∈ s, 𝓛.part X) ∧ Arithmetic N' (A.comap 𝓛.hom 𝓛.onto 𝓛.pos) div ∧ (W.comap 𝓛.hom 𝓛.onto 𝓛.pos).IsEuler N'

open Filter Topology in
structure IsFlat (𝔽 : SmallField N) : Prop where
  exists_enlargement {k : Lin} [Tensor k] [Complete k] [IsRich k] (ξ : PartialFieldEmb 𝔽.field k) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (𝓔 : Enlargement 𝔽 k K), 𝓔.Over ξ
  swaps {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] (𝓔 : Enlargement 𝔽 k K) : 𝓔.const.range.Swaps ⊤
  tendsto {k K Ω : Lin} [Tensor k] [Complete k] [Tensor K] [Tensor Ω] (𝓔 : Enlargement 𝔽 k K) (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω) :
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ξ X = j (𝓔.base X)) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔽.field A →
      ∀ X, Tendsto (fun z => rk (ξ (N.act z A) ⊓ j X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X)))

end Constants.Small
end SteinbergRankThree
