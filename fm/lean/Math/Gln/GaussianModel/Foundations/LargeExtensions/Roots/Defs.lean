import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Limit.Defs
import Gln.GaussianModel.Foundations.Slopes.Height

namespace GaussianFoundations
open Galois

class HasRoots : Prop where
  out {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] (E : GalExt K N G) (σ : PartialFieldEmb K L) :
    (Neutral : Class L).HasSwaps → K.Rich → (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → Neutral (σ X)) →
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
        (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = φ (σ X)

end GaussianFoundations
