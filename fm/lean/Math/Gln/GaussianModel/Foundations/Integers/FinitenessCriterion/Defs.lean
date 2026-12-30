import Gln.GaussianModel.Foundations.Galois.Defs

namespace GaussianFoundations.Integers
open Galois
variable {Ω : Lin} [Tensor Ω]

def Controls (D Y X S : Ω.Sub Unit) (δ ε : ℝ) : Prop :=
  ∀ (Ω' : Lin) [Tensor Ω'] (x : Point Ω Ω') (P : Class Ω) (y : PartialRankEmbedding P Ω'),
    (∀ {ι : Type} [Finite ι] (g) {Z : Ω.Sub ι}, P Z → P (perm g Z) ∧ y (perm g Z) = perm g (y Z)) →
    P D → P Y → P X → P S → dist (x D) (y D) ≤ δ → exc (x X) (y S) ≤ ε

def FiniteDegreeCondition (K F : SubField Ω) : Prop :=
  ∃ d : ℝ, ∀ X : Ω.Sub Unit, F X → ∀ η > 0, ∃ U, K U ∧ rk U ≤ d * rk X + η ∧ exc X U ≤ η

def SeparabilityCondition (K F : SubField Ω) : Prop :=
  ∀ ε' > 0, ∃ ε > 0, ∀ D Y X S : Ω.Sub Unit, K D → F Y → F X → F S → ∀ δ > 0, Controls D Y X S δ ε →
    ∃ U, K U ∧ rk U ≤ rk S + ε' ∧ exc X U ≤ ε'

def FiniteOver [Complete Ω] (K F : SubField Ω) : Prop :=
  ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω') (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : DiscreteTopology G) (_ : Finite G), Nonempty (GalExt (K.image j) N G) ∧ F.image j ≤ N

theorem FiniteOver.isAlgebraicExt [Complete Ω] {K F : SubField Ω} (l : K ≤ F) : FiniteOver K F → IsAlgebraicExt K F :=
  fun ⟨Ω', _, c, j, N, G, _, _, _, _, e, m⟩ => ⟨l, Ω', _, c, j, N, ⟨G, _, _, inferInstance, inferInstance, inferInstance, e⟩, m⟩

class FinitenessCriterion : Prop where
  out {Ω : Lin} [Tensor Ω] [Complete Ω] {K F : SubField Ω} : K ≤ F → K.HasPackings → F.Swaps F → FiniteDegreeCondition K F → SeparabilityCondition K F → FiniteOver K F

end GaussianFoundations.Integers
