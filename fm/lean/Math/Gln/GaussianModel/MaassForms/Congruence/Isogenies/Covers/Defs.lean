import Gln.GaussianModel.MaassForms.Defs.Model
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Defs
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Integers.Periods
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Filter Topology

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}

structure Contains (N' : Cover Θ Z') (N : Cover Θ Z) (q : Z' →ₜ* Z) : Prop where
  le : N.field ≤ N'.field
  pos (z) : Z.pos (q z) = Z'.pos z
  act (z) {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → N'.act z X = N.act (q z) X

structure SameCover (φ : Ext L L') (N : Cover Θ Z) (N' : Cover Θ' Z) : Prop where
  theta (t) : Θ'.A t = φ (Θ.A t)
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → N'.field (φ X)
  act (z) {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → N'.act z (φ X) = φ (N.act z X)

class Covers : Prop where
  exists_contains {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {E : SubField L} {S : Set (L.Sub Unit)} :
    IsClosure Θ.field E → S.Countable → (∀ X ∈ S, E X) → ∃ (Z' : Flow) (N' : Cover Θ Z') (q : _), Contains N' N q ∧ N'.field ≤ E ∧ ∀ X ∈ S, N'.field X
  exists_same {L L' : Lin} [World L] [World L'] [Integers.Large L] [Integers.Large L'] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) (φ : Ext L L') :
    φ.KeepsSlopes → ∃ (Θ' : Integers.Theta L') (N' : Cover Θ' Z), SameCover φ N N'
  exists_depth {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {I : Type}
    {𝒱 : Ultrafilter I} {x : I → PrimePlace L} {z : I → Z} : Tendsto x 𝒱 (likely Θ.primes) → (∀ i, z i ∈ N.act.periods (x i).2) →
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧ ∀ {J : Type} {𝒲 : Ultrafilter J} {π : J → I}, Tendsto π 𝒲 𝒱 →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω) (ξ : Galois.Point (FieldUltrapower 𝒲 L) Ω) (j : SitedFieldEmbedding N.field.lin Ω),
        Remote.IsReduction (fun n => (x (π n)).2) (fun n => d (π n)) (𝓝[>] 0) ξ ∧ ∀ (ι : Type) [Finite ι] (X : N.field.lin.Sub ι),
          ξ (udiag 𝒲 L (N.field.incl X)) = j X ∧ ξ (ulim 𝒲 fun n => N.act (z (π n)) (N.field.incl X)) = j X

end Maass.Congruence
