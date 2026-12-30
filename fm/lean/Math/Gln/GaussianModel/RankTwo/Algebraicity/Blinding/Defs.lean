import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Measure
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Matrices
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory
open scoped RealInnerProductSpace

section
variable {N L M : Lin} [Tensor N] [Tensor L] [Tensor M] [Complete M]

def label (A : SitedFieldEmbedding N (MatrixExtension L)) (g : SitedFieldEmbedding L M) : Label (MatrixExtension M) (TypeOverField M (ElementIndices N)) :=
  Spectrum.spec (MatrixExtension.scalar M) ((Family.ofEmb (MatrixExtension.scalar M).toEmb).join (.ofEmb ((MatrixExtension.map g).comp A).toEmb))

abbrev below (g : SitedFieldEmbedding L M) : TypeOverField M (ElementIndices N) → TypeOverField L (ElementIndices N) := TermValueList.restrict g fun _ => id

end

variable {K N L M : Ground}

structure Pair (j : K.Hom N) (f : K.Hom M) where
  Ω : Ground
  left : N.Hom Ω
  right : M.Hom Ω
  comm : left.comp j = right.comp f

namespace Pair
variable {j : K.Hom N} {f : K.Hom M} (p : Pair j f)

def type : TypeOverField M.k (ElementIndices N.k) := typeOver p.right.emb (.ofEmb p.left.emb.toEmb)

def inner (V : N.S.Prim) (W : M.S.Prim) : ℝ := ⟪p.left.prim V, p.right.prim W⟫

end Pair

class Products : Prop where
  tendsto {K N M : Ground} {j : K.Hom N} {f : K.Hom M} {I : Type} {𝒰 : Ultrafilter I} {p : I → Pair j f} {q : Pair j f} (V W) :
    Tendsto (fun i => (p i).type) 𝒰 (𝓝 q.type) → Tendsto (fun i => (p i).inner V W) 𝒰 (𝓝 (q.inner V W))

def product (j : K.Hom N) (f : K.Hom M) (V : N.S.Prim) (W : M.S.Prim) : TypeOverField M.k (ElementIndices N.k) → ℝ :=
  Classical.epsilon fun F => Continuous F ∧ Measurable F ∧ (∀ t, |F t| ≤ ‖V‖ * ‖W‖) ∧ ∀ p : Pair j f, F p.type = p.inner V W

structure Mod (j : K.Hom N) (d : K.Hom L) where
  emb : SitedFieldEmbedding N.k (MatrixExtension L.k)
  comm : emb.comp j.emb = (MatrixExtension.scalar L.k).comp d.emb
  swap {ι : Type} [Finite ι] (X : N.k.Sub ι) (g) : ∃ Θ, IsPacking Θ ∧ turn (MatrixExtension.scalar L.k Θ) (emb X) = emb (perm g X)

abbrev Mod.law {j : K.Hom N} {d : K.Hom L} (A : Mod j d) (g : L.Hom M) : Measure (TypeOverField M.k (ElementIndices N.k)) := (label A.emb g.emb).law

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
