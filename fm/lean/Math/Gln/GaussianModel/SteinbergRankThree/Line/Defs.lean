import Gln.GaussianModel.SteinbergRankThree.Line.PoleFrames
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Motives.Readings.Defs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Adic Filter Topology
open GaussianFoundations.Ideles (Place Idele pnorm ev)

variable {F E : Type} [Field F] [NumberField F] {v : Place F} {k L : Lin} [Tensor k] [World L] {Θ : Integers.Theta L} {Z : Flow}

def _root_.SteinbergRankThree.Artin.ActsAs (A : Artin Z F) (z : Z) (t : (Away v)ˣ) : Prop :=
  ∃ x : Idele F, (z, (x : Ideles.Class F)) ∈ A.rel ∧ ‖ev v x.1‖ = 1 ∧ Away.proj v x = t

def Law (C : Curve k (Shift v) (Away v)) (emb : SitedFieldEmbedding L k) (N : Cover Θ Z) (A : Artin Z F) : Prop :=
  ∀ w > 0, ∀ R : Set Site, R.Countable → ∃ U : Maass.Frame L (Shift v) (Away v), U.width = w ∧ Disjoint U.sites R ∧ (∀ B, N.field (U.K B)) ∧
    ∀ z t, A.ActsAs z t → ∃ T ∈ C.frames, T.width = w ∧ T.sites = U.sites ∧ ∀ B, T.K (Z.exp z • pull t⁻¹ B) = emb (N.act z (U.K B))

class Lines : Prop where
  exists_line {F : Type} [Field F] [NumberField F] {v : Place F} {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
    (Q : Embedding v E) {k : Lin} [Tensor k] [Complete k] [IsRich k] (𝒜 : Adic σ E k) {m} : IsLevel v σ m → ∃ C, IsLine Q 𝒜 m C ∧ C.IsFull

def IsInert (N : Cover Θ Z) (A : Artin Z F) (v : Place F) : Prop :=
  ∃ (ℓ : ℕ) (U : Subgroup Z), ℓ.Prime ∧ U.Normal ∧ A.group ≤ U ∧ pnorm v = ℓ ^ A.group.relIndex U ∧
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : Legs.CoverPoint N Ω), Z.HasLength x.periods (Real.log ℓ) → x.periods ≤ U

end SteinbergRankThree.Line
