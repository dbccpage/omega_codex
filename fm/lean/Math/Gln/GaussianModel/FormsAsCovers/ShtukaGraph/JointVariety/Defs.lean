import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.ModerateOnFactors
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs
import Gln.GaussianModel.AllRanks.VarietyProperties.ShtukaCover
import Gln.GaussianModel.AllRanks.Code.Hard

noncomputable section
namespace FormsAsCovers.Graph
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand Grand.Volume FarHeightComposite JointVariety
open GaussianFoundations.Laurent (Op Products OpHom)
open scoped Grand.Volume

abbrev JointVariety.ops {F Ω : Lin} [Tensor F] [Complete F] [Products F] [Tensor Ω] [Complete Ω] [Products Ω] (σ : SitedFieldEmbedding F Ω) (a : ℕ → Auto F) : ℕ → Op Ω :=
  fun i => OpHom.ofFEmb σ (ofMap (a i).1)

structure Joined (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] where
  𝓖 : Setting L n
  𝓗 : Setting L (base n)
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [products : Products Ω]
  k : SubField Ω
  [exact : Exact k]
  [algebra : Algebra ℚ (Op k.lin)]
  [hard : RamanujanBound.IsHard k.lin]
  left : SitedFieldEmbedding (Sht (matrices L) n) Ω
  right : SitedFieldEmbedding (Sht (matrices L) (base n)) Ω
  leg₁ {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → left (Sht.leg₁ L n Z) = right (Sht.leg₁ L (base n) Z)
  leg₂ {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → left (Sht.leg₂ L n Z) = right (Sht.leg₂ L (base n) Z)
  counter : Counter (Op k.lin) (Op Ω) (hyperfilter ℕ)
  monos : Monos (Joint n) counter
  mono_left {ψ a} : 𝓖.isUnits.Agrees ψ a → monos.Mono (-ψ, 0) (ops left a)
  mono_right {ψ a} : 𝓗.isUnits.Agrees ψ a → monos.Mono (0, -ψ) (ops right a)
  numbers : Numbers (Joint n) (2 * frank n)
  counts : Counts monos numbers
  Q : Val (Joint n) → ℝ
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  big : 0 < numbers.num (Chow.of Q ^ (2 * frank n))
  holds_left : Holds monos Q (heights 𝓖.sights) (.ofFEmb left)
  holds_right : Holds monos Q (heights 𝓗.sights) (.ofFEmb right)
  restrict : ∃ c > (0 : ℝ), (numbers.comap (-.inl ..)).num = c • 𝓖.numbers.num
  variety (s : Finset (Joint n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (f : E →+ Joint n) (X : Variety (Op k.lin) E (2 * frank n))
    (_ : Variety.Consts (Op Ω) X.F) (u : E → ℕ → Op Ω), ↑s ⊆ Set.range f ∧ X.numbers = numbers.comap f ∧ X.Covers Variety.late u ∧ ∀ ψ, monos.Mono (f ψ) (u ψ)

attribute [instance] Joined.tensor Joined.complete Joined.products Joined.exact Joined.algebra Joined.hard

end FormsAsCovers.Graph
