import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Variables
import Gln.GaussianModel.FormsAsCovers.Cover.Model.AutomorphismAction
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Maps
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Defs
import Gln.GaussianModel.AllRanks.Code.Hard

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact)
open Grand.Variety (late ev od emb HasPoints)
open scoped Pointwise Grand.Volume

structure Source (d : ℕ) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [products : Products Ω]
  k : SubField Ω
  [exact : Exact k]
  [algebra : Algebra ℚ (Op k.lin)]
  [points : HasPoints (Op k.lin) (Op Ω)]
  [hard : RamanujanBound.IsHard k.lin]
  J : Type
  [fintype : Fintype J]
  [dec : DecidableEq J]
  𝓕 : J → Factor
  φ : Powers.Flow k
  𝓚 : Compositum 𝓕 φ
  R : ∀ j, (𝓕 j).Ruler
  𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)
  dim : 𝓢.D = d

attribute [instance] Source.tensor Source.complete Source.products Source.exact Source.algebra Source.points Source.hard Source.fintype Source.dec

namespace Source
variable {d d' : ℕ} (W : Source d)

abbrev K : Type := Op W.k.lin

abbrev E : Type := ∀ j, (W.𝓕 j).E

abbrev numbers : Numbers W.E d := W.𝓚.numbers W.𝓢 W.dim

abbrev monos := W.𝓚.monos W.𝓢

@[irreducible] def scalars : Variables W.K (Op W.Ω) W.E := Classical.ofNonempty

abbrev F : Type := W.scalars.G

abbrev x : AddChar W.E W.F := W.scalars.x

abbrev Term : Type := W.E × Op W.Ω

def ThinFor (𝓣 : Smallness W.φ) (δ : ℝ) (t : Set W.Term) : Prop :=
  t.Finite ∧ ∀ᶠ n in late, 𝓣.TinySet δ ((fun p => ev (W.𝓚.units (.id _) p.1 n) * od p.2) '' t)

abbrev Thin := W.ThinFor W.𝓚.smallness

structure Piece where
  V : Submodule ℚ W.E
  chart : Chart W.K W.F V d
  x (ψ : V) : chart.x ψ = W.x ψ
  numbers : chart.numbers = W.numbers.comap V.subtype.toAddMonoidHom
  H : W.J → Val V → ℝ
  polytope (j) : IsPolytope (H j)
  nonneg (j) : 0 ≤ H j
  sum : chart.H = ∑ j, H j
  big (j) : ∃ Q, IsPolytope Q ∧ 0 < Volume.vol (W.𝓕 j).numbers Q ∧ ∀ G : Val _, H j (G.comp V.subtype.toAddMonoidHom) = lift j Q G
  growth (n : ℕ) {δ : ℝ} : 0 < δ → ∃ e C, ∀ a : W.J → ℚ, (∀ j, 0 < a j) → HasGrowth (chart.pads W.K) (∑ j, (a j : ℝ) • H j) n δ e C
  quot {ψ} : ψ ∈ V → Tendsto (fun i => {W.x (-ψ) * emb (Op W.Ω) W.F (W.𝓚.unit ψ i)}) late (chart.variety.sections 0)
  shaped : ∀ δ > 0, ∀ᶠ i in late, Shaped W.x (fun t => W.Thin δ t ∧ ∀ p ∈ t, p.1 ∈ V) (chart.base i)

namespace Piece
variable {W} (A : W.Piece) {S T : Set (Set W.Term)}

theorem uniform : Rate.IsUniform A.chart.variety := .mk A.chart.even fun n _ p => (A.growth n p).imp fun _ => .imp fun _ h a z => by
  simpa only [A.sum, Finset.smul_sum] using h (fun _ => a) fun _ => z

def Narrows (S : Set (Set W.Term)) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ t ∈ S, (∀ p ∈ t, p.1 ∈ A.V) → ∀ (a : W.J → ℚ) (p : ∀ j, 0 < a j),
  W.ThinFor (W.𝓚.weigh p).smallness δ t → IsNarrow (A.chart.pads W.K) (∑ j, (a j : ℝ) • A.H j) ε (term W.x '' t)

variable {A} in
theorem Narrows.mono (h : A.Narrows S) (l : T ⊆ S) : A.Narrows T := fun ε p => (h ε p).imp fun _ => .imp_right fun k t m => k t (l m)

end Piece

structure Hom (W' : Source d') where
  emb : SitedFieldEmbedding W.Ω W'.Ω
  exp : W.E →+ W'.E
  injective : Function.Injective exp
  const (A : W'.Ω.Sub (Unit ⊕ Unit)) : W'.k A ↔ ∃ C, W.k C ∧ emb C = A
  small : Tendsto (Cover.Model.image emb) W.𝓢.counter.small W'.𝓢.counter.small
  mono {ψ a} : W.monos.Mono ψ a → W'.monos.Mono (exp ψ) (OpHom.ofFEmb emb ∘ a)

end Source
end FormsAsCovers.Summit
