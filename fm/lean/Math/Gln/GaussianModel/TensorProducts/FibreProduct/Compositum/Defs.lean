import Gln.GaussianModel.TensorProducts.FibreProduct.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection
import Gln.GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas

noncomputable section
namespace GaussianTensorProducts.Product
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand Grand.Volume FarHeightComposite FormsAsCovers FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent (Op Products OpHom)
open scoped Grand.Volume

attribute [local instance] ratField

structure Fibre (L : Lin) [World L] [Arith L] {J : Type} [Fintype J] [DecidableEq J] (r : J → ℕ) [∀ j, NeZero (r j)] where
  𝓖 (j : J) : Grand.Setting L (r j)
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [products : Products Ω]
  k : SubField Ω
  [exact : Exact k]
  [algebra : Algebra ℚ (Op k.lin)]
  [hard : RamanujanBound.IsHard k.lin]
  emb (j : J) : SitedFieldEmbedding (Sht (matrices L) (r j)) Ω
  legs (i j : J) {Z : L.Sub (Unit ⊕ Unit)} : legField L (r i) Z →
    emb i (Sht.leg₁ L (r i) Z) = emb j (Sht.leg₁ L (r j) Z) ∧ emb i (Sht.leg₂ L (r i) Z) = emb j (Sht.leg₂ L (r j) Z)
  counter : Counter (Op k.lin) (Op Ω) (hyperfilter ℕ)
  monos : Monos (Exps r) counter
  mono {j ψ a} : (𝓖 j).isUnits.Agrees ψ a → monos.Mono (Pi.single j (-ψ)) (ops (emb j) a)
  Y : Numbers (Exps r) (2 * half r)
  counts : Counts monos Y
  Q : Val (Exps r) → ℝ
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  big : 0 < Y.num (Chow.of Q ^ (2 * half r))
  holds (j : J) : Holds monos Q (heights (𝓖 j).sights) (.ofFEmb (emb j))
  ruzsa (j : J) : Powers.IsRuzsa Y (Place.numbers (𝓖 j)) (inj r j)
  variety (s : Finset (Exps r)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (f : E →+ Exps r) (X : Variety (Op k.lin) E (2 * half r))
    (_ : Variety.Consts (Op Ω) X.F) (u : E → ℕ → Op Ω), ↑s ⊆ Set.range f ∧ X.numbers = Y.comap f ∧ X.Covers Variety.late u ∧ ∀ ψ, monos.Mono (f ψ) (u ψ)

attribute [instance] Fibre.tensor Fibre.complete Fibre.products Fibre.exact Fibre.algebra Fibre.hard

theorem two_mul_half {J : Type} [Fintype J] {r : J → ℕ} : 2 * half r = 2 * half r - 1 + 1 := by rw [half]; omega

namespace Fibre
variable {L : Lin} [World L] [Arith L] {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)] (F : Fibre L r)

theorem nonempty_room : Nonempty (Room F.monos (2 * half r - 1) F.Y F.Q) :=
  F.counts.nonempty_room two_mul_half F.polytope F.nonneg (div_pos F.big (by positivity))

theorem hasPowers : Sign.HasPowers F.Y := Sign.hasPowers (K := Op F.k.lin) fun s =>
  let ⟨E, _, _, f, X, _, _, sub, e, _⟩ := F.variety s
  ⟨E, _, _, f, X, sub, 1, one_ne_zero, by rw [e, one_smul]⟩

end Fibre
end GaussianTensorProducts.Product
