import Gln.GaussianModel.RankTwo.Points.RandomPointsSample
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub Filter Topology Equiv ValuedField

variable {Ω K : Lin} [Tensor Ω] [Tensor K]

structure Test where
  n : ℕ
  {α κ : Type}
  [finite : Finite α]
  [finite' : Finite κ]
  p : α → Perm Site
  x : α → (G ⊕ Fin n) × Member
  mat : Mat (Σ _ : α, Unit) κ

attribute [instance] Test.finite Test.finite'

abbrev Test.block (t : Test) (a : G → Member → K.Sub Unit) (z : Fin t.n → Member → K.Sub Unit) : K.Sub (Σ _ : t.α, Unit) :=
  blockOf (fun x : (G ⊕ Fin t.n) × Member => Sum.elim a z x.1 x.2) t.p t.x

def Test.generic (t : Test) (S : GenericSurface Ω) : ℝ :=
  (ultrafilterLimitMean (hyperfilter ℕ)).pow t.n fun k => rk ((t.block S.value fun i => S.value (S.generic (k i))).map t.mat)

variable [Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

namespace Sample
variable (Q : Sample S f) (w : Weight Q.P) (t : Test)

abbrev block (z : Fin t.n → Q.P) : K.Sub (Σ _ : t.α, Unit) := t.block (fun g m => f (S.const.toLin (S.value g m))) fun i => Q.value (z i)

structure Passes [ValuedField K] : Prop where
  le {ε : ℝ} : t.n = 1 → 0 < ε → ∀ᶠ z in (w.pow t.n).ae, rk ((Q.block t z).map t.mat) ≤ t.generic S + ε
  ge {ε : ℝ} : (∀ a, (t.x a).1.isRight) → 0 < ε → ∃ θ > 0, t.generic S ≤ (w.pow t.n fun z => test θ t.mat (Q.block t z)) + ε

def IsContinuous : Prop := ∀ m, ∀ ε > 0, ∀ᶠ u in 𝓝 m, ∀ᶠ z in w.ae, dist (Q.value z u) (Q.value z m) ≤ ε

end Sample

def _root_.RankTwoForms.GenericSurface.HasCriterion (S : GenericSurface Ω) : Prop := ∃ T : Set Test, T.Countable ∧
  ∀ {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) (w : Weight Q.P) [w.IsMean],
    Q.IsContinuous w → (∀ t ∈ T, Q.Passes w t) → Q.IsGeneric w

end RankTwoForms.Points
