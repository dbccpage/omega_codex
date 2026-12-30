import Gln.GaussianModel.Foundations.Moduli.Tripod.Basic
import Gln.GaussianModel.Foundations.Moduli.Matrices.Defs
import Gln.GaussianModel.Foundations.Statement.TangentLines
import Gln.GaussianModel.Foundations.Lines.Defs
import Gln.GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set
open Lines (Flags)
variable {Ω : Lin} {β β' ι κ : Type} [Finite β] [Finite β'] [Finite ι] [Finite κ]

inductive Tripod.Term
  | zero
  | box (p q : ℝ × ℝ × ℝ)
  | sup (σ τ : Term)
  | inf (σ τ : Term)

@[simp] def Tripod.Term.eval {γ : Type*} [Lattice γ] (z : γ) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → γ) : Term → γ
  | zero => z
  | box p q => g p q
  | sup σ τ => σ.eval z g ⊔ τ.eval z g
  | inf σ τ => σ.eval z g ⊓ τ.eval z g

namespace Rough
variable (V : Rough Ω β) (V' : Rough Ω β')

def step (p : ℝ × ℝ × ℝ) : Ω.Sub β := V.A p.1 ⊓ V.x p.2.1 ⊓ V.m p.2.2
def null : Ω.Sub (β × β') := V.zero.left β' ⊔ V'.zero.right β
def eval : Tripod.Term → Ω.Sub (β × β') := Tripod.Term.eval (V.null V') fun p q => (V.step p).tens (V'.step q) ⊔ V.null V'
def rank [Ranked Ω] (τ : Tripod.Term) : ℝ := exc (V.eval V' τ) (V.null V') / (V.unit * V'.unit)

inductive Built₂ (k : Class Ω) (t : ℝ) : ℕ → ∀ (ι : Type) [Finite ι], Ω.Sub (ι × β) → Ω.Sub (ι × β') → Prop
  | step {Y Y' a} : (Y, Y') ∈ [(V.A a, V'.A a), (V.x a, V'.x a), (V.m a, V'.m a)] →
    Built₂ k t 1 Unit ((Y ⊓ V.A t).right Unit) ((Y' ⊓ V'.A t).right Unit)
  | const {ι : Type} [Finite ι] {C : Ω.Sub ι} : k C →
    Built₂ k t (Nat.card ι) ι (C.tens (V.A t) ⊔ V.zero.right ι) (C.tens (V'.A t) ⊔ V'.zero.right ι)
  | inf {ι : Type} [Finite ι] {m n X X' Y Y'} : Built₂ k t m ι X X' → Built₂ k t n ι Y Y' → Built₂ k t (m + n) ι (X ⊓ Y) (X' ⊓ Y')
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {n X X'} : Built₂ k t n ι X X' →
    Built₂ k t (n + Nat.card κ) κ (X.map (f.left β) ⊔ V.zero.right κ) (X'.map (f.left β') ⊔ V'.zero.right κ)
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {n X X'} : Built₂ k t n κ X X' →
    Built₂ k t (n + Nat.card ι) ι (X.comap (f.left β) ⊓ (V.A t).right ι) (X'.comap (f.left β') ⊓ (V'.A t).right ι)

end Rough

namespace Tripod

class ByRanks : Prop where
  out : ∀ ε > 0, ∃ δ > 0, ∃ s : Finset Term, ∀ ⦃Ω Ω' : Lin⦄ [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] ⦃ι κ ι' κ' : Type⦄
    [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] ⦃V : Rough Ω ι⦄ ⦃V' : Rough Ω κ⦄ ⦃W : Rough Ω' ι'⦄ ⦃W' : Rough Ω' κ'⦄,
      V.Apart V' → W.Apart W' → V.Close δ V' → W.Near δ → W'.Near δ → (∀ τ ∈ s, |V.rank V' τ - W.rank W' τ| ≤ δ) → W.Close ε W'

class Alike : Prop where
  out (t : ℝ) (n : ℕ) : ∀ ε > 0, ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃β β' ι : Type⦄ [Finite β] [Finite β'] [Finite ι]
    ⦃V : Rough Ω β⦄ ⦃V' : Rough Ω β'⦄ ⦃R : Set Site⦄ ⦃Y Y'⦄, R.Countable → V.In (On R) → V'.In (On R) → V.Close δ V' →
      V.Built₂ V' (On Rᶜ) t n ι Y Y' → |exc Y (V.zero.right ι) / V.unit - exc Y' (V'.zero.right ι) / V'.unit| ≤ ε

class Quotients : Prop where
  out : ∀ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃ι : Type⦄ [Finite ι] ⦃V' V : Rough Ω ι⦄,
    V'.Close δ V' → V.Near δ → V.unit = r * V'.unit → V'.zero ≤ V.zero → (∀ t, V'.A t ≤ V.A t ∧ V'.x t ≤ V.x t ∧ V'.m t ≤ V.m t) →
      (∀ t ∈ Icc 0 δ⁻¹, V.A t ≤ V'.A t ⊔ V.zero) → V'.Close ε V

structure MadeOver (Φ : Lin) [Tensor Φ] [Tensor Ω] [Complete Ω] (A : Flags Ω) : Prop where
  imitates : Imitates (⊤ : Class Φ) (⊤ : Class Ω)
  unit : A.unit = 1
  rich : (⊤ : Class Φ).ExactSwaps → (⊤ : SubField Ω).Rich

class HasLimits : Prop where
  out {Φ : Lin} [Tensor Φ] [Complete Φ] {I : Type} {ι : I → Type} [∀ i, Finite (ι i)] (l : Filter I) [l.NeBot] (V : ∀ i, Rough Φ (ι i)) :
    (⊤ : SubField Φ).HasPackings → (∀ ε > 0, ∀ᶠ i in l ×ˢ l, (V i.1).Close ε (V i.2)) →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding Φ Ω) (A : Flags Ω), A.IsLine ∧ MadeOver Φ A ∧
        ∀ ε > 0, ∀ᶠ F in atTop, ∀ᶠ i in l, ((V i).map (j ·)).Close ε (truncate A F)

class Truncations : Prop where
  full {Ω : Lin} [Tensor Ω] [Complete Ω] {A : Flags Ω} {t : ℝ} : A.IsTripod → 0 ≤ t →
    ∀ᶠ F in atTop, exc ((truncate A F).A t) (truncate A F).zero = A.unit * t
  map {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (A : Flags Ω) (F : Finset A.space.I) :
    truncate (A.map j) F = (truncate A F).map (j ·)
  close {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} [A.IsLine] [A'.IsLine] : A.HasGraph A' →
    ∀ ε > 0, ∀ᶠ F in atTop ×ˢ atTop, (truncate A F.1).Close ε (truncate A' F.2)
  hasGraph {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} : A.IsTripod → A'.IsTripod →
    (∀ ε > 0, ∃ᶠ F in atTop ×ˢ atTop, (truncate A F.1).Close ε (truncate A' F.2)) → ∃ L, A.IsStraightGraph A' L

class Theory : Prop where
  [transitive : Transitive]
  [byRanks : ByRanks]
  [alike : Alike]
  [quotients : Quotients]
  [hasLimits : HasLimits]
  [truncations : Truncations]
  [lines : Lines.Theory]

attribute [instance] Theory.transitive Theory.byRanks Theory.alike Theory.quotients Theory.hasLimits Theory.truncations Theory.lines

end Tripod
end GaussianFoundations.Moduli
