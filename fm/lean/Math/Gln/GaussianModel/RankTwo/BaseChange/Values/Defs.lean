import Gln.GaussianModel.RankTwo.BaseChange.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter
open scoped BigOperators

variable {E k Ω : Lin} [Tensor E] [Tensor k] [Tensor Ω] {ι α : Type} [Finite ι]

def Fun.tuples : ∀ m : ℕ, Ultrafilter (Fin m → ℕ)
  | 0 => pure Fin.elim0
  | m + 1 => (tuples m).bind fun z => (hyperfilter ℕ).map (Fin.snoc (α := fun _ => ℕ) z)

def Fun.Samples [Fintype α] (ε : ℝ) (Y : (Fun k).Sub ι) (v : α → k.Sub ι) : Prop :=
  ∀ {K : Lin} [Tensor K] (σ : SitedFieldEmbedding k K) (C : K.Sub ι), |(𝔼 a, rk (C ⊓ σ (v a))) - rk (Fun.const K C ⊓ Fun.map σ Y)| ≤ ε

structure Fun.Flat (ε : ℝ) (A : (Fun k).Sub Unit) : Prop where
  pos : rk A < 1
  le (K : k.Sub Unit) : (1 - rk A) * (rk K - ε) ≤ exc (Fun.const k K) A

structure Fun.Presents (ε : ℝ) (A : (Fun k).Sub Unit) (C : k.Sub ι) (Y : (Fun k).Sub ι) : Prop where
  exc_le : exc (Fun.const k C) (A.pow ι ⊔ Y) ≤ (1 - rk A) * ε
  rk_le : rk Y ≤ rk C + ε

def CloseTables {β : Type} {m : ℕ} (f : SitedFieldEmbedding E k) (ε : ℝ) (v v' : β → Fin m → k.Sub ι) : Prop :=
  ∀ R : Set Site, R.Countable → ∃ (Q : Partition E (Fin m)) (Θ : E.Sub (Unit ⊕ Unit)), (∀ a, rk (Q a) = (m : ℝ)⁻¹) ∧ Q.In (On Rᶜ) ∧ IsPacking Θ ∧ On Rᶜ Θ ∧
    ∀ b, dist (turn (f Θ) ((Q.image f.toEmb).mix (v b))) ((Q.image f.toEmb).mix (v' b)) ≤ ε

namespace Surf
variable [Complete E] [Complete k] [Complete Ω] (S : Surf E)

def fieldOver (f : SitedFieldEmbedding E k) : SubField (Fun k) := (Fun.const k).range ⊔ S.V.field.image (Fun.map f)

structure Generic (j : SitedFieldEmbedding E Ω) (F : SubField Ω) (z : PartialFieldEmb S.V.field Ω) : Prop where
  le : j.range ≤ F
  rk_eq {ι : Type} [Finite ι] {C : Ω.Sub ι} {Y : (Fun E).Sub ι} : F C → S.V.field Y → rk (C ⊓ z Y) = rk (Fun.const Ω C ⊓ Fun.map j Y)

def Independent [LT α] (j : SitedFieldEmbedding E Ω) (F : SubField Ω) (z : α → PartialFieldEmb S.V.field Ω) : Prop :=
  ∀ a, S.Generic j (F ⊔ ⨆ b < a, (z b).range) (z a)

end Surf
end RankTwoForms
