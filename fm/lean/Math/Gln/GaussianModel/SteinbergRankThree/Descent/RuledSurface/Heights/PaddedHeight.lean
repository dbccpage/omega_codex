import Gln.GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity

namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Slopes
variable {L : Lin} [Tensor L] [Degrees L] {ι : Type} [Finite ι]

structure IsTwist (ι : Type) [Finite ι] (A : L.Sub Unit) (y Λ ε : ℝ) : Prop where
  bdl : Bdl A
  rk_lt : rk A < 1
  ht_le : ht A ≤ (1 - rk A) * (y + ε)
  untwist {Y G : L.Sub ι} {m} : Indep Y A → (∀ X, Bdl X → m ≤ ht X + Λ * dist X Y) → Bdl G → A.pow ι ≤ G →
    (1 - rk A) * (m - ε) + y * (Nat.card ι - rk G) ≤ ht G + Λ * dist G (Y ⊔ A.pow ι)

structure Fine (F : Set (L.Sub Unit)) : Prop where
  bdl {X} : X ∈ F → Bdl X
  perm {X} (g) : X ∈ F → perm g X ∈ F
  sup {X Y} : X ∈ F → Y ∈ F → X ⊔ Y ∈ F
  ht_sup {X Y} : X ∈ F → Y ∈ F → Indep X Y → ht (X ⊔ Y) = (1 - rk Y) * ht X + (1 - rk X) * ht Y
  small {s ε : ℝ} : 0 < s → 0 < ε → ∃ Y ∈ F, 0 < ht Y ∧ ∀ X ≤ Y, Bdl X → (1 - ε) * ht Y ≤ ht X + s * exc Y X

structure Padded (k : SubField L) : Prop where
  div (D : L.Div) : D = 0
  invariant : Invariant L
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : k X → Neutral X
  ht_sup_le {ι : Type} [Finite ι] {X : L.Sub ι} {B : L.Sub Unit} : Bdl X → Bdl B → Indep X B →
    ht (X ⊔ B.pow ι) ≤ (1 - rk B) * ht X + (Nat.card ι - rk X) * ht B
  generates (ι : Type) [Finite ι] {κ : Type} [Finite κ] {Z : L.Sub κ} {v y Λ ε : ℝ} {R : Set Site} : Bdl Z → SlopesGe 0 ⊥ Z (-v) → 0 < v → v < y →
    0 < Λ → 0 < ε → R.Countable → ∃ A S, IsTwist ι A y Λ ε ∧ On Rᶜ A ∧ Indep Z A ∧ k S ∧ dist (S ⊔ A.pow κ) (Z ⊔ A.pow κ) ≤ ε * (1 - rk A)
  fine : ∃ F : Set (L.Sub Unit), Fine F

end SteinbergRankThree.Descent.Heights
