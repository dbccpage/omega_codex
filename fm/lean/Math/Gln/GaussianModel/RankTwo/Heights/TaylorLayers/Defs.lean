import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Tilings

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Real

section
variable {k : Lin} [Tensor k] {ι α β : Type} [Finite ι] [Finite α]

def tuple (n : α → β) (g : α → Equiv.Perm Site) (X : β → k.Sub ι) : k.Sub (α × ι) := pi fun a => perm (g a) (X (n a))

structure Covers (T : Set Site) (P : SubField k) (X : ℕ → β → k.Sub ι) (Y : β → k.Sub ι) : Prop where
  rk_eq (j n) : rk (X j n) = rk (Y n)
  le (j) {α : Type} [Finite α] (n : α → β) {g : α → Equiv.Perm Site} {Z} : (∀ a, ∀ s ∈ T, g a s = s) → On Tᶜ Z → rk (tuple n g (X j) ⊓ Z) ≤ rk (tuple n g Y ⊓ Z)
  tendsto {α : Type} [Finite α] (n : α → β) {g : α → Equiv.Perm Site} {Z} : (∀ a, ∀ s ∈ T, g a s = s) → On Tᶜ Z → P Z →
    Tendsto (fun j => rk (tuple n g (X j) ⊓ Z)) atTop (nhds (rk (tuple n g Y ⊓ Z)))

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

variable {γ : Type} [Fintype γ]

def meanRankModulo (x : PrimePlace L) (θ : ℝ) (ξ : Posn) (c : γ → Posn) (A : Posn → L.Sub ι) (Z : L.Sub ι) : ℝ :=
  (∑ k, Q.reductionRankModulo x θ (A (ξ + c k + x.1.frob)) Z) / Fintype.card γ

structure Imitates (P : SubField L) (T : Set Site) (δ : ℝ) (ξ : Posn) (c : γ → Posn) (ε : ℝ) (X : L.Sub ι) (A : Posn → L.Sub ι) : Prop where
  le {P' : SubField L} {Z} : P ≤ P' → P' Z → On Tᶜ Z → ∀ᶠ x in Q.hugeFor P', exc X Z ≤ meanRankModulo Q x δ ξ c A Z + ε
  ge {θ} : 0 < θ → ∀ᶠ x in Q.hugeFor P, ∀ Z, On Tᶜ Z → meanRankModulo Q x θ ξ c A Z ≤ Q.reductionRankModulo x θ X Z + ε + 3 * Nat.card ι * θ / δ

class Imitations : Prop where
  out (ι β : Type) [Finite ι] [Finite β] (R : ℝ) {ε : ℝ} : 0 < ε → ∃ C > 0, ∀ (P) (A : β → Posn → L.Sub ι) (H δ ℓ : ℝ) (S : Set Site), Θ.field ≤ P →
    (∀ b, Q.IsFn P (A b) ∧ Square.BoundedAtBothEndsCost P H H (A b)) → 0 < δ → δ ≤ H → 1 ≤ H → 0 < ℓ → sideOf ℓ ≤ 2⁻¹ → S.Countable →
    ∃ (ℓ' : ℝ) (N : ℕ) (c : Fin N → Posn), Tiling ℓ ℓ' c ∧ ∀ ξ : Posn, |ξ.1| ≤ R →
    ∃ (T : Set Site) (X : β → L.Sub ι), T.Countable ∧ Disjoint S T ∧ (∀ b, P (X b) ∧ Bdl (X b) ∧ ht (X b) ≤ C * H / ℓ) ∧
      ∀ (α : Type) [Finite α] (n : α → β) (g : α → Equiv.Perm Site), (∀ a, ∀ s ∈ T, g a s = s) →
        Imitates Q P T δ ξ c (Nat.card α * ε) (tuple n g X) fun t => tuple n g (A · t)

end RankTwoForms.Heights.Thick
