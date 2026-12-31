import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredBoxValues
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Defs
import Gln.GaussianModel.RankTwo.Planes.Shadows.LiouvilleReductions

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Letters
open Shadow (marked IsLiouvilleReduction)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Basics] [Heights] {n : Ideal FldInt} [Letters.Clear n]

structure Spelling (F : Frame W (area τ)) (Γ Γ₀ : Grid) (S : Set Site) (Y : Γ.Tile n → L.Sub Unit) (A : ℝ) where
  J : Set Site
  countable : S.Countable ∧ J.Countable
  disjoint : Disjoint S J
  lip : ℝ
  one_le : 1 ≤ lip
  word : Board → Level n → Word L (Γ.Tile n) S J
  bounded (P k) : (word P k).Bounded A
  size {P l} (k) : P.Bound l → (word P k).Size W (A * l)
  close {V h P Q u} (k) : Modulus W V → Linked W n lip V h P Q u → (word P (k * u)).Close (word Q k) V (A * h)
  unstable : Gauge W n A lip
  unstable_nonneg (P k) : 0 ≤ unstable.count P k
  unstable_one (k) (i : ℕ) : i ≤ 1 → unstable.count (.free (dil (.mu ^ i))⁻¹ 1 rfl) k = 0
  unstable_eq (P k) : unstable.count P k = 1 / 2 - rk (Γ₀.pascal F k P) / (P.s * P.w)
  rk_word (P k) : rk (word P k).sub / Fintype.card (Γ.Tile n) = rk (Γ.pascal F k P ⊓ marked _ Y) / Γ.unit P / 4
  sols_word (P k) {Λ : Lin} [Ranked Λ] {φ : Spec L Λ} (E : Γ.Tile n → L.Sub Unit) : IsLiouvilleReduction φ → (∀ t, On S (E t) ∧ Neutral (E t)) →
    sols (φ (word P k).sub) (φ <| E ·) = rk (φ (Γ.pascal F k P ⊓ marked _ Y) ⊓ marked _ (φ <| E ·)) / Γ.unit P / 4

@[reducible] def Spelling.alphabet {F : Frame W (area τ)} {Γ Γ₀ S A} {Y : Γ.Tile n → _} (X : Spelling F Γ Γ₀ S Y A) : Alphabet W n A :=
  { X with T := Γ.Tile n, S }

class Spellings : Prop where
  out (ϱ ϱ₀ : ℝ) : stableSide ≤ ϱ₀ → ∃ A ≥ 1, ∀ {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ)) (Γ Γ₀ : Grid) {n : Ideal FldInt} [Letters.Clear n]
    {S : Set Site} (Y : Γ.Tile n → L.Sub Unit), Γ.side = ϱ → Γ₀.side = ϱ₀ → S.Countable → Disjoint S F.sites → (∀ t, On S (Y t) ∧ Neutral (Y t)) →
      Nonempty (Spelling F Γ Γ₀ S Y A)

end RankTwoForms.Planes.Codes
