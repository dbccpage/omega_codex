import Gln.GaussianModel.RankTwo.Multipliers.Jets.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Finset

def IsTaylor {Ω : Lin} [Tensor Ω] (E X : Sys Ω) (m : ℕ) (H : ℕ → Ω.Sub Unit) (N A : Ω.Sub Unit) : Prop :=
  ∃ (g : ℕ → Perm Site) (S T : Set Site) (Y D : Ω.Sub Unit), Copies S T g ∧ S.Countable ∧ T.Countable ∧ On T Y ∧ On S N ∧ On S D ∧ sys ⊤ Y = E ∧ sys N D = X ∧
    A = (range m).sup (fun i => perm (g i) Y) ⊔ D ∧ H = fun r => atLeast (range m) (fun i => perm (g i) Y) r ⊓ N

structure Taylor {K : Ground} (E : Sys (Fun K.k)) (u : ℕ → ℕ) (X : ℕ → Sys (Fun K.k)) where
  ham : ℕ → ℕ → (Fun K.k).Sub Unit
  (source kernel rel : ℕ → (Fun K.k).Sub Unit)
  price : ℕ → ℝ
  top : Tendsto u (hyperfilter ℕ) atTop
  «over» : K.S.V.family.Over X
  isTaylor : ∀ᶠ n in hyperfilter ℕ, IsTaylor E (X n) (u n) (ham n) (source n) (kernel n)
  isMinimiser : ∀ᶠ n in hyperfilter ℕ, IsMinimiser K.S.V.const (price n) (source n) (kernel n) (rel n)

namespace Taylor
variable {K : Ground} {E : Sys (Fun K.k)} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} (J : Taylor E u X)

def ker (β : ℝ) (n : ℕ) : (Fun K.k).Sub Unit := J.ham n ⌈β * u n⌉₊ ⊔ J.rel n

def unit (n : ℕ) : ℝ := J.price n * exc (J.source n) (J.kernel n)

end Taylor
end RankTwoForms
