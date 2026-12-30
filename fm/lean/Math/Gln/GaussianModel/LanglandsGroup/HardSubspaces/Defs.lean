import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Equiv
open scoped BigOperators

namespace Hard
variable {L : Lin} {α : Type*} [Fintype α] {R n : ℕ}

section
variable [Ranked L] (Q : Partition L α)

open Classical in
def summands (A : Set α) : L.Sub Unit := ({a | a ∈ A} : Finset α).sup Q

def projection (A : Set α) (X : L.Sub Unit) : L.Sub Unit := (X ⊔ summands Q Aᶜ) ⊓ summands Q A

def cutWidth (X : L.Sub Unit) (A : Set α) : ℝ := rk X - rk (X ⊓ summands Q A) - rk (X ⊓ summands Q Aᶜ)

def wd (X : L.Sub Unit) (c : α → ℝ) : ℝ := ∫ τ, cutWidth Q X {a | τ < c a}

def charge (y y' : Fin R → Fin n → Bool) (π : Perm (Fin R)) : ℝ := (∑ i, ∑ l, if y' i l = y (π i) l then 1 else -1) / √(R * n)

def meanWidth (Q : Partition L (Perm (Fin R))) (y : Fin R → Fin n → Bool) (X : L.Sub Unit) : ℝ := 𝔼 y', wd Q X (charge y y')

def shuffle (Q : Partition L (Perm (Fin R))) : L.Sub ((Fin R → Bool) ⊕ (Fin R → Bool)) := Q.mix fun π => relOfMat (.pull (· ∘ π))

def shuffled (Q : Partition L (Perm (Fin R))) (X : L.Sub Unit) : ℝ := dist ((shuffle Q).relImage (X.pow _)) (X.pow _) / 2 ^ R

end

structure HardFlag [Sited L] (k : SubField L) (C : ℝ) (n : ℕ) (ε : ℝ) where
  R : ℕ
  word : Fin R → Fin n → Bool
  Q : Partition L (Perm (Fin R))
  Q_mem (π) : k (Q π)
  F : ℝ → L.Sub Unit
  F_mem (τ) : k (F τ)
  antitone : Antitone F
  finite : (Set.range F).Finite
  eq_top {τ} : τ ≤ 0 → F τ = ⊤
  eq_bot {τ} : 1 < τ → F τ = ⊥
  lowers (i h τ) : projection Q {π | π i = h} (F τ) ≤ F (τ - C / √R)
  wide : 1 / C ≤ ∫ τ, meanWidth Q word (F τ)
  still : ∫ τ, shuffled Q (F τ) ≤ ε

end Hard

def Hard {L : Lin} [Sited L] (k : SubField L) : Prop :=
  ∃ C ≥ 1, ∀ η > 0, ∃ᶠ n : ℕ in atTop, Nonempty (Hard.HardFlag k C n (η / Real.log n))

end LanglandsGroupTheory
