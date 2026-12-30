import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group

noncomputable section

open PeriodRingTheory FontaineMazurTheory.Traces FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local.Periods

variable (ℓ : ℕ) [Fact ℓ.Prime] {I : Type} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing}

structure Operators (E : Elements S β) (k : I → ℕ) where
  ring : I → Subalgebra ℤ_[ℓ] (Bmax ℓ)
  twoPiI_mem : ∀ i, twoPiI ℓ ∈ ring i
  fr_mem : ∀ i, Set.MapsTo fr (ring i : Set (Bmax ℓ)) (ring i)
  op : (∀ i, ring i) →+* AddMonoid.End (E.El fun i => ZMod (ℓ ^ k i))
  op_eq : ∀ (b : ∀ i, ring i) (c : I → ℤ_[ℓ]), (∀ i, (b i : Bmax ℓ) - algebraMap _ _ (c i) ∈ deep ℓ) →
    ∀ x, op b x = E.map (fun i => AddMonoidHom.mulLeft ((c i).toZModPow (k i))) x
  bijective : Function.Bijective (op fun i => ⟨_, twoPiI_mem i⟩)

namespace Operators

variable {ℓ} {E : Elements S β} {k : I → ℕ} (O : Operators ℓ E k) {n κ : Type} [Fintype n] [Fintype κ]

def frob (j : I → ℕ) (b : ∀ i, O.ring i) (i : I) : O.ring i := ⟨fr^[j i] (b i), (O.fr_mem i).iterate _ (b i).2⟩

def Obeys (w : ℕ) (Ψ : I → κ → n → Bmax ℓ) (j : I → ℕ) (c : κ → E.El fun i => ZMod (ℓ ^ k i))
    (m : n → E.El fun i => ZMod (ℓ ^ k i)) : Prop :=
  ∀ (x : n → ∀ i, O.ring i) (y : κ → ∀ i, O.ring i),
    (∀ i b, ∃ z ∈ O.ring i, ∑ a, x a i * Ψ i b a + y b i * twoPiI ℓ ^ w = ℓ ^ k i * z) →
    ∑ a, O.op (O.frob j (x a)) (m a) + ∑ b, O.op (O.frob j (y b)) (c b) = 0

end Operators

end FontaineMazurTheory.Local.Periods
