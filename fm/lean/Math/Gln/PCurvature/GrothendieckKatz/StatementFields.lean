import Mathlib

open scoped Matrix

namespace GrothendieckKatz

section Defs
variable (k : Type) [Field k] {L : Type} [Field L] [Algebra k L] {n m : ℕ}

def ZeroModP (c : ℕ → L) : Prop :=
  ∃ (R : Subalgebra ℤ L) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime → ∃ r ∈ R, c p = p * r

variable (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L)

def nabla (D : L → L) (v : Fin n → L) : Fin n → L :=
  fun a => D (v a) + ∑ l, (F l *ᵥ v) a * D (g l)

def IsIntegrable : Prop :=
  ∀ (D E : Derivation k L L) (v : Fin n → L),
    nabla F g ⇑⁅D, E⁆ v = nabla F g D (nabla F g E v) - nabla F g E (nabla F g D v)

def ZeroCurvature : Prop :=
  ∀ (D : Derivation k L L) (v : Fin n → L) (a : Fin n),
    ZeroModP fun p => (nabla F g D)^[p] v a - nabla F g (⇑D)^[p] v a

def Horizontal (v : Fin n → L) : Prop :=
  ∀ a, KaehlerDifferential.D k L (v a) + ∑ l, (F l *ᵥ v) a • KaehlerDifferential.D k L (g l) = 0

def Isotrivial : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M),
    IsScalarTower k L M ∧ FiniteDimensional L M ∧
    Submodule.span M {v | Horizontal k (fun l => (F l).map (algebraMap L M))
      (fun l => algebraMap L M (g l)) v} = ⊤

end Defs

def FunctionField : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n m : ℕ) (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L),
    IsIntegrable k F g → (ZeroCurvature k F g ↔ Isotrivial k F g)

def InCoordinates : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L)
    (A : Fin d → Matrix (Fin n) (Fin n) L),
    IsTranscendenceBasis k x → (∀ i j, D i (x j) = if i = j then 1 else 0) →
    (∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) →
    (∀ i a b, ZeroModP fun p =>
      (fun (v : Fin n → L) c => D i (v c) + (A i *ᵥ v) c)^[p] (Pi.single b 1) a) →
    Isotrivial k A x

end GrothendieckKatz
