import Gln.PCurvature.GrothendieckKatz.Statement
import Gln.PCurvature.GrothendieckKatz.Basic.ModP

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

section Ring

variable {k S M ι : Type} [Field k] [CommRing S] [Algebra k S] [CommRing M] [Algebra k M]
  [Algebra S M] [Fintype ι] [DecidableEq ι]

def iterMatrix (D : S → S) (A : Matrix ι ι S) : ℕ → Matrix ι ι S
  | 0 => 1
  | m + 1 => (iterMatrix D A m).map D + A * iterMatrix D A m

def tensorPowerLie (m : ℕ) (N : Matrix ι ι S) : Matrix (Fin m → ι) (Fin m → ι) S :=
  Matrix.of fun s t => ∑ a, ∑ j, if t = Function.update s a j then N (s a) j else 0

theorem tensorPowerLie_mulVec (m : ℕ) (N : Matrix ι ι S) (w : (Fin m → ι) → S) (s : Fin m → ι) :
    (tensorPowerLie m N *ᵥ w) s = ∑ a, ∑ j, N (s a) j * w (Function.update s a j) := by
  simp only [tensorPowerLie, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp

structure IsConnection (A : Derivation k S S → Matrix ι ι S) : Prop where
  add : ∀ D D', A (D + D') = A D + A D'
  smul : ∀ (a : S) D, A (a • D) = a • A D
  lie : ∀ D D' : Derivation k S S,
    A ⁅D, D'⁆ = (A D').map D - (A D).map D' + (A D * A D' - A D' * A D)

def Extends (D : Derivation k S S) (D' : Derivation k M M) : Prop :=
  ∀ z, D' (algebraMap S M z) = algebraMap S M (D z)

def IsFundamental (A : Derivation k S S → Matrix ι ι S) (Z : Matrix ι ι M) : Prop :=
  IsUnit Z.det ∧ ∀ (D : Derivation k S S) (D' : Derivation k M M), Extends D D' →
    Z.map D' = Z * (A D).map (algebraMap S M)

def PCurvatureMem (A : Derivation k S S → Matrix ι ι S) (𝔥 : Set (Matrix ι ι S)) (B : Set S)
    (p : ℕ) : Prop :=
  ∀ D D' : Derivation k S S, Set.MapsTo D B B → Set.MapsTo D' B B →
    (∀ f ∈ B, ∃ b ∈ B, D^[p] f = D' f + p * b) →
    ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ B, (iterMatrix D (A D) p - A D') i j = N i j + p * b

def DefinedOver (A : Derivation k S S → Matrix ι ι S) (B : Set S) : Prop :=
  ∀ D : Derivation k S S, Set.MapsTo D B B → ∀ i j, A D i j ∈ B

def MatrixPCurvaturesIn (A : Derivation k S S → Matrix ι ι S) (𝔥 : Set (Matrix ι ι S)) : Prop :=
  ∃ 𝓜 : Model k S, DefinedOver A 𝓜.B ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → PCurvatureMem A 𝔥 𝓜.B p

end Ring

section Field

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι] {n : ℕ}

def galoisLie (A : Derivation k L L → Matrix (Fin n) (Fin n) L) : Set (Matrix (Fin n) (Fin n) L) :=
  {N | ∀ (c : Construction) (W : Submodule L (c.Index n → L)),
    (∀ D : Derivation k L L, ∀ w ∈ W, D ∘ w + c.lieAct (A D) *ᵥ w ∈ W) →
    ∀ w ∈ W, c.lieAct N *ᵥ w ∈ W}

def PowersIn (D : L → L) (A : Matrix ι ι L) (𝔥 : Set (Matrix ι ι L)) : Prop :=
  ∀ ℓ : Matrix ι ι L →ₗ[L] L, (∀ N ∈ 𝔥, ℓ N = 0) → ZeroModP fun p => ℓ (iterMatrix D A p)

end Field

def CoordinateForm : Prop :=
  ∀ (k L ι : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [Fintype ι] [DecidableEq ι] (d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L)
    (A : Derivation k L L → Matrix ι ι L), IsTranscendenceBasis k x → IsDual x D → IsConnection A →
    (∀ i a b, ZeroModP fun p => iterMatrix (D i) (A (D i)) p a b) →
    ∃ Z : Matrix ι ι (AlgebraicClosure L), IsFundamental A Z

end GrothendieckKatz
