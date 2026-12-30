import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise

noncomputable section

open Real FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local.Lattice

abbrev RealDigits (M : ℕ) := ZMod M × ZMod M

abbrev Digit (R : Type) (M : ℕ) := R × RealDigits M

abbrev Reg (ι R : Type) (M : ℕ) := Matrix ι ι R × Matrix ι ι (RealDigits M)

abbrev Mat (ι R : Type) := Matrix ι ι (R × ℂ)

section

variable {ι R : Type} {M : ℕ}

def realDigits (M : ℕ) (z : ℂ) : RealDigits M := ((⌊M * z.re⌋ : ℤ), (⌊M * z.im⌋ : ℤ))

def realLift (w : RealDigits M) : ℂ := ⟨w.1.val / M, w.2.val / M⟩

def dig (M : ℕ) (z : R × ℂ) : Digit R M := (z.1, realDigits M z.2)

def lift (w : Digit R M) : R × ℂ := (w.1, realLift w.2)

def entry (m : Reg ι R M) (j l : ι) : Digit R M := (m.1 j l, m.2 j l)

def matrixDigits (M : ℕ) (a : Mat ι R) : Reg ι R M := (a.map Prod.fst, a.map fun z => realDigits M z.2)

def lifts (m : Reg ι R M) : Mat ι R := .of fun j l => lift (entry m j l)

variable [Fintype ι] [CommRing R]

def scale (c : R × ℂ) (z : Digit R M) : Digit R M := dig M (c * lift z)

def act (a b : Mat ι R) (m : Reg ι R M) : Reg ι R M := matrixDigits M (a * lifts m * b)

def line (a : Mat ι R) (z : Digit R M) : Reg ι R M := matrixDigits M (lift z • a)

def form (a : Mat ι R) (m : Reg ι R M) : Digit R M := dig M (a * lifts m).trace

def figure : Bool → Mat ι R → Set (Digit R M) → Set (Reg ι R M)
  | true, a, D => line a '' D
  | false, a, D => almostPreimage (form a) D

def tail (M : ℕ) (kind : Bool) (N : Ideal R) : AddSubgroup (Digit R M) :=
  N.toAddSubgroup.prod (bif kind then ⊤ else ⊥)

def tails (ι : Type) (M : ℕ) (kind : Bool) (N : Ideal R) : AddSubgroup (Reg ι R M) where
  carrier := {m | ∀ j l, entry m j l ∈ tail M kind N}
  zero_mem' _ _ := zero_mem _
  add_mem' h k j l := add_mem (h j l) (k j l)
  neg_mem' h j l := neg_mem (h j l)

end

variable {I ι : Type} (S : Scale I) {R B : I → Type} [∀ i, CommRing (R i)] [∀ i, AddCommGroup (B i)] {M : I → ℕ}

def Mild (c : I → ℝ) : Prop := ∃ f, S.Small f ∧ ∀ i, c i ≤ exp (f i)

def MildMat (a : ∀ i, Mat ι (R i)) : Prop := ∀ j l, Mild S fun i => ‖(a i j l).2‖

def IsComplement (D : ∀ i, Set (B i)) (N : ∀ i, AddSubgroup (B i)) : Prop :=
  ∃ low : ∀ i, B i → B i, (∀ i z, z - low i z ∈ N i) ∧ (∀ i z z', z - z' ∈ N i → low i z = low i z') ∧
    S.Within low D ∧ S.Close (fun i (z : D i) => low i z) fun _ z => z

structure IsDigitSet (D : ∀ i, Set (Digit (R i) (M i))) (N : Bool → ∀ i, Ideal (R i)) : Prop where
  approx : S.IsApprox D
  complement : ∀ kind, IsComplement S D fun i => tail (M i) kind (N kind i)

end FontaineMazurTheory.Local.Lattice
