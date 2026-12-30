import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

variable (n) in
def orderSet (v : Place k) (j : ℕ) : Set (G k n) := {a | a ∈ atPlaces n {some v} ∧ HasOrder a v j}

structure IsReps (v : Place k) (j : ℕ) (R : Finset (G k n)) : Prop where
  mem : ∀ a ∈ R, a ∈ orderSet n v j
  unique : ∀ a ∈ orderSet n v j, ∃! b, b ∈ R ∧ a * b⁻¹ ∈ congruence n {v} 0

structure IsResidues (v : Place k) (a : G k n) (C : Finset (Fin n → Adele k)) : Prop where
  mem : ∀ c ∈ C, ∀ i, (c i).1 = 0 ∧ (∀ w ≠ v, (c i).2 w = 0) ∧ Divides v 0 (c i)
  unique (x : Fin n → Adele k) : (∀ i, Divides v 0 (x i)) → ∃! c, c ∈ C ∧ ∀ i, Divides v 0 (((x - c) ᵥ* (a⁻¹).1) i)

def Unram (B : Poly k) (F : G k n → ℂ) : Prop := ∀ x ∈ B.vars, Fixed (congruence n {x.1} 0) F

def hsym (α : Multiset ℂ) (j : ℕ) : ℂ := (α.map fun a => PowerSeries.mk (a ^ ·)).prod.coeff j

def IsUnramChar (v : Place k) (ψ : AddChar (Adele k) Circle) : Prop :=
  ∀ x : Adele k, x.1 = 0 → (∀ w ≠ v, x.2 w = 0) → (Divides v 0 x ↔ ∀ y, Divides v 0 y → ψ (x * y) = 1)

structure IsWhittakerAt (v : Place k) (ψ : AddChar (Adele k) Circle) (F : G k n → ℂ) : Prop where
  char : IsUnramChar v ψ
  left : ∀ u ∈ unipotent k n ∩ atPlaces n {some v}, ∀ g, F (u * g) = generic ψ u * F g
  fixed : Fixed (congruence n {v} 0) F

structure IsPrimeIdele (v : Place k) (ϖ : (Adele k)ˣ) : Prop where
  fst : ϖ.1.1 = 1
  snd : ∀ w ≠ v, ϖ.1.2 w = 1
  val : Valued.v (ϖ.1.2 v) = WithZero.exp (-1 : ℤ)

end AutomorphicGLn.Family
