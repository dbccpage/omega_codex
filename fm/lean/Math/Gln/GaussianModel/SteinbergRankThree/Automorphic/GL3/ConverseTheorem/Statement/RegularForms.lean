import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Sequences

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField ComplexConjugate Filter Polynomial
open Weights.Statement (Reps IsSystem rootsIn)

variable {k : Type} [Field k] [NumberField k]

def IsTempered (n f : ℕ) (α : Place k → Multiset ℂ) (Λ : ℂ → ℂ) : Prop :=
  ∃ (β : Place k → Multiset ℂ) (μ : Multiset ℂ) (f' : ℕ), IsCompleted β μ f' Λ ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧
    ∀ v, (β v).card = n ∧ (∀ z ∈ β v, ‖z‖ ≤ 1) ∧ (¬below v ∣ f → β v = α v)

variable (k) in
structure Twist (N : ℕ) where
  α : Place k → Multiset ℂ
  f : ℕ
  m : Multiset ℤ
  card_α (v) : (α v).card = N
  card_m : m.card = N
  selfDual (v) : α (bar v) = (α v).map conj
  tempered (v) : ∀ z ∈ α v, ‖z‖ ≤ 1 ∧ (¬below v ∣ f → ‖z‖ = 1)
  galois : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (Q : Place k → M[X]) (ρ : Reps 2 k M N) (e : M →+* ℂ) (w : ℕ),
    IsSystem Q ρ ∧ ∀ᶠ v in cofinite, rootsIn e (Q v) = (α v).map fun z : ℂ => z * (√(ResidueFieldSize v) ^ w : ℝ)
  standard : ∃ Λ, IsCompleted α (m.bind fun a => {(a.natAbs : ℂ), (a.natAbs : ℂ) + 1}) ((NumberField.discr k).natAbs ^ N * f) Λ
  dual : ∃ Λ, IsTempered (N ^ 2) f (fun v => tensor (α v) ((α v).map conj)) Λ ∧ meromorphicOrderAt Λ 1 = (-1 : ℤ)
  square : ∃ Λ, IsTempered (N ^ 2) f (fun v => tensor (α v) (α v)) Λ

def Twist.archConductor {N : ℕ} (T : Twist k N) : ℝ := (T.m.map fun a => (2 + (a.natAbs : ℝ)) ^ 2).prod

end AutomorphicGLn.Statement
