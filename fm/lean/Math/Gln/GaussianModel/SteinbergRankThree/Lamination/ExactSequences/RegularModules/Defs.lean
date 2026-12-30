import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Pi

namespace SteinbergRankThree.Lam

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

def kos {ι : Type*} [LinearOrder ι] (q : ι → Module.End R V) (f : Finset ι → V) (S : Finset ι) : V :=
  ∑ c ∈ S, (-1 : ℤ) ^ (S.filter (· < c)).card • q c (f (S.erase c))

variable (R V) in
structure Scalars where
  m : ℕ
  q : ℝ → Fin m → Module.End R V
  commute {w} : 0 < w → ∀ c c', Commute (q w c) (q w c')

namespace Scalars

variable (Q : Scalars R V) (M : ℝ → Submodule R V)

def Graded : Prop := ∀ v ≥ 0, ∀ w > 0, ∀ c, ∀ x ∈ M v, Q.q w c x ∈ M (v + w)

structure Regular : Prop where
  graded : Q.Graded M
  exact : ∀ v ≥ 0, ∀ w > 0, ∀ f : Finset (Fin Q.m) → V, (∀ S, f S ∈ M (v + S.card * w)) → kos (Q.q w) f = 0 →
    ∃ g : Finset (Fin Q.m) → V, (∀ S, g S ∈ M (v + S.card * w)) ∧ kos (Q.q w) g = f

def pi (κ : Type*) : Scalars R (κ → V) where
  m := Q.m
  q w c := (Q.q w c).compLeft κ
  commute h c c' := LinearMap.ext fun x => funext fun k => LinearMap.congr_fun (Q.commute h c c') (x k)

end Scalars

end SteinbergRankThree.Lam
