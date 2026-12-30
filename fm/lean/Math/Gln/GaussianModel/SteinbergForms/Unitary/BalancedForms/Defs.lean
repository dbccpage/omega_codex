import Gln.GaussianModel.SteinbergForms.Minors.VerticalCochain

namespace SteinbergForms.Unitary
open Minors

variable {m : ℕ} {C E : Type} [AddCommGroup E] [Module ℝ E]

structure IsHecke (q : ℕ) (e : Fin (m + 1) → Module.End ℝ E) : Prop where
  one_lt : 1 < q
  two_le : 2 ≤ m
  finite : FiniteDimensional ℝ E
  idem (k) : e k * e k = e k
  comm {k l} : k ≠ l + 1 → l ≠ k + 1 → Commute (e k) (e l)
  braid (k) : (q + 1 : ℝ) ^ 2 • (e k * e (k + 1) * e k - e (k + 1) * e k * e (k + 1)) = (q : ℝ) • (e k - e (k + 1))
  inner : ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ (∀ x ≠ 0, 0 < B x x) ∧ ∀ k x y, B (e k x) y = B x (e k y)
  free {x} : (∀ k, e k x = x) → x = 0

structure IsClifford (c d : Fin (m + 1) → Module.End ℝ E) : Prop where
  cc (k l) : c k * c l + c l * c k = 0
  dd (k l) : d k * d l + d l * d k = 0
  dc (k l) : d k * c l + c l * d k = if k = l then 1 else 0

noncomputable def normal (q : ℕ) (c d : Fin (m + 1) → Module.End ℝ E) (k : Fin (m + 1)) : Module.End ℝ E :=
  c k * (d k - (q + 1 : ℝ)⁻¹ • ((q : ℝ) • d (k - 1) + d (k + 1)))

noncomputable def walls (q : ℕ) (e c d : Fin (m + 1) → Module.End ℝ E) (S : Set (Fin (m + 1))) : Submodule ℝ E :=
  ⨅ k ∉ S, (e k + normal q c d k).eqLocus .id

def ofDegree (c d : Fin (m + 1) → Module.End ℝ E) (p : ℕ) : Submodule ℝ E := (∑ k, c k * d k).eqLocus ((p : ℝ) • .id)

def IsChain (V : Set C → Submodule ℝ E) (z : List C → E) : Prop := z [] = 0 ∧ ∀ l, z l ∈ V {v | v ∈ l}

def Acyclic (V : Set C → Submodule ℝ E) : Prop := ∀ z, IsChain V z → delta z = 0 → ∃ w, IsChain V w ∧ delta w = z

end SteinbergForms.Unitary
