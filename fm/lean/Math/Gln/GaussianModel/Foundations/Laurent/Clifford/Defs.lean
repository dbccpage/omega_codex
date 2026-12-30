import Mathlib

namespace GaussianFoundations.Laurent
open Set
variable (G : Type*) [Group G] [TopologicalSpace G]

structure Irrep where
  dim : ℕ
  hom : G →* Matrix (Fin dim) (Fin dim) ℂ
  continuous : Continuous hom
  star_eq (g : G) : star (hom g) = hom g⁻¹
  dim_pos : 0 < dim
  schur (A : Matrix (Fin dim) (Fin dim) ℂ) : (∀ g, Commute A (hom g)) → ∃ c : ℂ, A = c • 1

structure Tower.Term where
  b : ℝ
  b' : ℝ
  rep : Irrep G
  C : Matrix (Fin rep.dim) (Fin rep.dim) ℂ

variable {G} (j : Irrep G → ℂ)

noncomputable def Irrep.H (ρ : Irrep G) (s t : ℝ × G) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  ((s.1 : ℂ) ^ (-j ρ) * (t.1 : ℂ) ^ (1 + j ρ)) • ρ.hom (s.2⁻¹ * t.2)

noncomputable def Tower.Term.eval (φ : Tower.Term G) (s t : ℝ × G) : ℝ :=
  φ.b + φ.b' * s.1 + (φ.C * φ.rep.H j s t).trace.re

structure Tower where
  k : ℕ → ℕ
  h : ℕ → Tower.Term G
  lo : ℕ → ℚ
  mid : ℕ → ℚ
  hi : ℕ → ℚ
  k_pos (i) : 2 ≤ i → 1 ≤ k i
  k_lt (i) : 2 ≤ i → k i < i
  zero : lo 0 = 1 / 2 ∧ mid 0 = 1 / 2 ∧ hi 0 = 1 / 2
  one : lo 1 = 3 / 4 ∧ mid 1 = 1 ∧ hi 1 = 5 / 4
  hi_lt (i) : hi i < lo (i + 1)
  maps (i) : 2 ≤ i → ∀ s : ℝ × G, s.1 ∈ Icc (lo (k i) : ℝ) (hi (k i)) → (h i).eval j s (1 / 2, 1) ∈ Ioo (lo i : ℝ) (hi i)
  mid_eq (i) : 2 ≤ i → mid i = (h i).eval j (mid (k i), 1) (1 / 2, 1)

namespace Tower
variable {j} (T : Tower j)

def centre (i : ℕ) : ℝ × G := (T.mid i, 1)

structure Solves (s : ℕ → ℝ × G) : Prop where
  zero : s 0 = (1 / 2, 1)
  eq (i) : 2 ≤ i → (s i).1 = (T.h i).eval j (s (T.k i)) (1 / 2, 1)

def boundarySolutions (η : ℝ) : Set (ℕ → ℝ × G) := {s | T.Solves s ∧ ((s 1).1 = 1 - η ∨ (s 1).1 = 1 + η)}

inductive Harmonic : ((ℕ → ℝ × G) → ℝ) → Prop
  | term (φ : Term G) {i l : ℕ} : l < i → Harmonic fun s => φ.eval j (s i) (s l) - φ.eval j (T.centre i) (T.centre l)
  | add {u v} : Harmonic u → Harmonic v → Harmonic (u + v)

end Tower

variable (G) in
structure Towers : Prop where
  re_nonneg (ρ) : 0 ≤ (j ρ).re
  trivial (ρ) : j ρ = 0 → ∀ g, ρ.hom g = 1
  existsMemBoundary (T : Tower j) (u) : T.Harmonic u → ∀ η : ℚ, 0 < η → η < 1 / 4 → ∃ s ∈ T.boundarySolutions η, u s ≤ 0

end GaussianFoundations.Laurent
