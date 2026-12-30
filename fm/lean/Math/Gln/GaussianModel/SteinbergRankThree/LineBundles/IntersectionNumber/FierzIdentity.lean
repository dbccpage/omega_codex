import Mathlib

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Finset Function Equiv

variable {V : Type*}

abbrev Tri := Fin 5 × Fin 5 × Fin 5

def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

namespace Tri

def map (π : Fin 5 → Fin 5) (A : Tri) : Tri := (π A.1, π A.2.1, π A.2.2)

abbrev Avoids (A : Tri) (v : Fin 5) : Prop := A.1 ≠ v ∧ A.2.1 ≠ v ∧ A.2.2 ≠ v

def area (A : Tri) (z : Fin 5 → ℝ × ℝ) : ℝ := cross (z A.2.1 - z A.1) (z A.2.2 - z A.1)

def sign : Tri → Tri → ℤ
  | (i, j, k), B => if B = (i, j, k) ∨ B = (j, k, i) ∨ B = (k, i, j) then 1 else if B = (j, i, k) ∨ B = (i, k, j) ∨ B = (k, j, i) then -1 else 0

theorem area_eq {A B : Tri} (h : A.sign B ≠ 0) (z) : A.area z = A.sign B * B.area z := by
  obtain ⟨i, j, k⟩ := A
  rw [sign] at h ⊢
  split_ifs at h ⊢ with a b
  · obtain rfl | rfl | rfl := a <;> simp [area, cross] <;> ring
  · obtain rfl | rfl | rfl := b <;> simp [area, cross] <;> ring
  · exact absurd rfl h

theorem cocycle (i j k l z) : area (j, k, l) z = area (i, k, l) z - area (i, j, l) z + area (i, j, k) z := by simp [area, cross]; ring

theorem pluecker (o i j k l z) :
    area (o, i, j) z * area (o, k, l) z = area (o, i, k) z * area (o, j, l) z - area (o, i, l) z * area (o, j, k) z := by
  simp [area, cross]; ring

def size (A : Tri) (d : V → V → ℝ × ℝ) (J : Fin 5 → V) : ℝ := cross (d (J A.1) (J A.2.1)) (d (J A.1) (J A.2.2))

theorem size_update {A : Tri} {v} (h : A.Avoids v) (d) (J : Fin 5 → V) (x) : A.size d (update J v x) = A.size d J := by simp [size, h.1, h.2.1, h.2.2]

end Tri

def Adds (μ : (Fin 5 → V) → ℝ) (d : V → V → ℝ × ℝ) : Prop := ∀ J, μ J ≠ 0 → ∀ i j k, d (J j) (J k) = d (J i) (J k) - d (J i) (J j)

theorem Adds.size {μ d} (h : Adds (V := V) μ d) {J} (n : μ J ≠ 0) (i) (A : Tri) : A.size d J = A.area fun j => d (J i) (J j) := by
  rw [Tri.size, Tri.area, h J n i, h J n i A.1]

variable [Fintype V]

structure IsBalanced (μ : (Fin 5 → V) → ℝ) (d : Fin 3 → V → V → ℝ × ℝ) : Prop where
  symm (π : Perm (Fin 5)) (J) : μ (J ∘ π) = μ J
  adds (n) : Adds μ (d n)
  unit {A : Tri} {v J} : A.Avoids v → A.size (d 0) J ≠ 0 → ∑ x, μ (update J v x) = 0 ∧ ∀ n, ∑ x, μ (update J v x) • d n (J A.1) x = 0

def total (μ : (Fin 5 → V) → ℝ) (d : Fin 3 → V → V → ℝ × ℝ) (A B C D : Tri) : ℝ :=
  ∑ J, μ J * (A.size (d 0) J * B.size (d 0) J * C.size (d 1) J * D.size (d 2) J)

theorem total_comm (μ d) (A B C D) : total (V := V) μ d A B C D = total μ d B A C D := by simp only [total, mul_comm (A.size _ _)]

theorem sum_eq_zero_of_update {F : (Fin 5 → V) → ℝ} (v) (h : ∀ J, ∑ x, F (update J v x) = 0) : ∑ J, F J = 0 := by
  rw [← (Fin.insertNthEquiv (fun _ => V) v).sum_comp, Fintype.sum_prod_type_right]
  exact sum_eq_zero fun J _ => by simpa [Fin.insertNthEquiv] using h (v.insertNth (J 0) J)

namespace IsBalanced

variable {μ : (Fin 5 → V) → ℝ} {d : Fin 3 → V → V → ℝ × ℝ} (h : IsBalanced μ d)
include h

theorem sum_size {A : Tri} {v J} (a : A.Avoids v) (z : A.size (d 0) J ≠ 0) (B : Tri) (n) : ∑ x, μ (update J v x) * B.size (d n) (update J v x) = 0 := by
  obtain ⟨u, w⟩ := h.unit a z
  let p (j) := if j = v then 0 else d n (J A.1) (J j)
  let ε (j) : ℝ := if j = v then 1 else 0
  let F (q : ℝ × ℝ) := B.area fun j => p j + ε j • q
  have e (x) : μ (update J v x) * B.size (d n) (update J v x) = F 0 * μ (update J v x) +
      (F (1, 0) - F 0) * (μ (update J v x) • d n (J A.1) x).1 + (F (0, 1) - F 0) * (μ (update J v x) • d n (J A.1) x).2 := by
    by_cases m : μ (update J v x) = 0
    · simp [m]
    have : B.size (d n) (update J v x) = F (d n (J A.1) x) := by
      rw [(h.adds n).size m A.1]; refine congrArg B.area (funext fun j => ?_)
      by_cases c : j = v <;> simp [p, ε, c, a.1]
    rw [this]; simp [F, Tri.area, cross]; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← Prod.fst_sum, ← Prod.snd_sum, u, w]; simp

theorem dead (A B C D : Tri) (k : ∃ v, A.Avoids v ∧ (C.Avoids v ∧ D.Avoids v ∨ B.Avoids v ∧ (C.Avoids v ∨ D.Avoids v)) := by decide) :
    total μ d A B C D = 0 := by
  obtain ⟨v, a, k⟩ := k
  refine sum_eq_zero_of_update v fun J => ?_
  simp only [Tri.size_update a]
  by_cases z : A.size (d 0) J = 0
  · simp [z]
  have s (c : ℝ) (B : Tri) (n) : ∑ x, c * (μ (update J v x) * B.size (d n) (update J v x)) = 0 := by rw [← mul_sum, h.sum_size a z, mul_zero]
  obtain ⟨p, q⟩ | ⟨p, q | q⟩ := k <;> simp only [Tri.size_update p, Tri.size_update q]
  · exact .trans (sum_congr rfl fun _ _ => by ring) (s (A.size (d 0) J * C.size (d 1) J * D.size (d 2) J) B 0)
  · exact .trans (sum_congr rfl fun _ _ => by ring) (s (A.size (d 0) J * B.size (d 0) J * C.size (d 1) J) D 2)
  · exact .trans (sum_congr rfl fun _ _ => by ring) (s (A.size (d 0) J * B.size (d 0) J * D.size (d 2) J) C 1)

theorem perm (A B C D A' B' C' D' : Tri) (s : ℤ) (k : s ≠ 0 ∧ ∃ π : Perm (Fin 5),
    (A.map π).sign A' * (B.map π).sign B' * (C.map π).sign C' * (D.map π).sign D' = s := by decide +kernel) :
    total μ d A B C D = s * total μ d A' B' C' D' := by
  obtain ⟨n, π, rfl⟩ := k
  simp only [mul_ne_zero_iff] at n
  rw [total, total, mul_sum, ← (arrowCongr π.symm (.refl V)).sum_comp]
  refine sum_congr rfl fun J _ => ?_
  change μ (J ∘ π) * ((A.map π).size _ J * (B.map π).size _ J * (C.map π).size _ J * (D.map π).size _ J) = _
  rw [h.symm]
  by_cases m : μ J = 0
  · simp [m]
  simp only [(h.adds _).size m 0, Tri.area_eq n.1.1.1, Tri.area_eq n.1.1.2, Tri.area_eq n.1.2, Tri.area_eq n.2]; push_cast; ring

theorem fierz : 3 * total μ d (0, 1, 2) (0, 3, 4) (0, 1, 2) (0, 3, 4) = total μ d (0, 1, 2) (0, 1, 2) (0, 3, 4) (0, 3, 4) := by
  have c (i j k l) (A B C : Tri) :
      total μ d A (j, k, l) B C = total μ d A (i, k, l) B C - total μ d A (i, j, l) B C + total μ d A (i, j, k) B C ∧
      total μ d A B (j, k, l) C = total μ d A B (i, k, l) C - total μ d A B (i, j, l) C + total μ d A B (i, j, k) C ∧
      total μ d A B C (j, k, l) = total μ d A B C (i, k, l) - total μ d A B C (i, j, l) + total μ d A B C (i, j, k) ∧
      total μ d (3, i, j) (3, k, l) B C = total μ d (3, i, k) (3, j, l) B C - total μ d (3, i, l) (3, j, k) B C := by
    simp only [total, ← sum_sub_distrib, ← sum_add_distrib]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine sum_congr rfl fun J _ => ?_ <;> by_cases m : μ J = 0
    any_goals simp only [m, zero_mul, sub_zero, add_zero]
    all_goals simp only [(h.adds _).size m 0]
    iterate 3 rw [Tri.cocycle i j k l]; ring
    rw [Tri.pluecker]; ring
  have := (c 1 2 3 4 (0, 1, 2) (0, 1, 3) (0, 3, 4)).1
  have := (c 0 2 3 4 (0, 1, 2) (0, 1, 3) (2, 3, 4)).2.1
  have := (c 0 1 3 4 (0, 1, 2) (0, 3, 4) (0, 1, 2)).1
  have := (c 0 1 2 3 (0, 1, 2) (0, 3, 4) (0, 3, 4)).1
  have := (c 0 1 3 4 (0, 1, 2) (0, 3, 4) (1, 2, 3)).2.2.1
  have := (c 0 1 2 4 0 (0, 1, 2) (0, 3, 4)).2.2.2
  have := (total_comm ..).trans (h.dead (0, 1, 3) (0, 1, 2) (0, 3, 4) (0, 3, 4))
  have := (total_comm ..).trans (h.dead (0, 2, 3) (0, 1, 2) (0, 3, 4) (0, 3, 4))
  have := (total_comm ..).trans (h.dead (1, 3, 4) (0, 1, 2) (0, 1, 3) (0, 3, 4))
  have := (total_comm ..).trans (h.perm (0, 1, 3) (0, 1, 2) (0, 3, 4) (2, 3, 4) (0, 1, 2) (1, 2, 4) (0, 1, 3) (0, 3, 4) (-1))
  have := (total_comm ..).trans (h.perm (0, 3, 4) (0, 1, 2) (0, 1, 2) (0, 3, 4) (0, 1, 2) (0, 3, 4) (0, 3, 4) (0, 1, 2) 1)
  have := (total_comm ..).trans (h.perm (0, 3, 4) (0, 1, 2) (1, 2, 3) (0, 3, 4) (0, 1, 2) (1, 3, 4) (0, 3, 4) (0, 1, 2) 1)
  have := h.dead (0, 1, 2) (0, 1, 3) (0, 2, 3) (2, 3, 4)
  have := h.dead (0, 1, 2) (0, 1, 3) (0, 3, 4) (0, 1, 2)
  have := h.dead (0, 1, 2) (0, 1, 4) (0, 3, 4) (0, 1, 2)
  have := h.dead (0, 1, 2) (0, 3, 4) (1, 2, 3) (0, 1, 3)
  have := h.dead (0, 1, 2) (1, 2, 3) (0, 1, 3) (0, 3, 4)
  have := h.perm (0, 1, 2) (0, 1, 3) (0, 2, 4) (2, 3, 4) (0, 1, 2) (1, 2, 4) (0, 1, 3) (0, 3, 4) 1
  have := h.perm (0, 1, 2) (0, 3, 4) (1, 2, 3) (1, 3, 4) (0, 1, 2) (2, 3, 4) (0, 1, 3) (0, 3, 4) 1
  have := h.perm (0, 1, 2) (1, 2, 3) (0, 3, 4) (0, 3, 4) (0, 1, 2) (0, 1, 3) (2, 3, 4) (2, 3, 4) 1
  have := h.perm (3, 0, 1) (3, 2, 4) (0, 1, 2) (0, 3, 4) (0, 1, 2) (0, 3, 4) (1, 2, 3) (0, 1, 4) (-1)
  have := h.perm (3, 0, 2) (3, 1, 4) (0, 1, 2) (0, 3, 4) (0, 1, 2) (0, 3, 4) (1, 2, 3) (0, 1, 4) 1
  have := h.perm (3, 0, 4) (3, 1, 2) (0, 1, 2) (0, 3, 4) (0, 1, 2) (1, 3, 4) (0, 3, 4) (0, 1, 2) (-1)
  push_cast at *; linarith

end IsBalanced

end SteinbergRankThree.Bundles.Number
