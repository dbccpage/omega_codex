import Gln.GaussianModel.Foundations.Moduli.Matrices.Tables
import Gln.GaussianModel.Foundations.Classes.Main

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Set

structure Geometry (F : Type) [Field F] (α : Type) [Lattice α] [OrderBot α] [RankLattice α] where
  (u r : ℝ)
  X : F × F → ℝ → α
  D : Fˣ × F → ℝ → α
  pos : 0 < u
  anti_X (x) : Antitone (X x)
  anti_D (l) : Antitone (D l)
  top (x l) : X x 0 = D l 0
  on (j) {a c} : a ∈ Icc 0 1 → c ∈ Icc 0 1 → rk (X (point 0 j) a ⊓ D j.1 c) = r + u * ((1 - c) ^ 2 - (max a c - c) ^ 2)
  off (j c) {d} : d ≠ 0 → rk (X (point d j) (1 - c) ⊓ D j.1 c) = r

namespace Geometry
variable {F : Type} [Field F] {α : Type} [Lattice α] [OrderBot α] [RankLattice α] (G : Geometry F α) {a c : ℝ}

theorem rk_X (x) (h : a ∈ Icc 0 1) : rk (G.X x a) = G.r + G.u * (1 - a ^ 2) := by
  simpa [point, ← G.top x, G.anti_X x h.1, h.1] using G.on ((1, x.1 - x.2), x.2) h (c := 0) (by simp)

theorem rk_D (l) (h : c ∈ Icc 0 1) : rk (G.D l c) = G.r + G.u * (1 - c) ^ 2 := by
  simpa [G.top _ l, G.anti_D l h.1, h.1] using G.on (l, 0) (a := 0) (by simp) h

theorem off_le (j) (ha : a ∈ Icc 0 1) (hc : c ∈ Icc 0 1) : rk (G.X (point 1 j) a ⊓ G.D j.1 c) ≤ G.r + G.u * (max a (1 - c) ^ 2 - a ^ 2) := by
  grw [rk_le_rk_add_excess _ (G.X (point 1 j) (1 - c) ⊓ G.D j.1 c), excess_inf_right_le, G.off j c one_ne_zero, excess_eq_rank_sub_rank_inf₂, ← (G.anti_X _).map_sup, G.rk_X _ ha,
    G.rk_X _ (by grind)]
  linarith

variable [Fintype F] [DecidableEq F]

theorem not_ordinary {L : Lin} [Ranked L] {ι : Type} [Finite ι] (G : Geometry F (L.Sub ι)) (h : 7 ≤ Fintype.card F) : ¬Ordinary (⊤ : Class L) := by
  intro o
  let y (x) (k : Fin 3) := G.X x ((k + 1) / 3)
  let z (l) (k : Fin 3) := G.D l (k / 3)
  have ay (x) : Antitone (y x) := fun _ _ l => G.anti_X x (by gcongr; exact l)
  have az (x) : Antitone (z x) := fun _ _ l => G.anti_D x (by gcongr; exact l)
  have s : 0 ≤ slack (fun a b => rk (a ⊓ b)) 1 y z 1 :=
    slack_nonneg_of_mem (w := 1) (y := fun x k => (Sum.inl x, k)) (z := fun l k => (Sum.inr l, k))
      (o (fun i : _ × Fin 3 => Sum.elim y z i.1 i.2) fun _ => trivial) (by simp) (by
        rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) k i l
        exacts [by simp [ay x l], by simp [az x l]]) (1 : F)
  have my (k : Fin 3) : ((k + 1) / 3 : ℝ) ∈ Icc 0 1 := by fin_cases k <;> norm_num
  have mz (k : Fin 3) : (k / 3 : ℝ) ∈ Icc 0 1 := by fin_cases k <;> norm_num
  have yy (x) : dot (fun a b => rk (a ⊓ b)) 1 (y x) (y x) = 9 * G.r + 23 / 9 * G.u := by
    simp only [dot, y, ← (G.anti_X x).map_sup, fun k l => G.rk_X x (max_rec' (· ∈ Icc 0 1) (my k) (my l)), Fin.sum_univ_three]; norm_num; ring
  have zz (x) : dot (fun a b => rk (a ⊓ b)) 1 (z x) (z x) = 9 * G.r + 26 / 9 * G.u := by
    simp only [dot, z, ← (G.anti_D x).map_sup, fun k l => G.rk_D x (max_rec' (· ∈ Icc 0 1) (mz k) (mz l)), Fin.sum_univ_three]; norm_num; ring
  have near (j) : sqDist (fun a b => rk (a ⊓ b)) 1 (y (point 0 j)) (z j.1) = 5 / 9 * G.u := by
    rw [sqDist, yy, zz]; simp only [dot, y, z, G.on j (my _) (mz _), Fin.sum_univ_three]; norm_num; ring
  have far (j) : 17 / 9 * G.u ≤ sqDist (fun a b => rk (a ⊓ b)) 1 (y (point 1 j)) (z j.1) := by
    have le (k l) := G.off_le j (my k) (mz l)
    rw [sqDist, yy, zz]; simp only [dot, y, z, Pi.one_apply, one_mul]
    grw [le]; simp only [Fin.sum_univ_three]; norm_num; linarith
  have l : lam F < (17 / 7)⁻¹ := by
    have : (6 : ℝ) ≤ Fintype.card Fˣ := by rw [Fintype.card_units]; exact_mod_cast Nat.le_sub_one_of_lt h
    exact inv_strictAnti₀ (by simp) (Real.lt_sqrt_of_sq_lt (by linarith))
  rw [slack, Finset.mul_sum, sub_nonneg] at s
  exact s.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by nlinarith [near j, far j, G.pos])

end Geometry
end GaussianFoundations.Moduli.Matrices
