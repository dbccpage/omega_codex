import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.PowerGrowth

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sys

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {B M X : Sys Ω} {N A S Y Z : Ω.Sub Unit} {σ η Λ : ℝ} {j : ℕ}

theorem mul_quot (n : Indep N Y) (a : Indep A Y) : sys N A * sys ⊤ Y = sys N (A ⊔ Y) := by rw [Cut.sys_mul (by indep), inf_top_eq]

def Fills (k : SubField Ω) (Y : Ω.Sub Unit) (σ η : ℝ) (X : Sys Ω) : Prop :=
  ∃ p > 0, ∃ Λ > 0, (1 - rk Y) * (X * sys ⊤ Y).hull k Λ ≤ min (η * Λ) (X.hull k p - σ * p)

variable [Complete Ω]

theorem Fills.exists_sections (h : Fills k Y σ η X) (r : k.Rich) (x : X.Over k F) (m : M.Over k F) (b : B.Over k F) (i : Indep Y Z) (l : 0 ≤ Λ) :
    ∃ N A S : Ω.Sub Unit, sys N A = X * M ∧ k S ∧ S ≤ N ∧ (Indep N Y ∧ Indep A Y ∧ Indep N Z ∧ Indep A Z ∧ Indep S Z) ∧ exc S (A ⊔ Y) ≤ η * exc N A ∧
      max σ 0 * exc N A * (M * B).hull k Λ ≤ exc S A * (sys S A * B).hull k Λ := by
  obtain ⟨p, p0, u, u0, h⟩ := h
  obtain ⟨N, A, rfl, n, a⟩ := Cut.exists_rep X ![Y, Z]
  simp only [Fin.forall_fin_two, Matrix.cons_val] at n a
  obtain ⟨nY, nZ⟩ := n
  obtain ⟨aY, aZ⟩ := a
  have ⟨kN, _, pos⟩ := over_sys.1 x
  obtain ⟨S, s, sZ⟩ : ∃ S, IsMinimiser k u N (A ⊔ Y) S ∧ Indep S Z := ⟨_, isMinimiser kN u0.le _, indep_minimiser u0.le nZ (by indep)⟩
  have le : rawHull k u N (A ⊔ Y) ≤ exc N A * min (η * u) ((sys N A).hull k p - σ * p) := by
    grw [← h, ← mul_assoc, ← Cut.excess_sup_of_indep₃ nY aY, mul_quot nY aY, Cut.excess_mul_hull_eq_rawHull kN u0.le]
  rw [mul_min_of_nonneg _ _ pos.le, le_min_iff, mul_sub, Cut.excess_mul_hull_eq_rawHull kN p0.le] at le
  have big : σ * exc N A ≤ exc S A := le_of_mul_le_mul_left (by linarith [s.corank_le_unnormalisedHull, rawHull_le (N := N) (A := A) p0.le s.mem]) p0
  replace big : max σ 0 * exc N A ≤ exc S A := by simp [max_mul_of_nonneg _ _ pos.le, big, exc_nonneg]
  have small : exc S (A ⊔ Y) ≤ η * exc N A := le_of_mul_le_mul_left (by linarith [s.mul_share_le]) u0
  obtain ⟨P, C, U, -, o, oP, oC, rfl⟩ := M.exists_apart ![N, A, S, Y, Z]
  have oN : On U N := o 0
  have oA : On U A := o 1
  have oS : On U S := o 2
  have oY : On U Y := o 3
  have oZ : On U Z := o 4
  have := (On.indep_compl oY oP).symm
  have := (On.indep_compl oY oC).symm
  have := (On.indep_compl oZ oP).symm
  have := (On.indep_compl oZ oC).symm
  have P0 := exc_nonneg P C
  refine ⟨N ⊓ P, A ⊔ C, S ⊓ P, (sys_mul oN oA oP oC).symm, k.inf s.mem (over_sys.1 m).1, inf_le_inf_right _ s.le, by (repeat' apply And.intro) <;> indep, ?_, ?_⟩
  · grw [sup_right_comm, excess_inf_sup_of_on_compl₂ oS (Class.sup _ oA oY) oP oC, excess_inf_sup_of_on_compl₂ oN oA oP oC, small, mul_assoc]
  have := Sys.hull_nonneg (X := sys P C * B) (k := k) l
  grw [excess_inf_sup_of_on_compl₂ oN oA oP oC, excess_inf_sup_of_on_compl₂ oS oA oP oC, ← mul_assoc, big, ← sys_mul oS oA oP oC]
  obtain z | z := (exc_nonneg S A).eq_or_lt
  · simp [← z]
  gcongr _ * ?_
  rw [mul_assoc, mul_comm (sys S A)]
  exact hull_le_mul r (m.mul b).1 ((isSub_sys s.mem s.le A).over x (by simpa)) l

theorem Fills.hull_le (h : Fills k Y σ η X) (r : k.Rich) (x : X.Over k F) (m : M.Over k F) (b : B.Over k F) (i : Indep Y Z) (lin : Linear k j (sys ⊤ Z) B)
    (l : 0 ≤ Λ) : (1 - rk Z) * max σ 0 * (M * B).hull k Λ ≤ (1 - rk Z) * (X * M).hull k Λ + j * ((1 - rk (Y ⊓ Z)) * (X * M * sys ⊤ (Y ⊓ Z)).hull k Λ -
      (1 - rk Y) * rk Z * (X * M * sys ⊤ Y).hull k Λ - (1 - rk Z) * (X * M).hull k Λ + (1 - rk Y) * Fractions.tail k (X * M * sys ⊤ Y) Λ + Λ * η) := by
  obtain ⟨N, A, S, e, kS, le, ⟨nY, aY, nZ, aZ, sZ⟩, small, big⟩ := h.exists_sections r x m b i l
  have o := x.mul m
  rw [← e] at o ⊢
  have ⟨kN, _, pos⟩ := over_sys.1 o
  obtain ⟨J, min, jZ⟩ : ∃ J, IsMinimiser k Λ N (A ⊔ Y) J ∧ Indep J Z := ⟨_, isMinimiser kN l _, indep_minimiser l nZ (by indep)⟩
  have kT : k (S ⊔ J) := Class.sup _ kS min.mem
  have sub := sup_le le min.le
  have q := sub_nonneg.2 (rk_le_one Z)
  have raw {N Y : Ω.Sub Unit} {Λ} (c : k N) (n : Indep N Y) (a : Indep A Y) (l : 0 ≤ Λ) :
      rawHull k Λ N (A ⊔ Y) = exc N A * (1 - rk Y) * (sys N A * sys ⊤ Y).hull k Λ := by rw [← Cut.excess_sup_of_indep₃ n a, mul_quot n a, Cut.excess_mul_hull_eq_rawHull c l]
  have h₁ : rawHull k Λ (S ⊔ J) (A ⊔ Z) + rawHull k Λ N (A ⊔ Y ⊔ (S ⊔ J)) ≤ rawHull k Λ N (A ⊔ Y ⊓ Z) :=
    le_trans (by gcongr <;> simp) (unnormalisedHull_add_quot kT l sub _)
  have h₂ := unnormalisedHull_le_quot_add (k := k) l N (A ⊔ Y) (S ⊔ J)
  have h₃ : exc (S ⊔ J) (A ⊔ Y) ≤ η * exc N A + exc J (A ⊔ Y) := by
    have := Hulls.excess_submodular₄ S (A ⊔ Y) J (A ⊔ Y)
    rw [sup_idem, inf_idem] at this
    linarith [exc_nonneg (S ⊓ J) (A ⊔ Y)]
  have h₄ := Fractions.share_le min
  have h₅ : rawHull k Λ N A ≤ rawHull k Λ (S ⊔ J) A + rawHull k Λ N (A ⊔ Y) :=
    (rawHull_le_add_excess l N J A).trans (add_le_add (by gcongr; simp) min.corank_le_unnormalisedHull)
  have h₆ : rawHull k Λ (S ⊔ J) A ≤ rawHull k Λ N A := by gcongr
  have h₇ : exc S A * (sys S A * B).hull k Λ ≤ exc (S ⊔ J) A * (sys (S ⊔ J) A * B).hull k Λ := by
    rw [excess_mul_hull_mul kS b l, excess_mul_hull_mul kT b l]
    exact div_le_div_of_nonneg_right (unnormalizedHull_mul_mono l le_sup_left le_rfl B) b.pos.le
  have h₈ : exc (S ⊔ J) A * (sys (S ⊔ J) A * B).hull k Λ ≤ exc (S ⊔ J) A *
      ((sys (S ⊔ J) A).hull k Λ + j * ((sys (S ⊔ J) A * sys ⊤ Z).hull k Λ - (sys (S ⊔ J) A).hull k Λ)) := by
    obtain z | z := (exc_nonneg (S ⊔ J) A).eq_or_lt
    exacts [by simp [← z], mul_le_mul_of_nonneg_left (lin ((isSub_sys kT sub A).over o (by simpa)).top l) z.le]
  rw [raw kT (by indep) aZ l, raw (Y := Y ⊓ Z) kN (by indep) (by indep) l] at h₁
  rw [raw kN nY aY l] at h₂ h₅
  rw [Fractions.unnormalizedTail, raw kN nY aY l, raw kN nY aY (by positivity)] at h₄
  rw [← Cut.excess_mul_hull_eq_rawHull kN l, ← Cut.excess_mul_hull_eq_rawHull kT l] at h₅ h₆
  refine le_of_mul_le_mul_left ?_ pos
  rw [Fractions.tail]
  linear_combination (1 - rk Z) * (big + h₇ + h₈ + h₆) + (j : ℝ) * (h₁ + h₂ + Λ * h₃ + h₄ + (1 - rk Z) * h₅)

end Maass.Varieties.Rate
