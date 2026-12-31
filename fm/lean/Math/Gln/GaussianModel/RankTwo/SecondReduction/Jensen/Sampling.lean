import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

namespace RankTwoForms.Integers.Jensen
open Finset

variable {P ι α : Type*} {μ : ℕ → Weight P} [∀ l, (μ l).IsMean] {s : Finset ι} {x : ι → P → ℝ} {C η : ℝ} {n : ℕ}

theorem exists_sample (c : P → α) (o : 0 < C) (h : ∀ i z, x i z ∈ Set.Icc 0 1) (b : ∀ z, ∑ i ∈ s, x i z ≤ C)
    (small : ∀ l y, (μ l).prob {z | c z = c y} ≤ η) (e : 2 * n ^ 2 * η ≤ 1) :
    ∃ z : ℕ → P, (∀ k < n, ∀ l < k, c (z k) ≠ c (z l)) ∧ ∀ k ≤ n, ∑ i ∈ s, (∑ l ∈ range k, (x i (z l) - μ l (x i))) ^ 2 ≤ 3 * C * k := by
  obtain ⟨y⟩ := (μ 0).nonempty
  have η0 : 0 ≤ η := ((μ 0).prob_nonneg _).trans (small 0 y)
  have bd (i) : Bdd (x i) := .of_mem (h i)
  induction n with
  | zero => exact ⟨fun _ => y, by simp, by simp⟩
  | succ n ih =>
    push_cast at e
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    obtain ⟨z, d, sum⟩ := ih (by nlinarith)
    set S := fun i => ∑ l ∈ range n, (x i (z l) - μ l (x i))
    let Φ y := ∑ i ∈ s, (S i + (x i y - μ n (x i))) ^ 2
    have mean : μ n Φ ≤ 3 * C * n + C := calc
      _ ≤ ∑ i ∈ s, (S i ^ 2 + μ n (x i)) := by
        rw [Weight.map_sum]; gcongr with i
        calc _ ≤ μ n fun y => (S i - μ n (x i)) ^ 2 + (2 * (S i - μ n (x i)) + 1) * x i y := (μ n).mono fun y => by nlinarith [(h i y).1, (h i y).2]
          _ ≤ _ := by simp; nlinarith [sq_nonneg (μ n (x i))]
      _ ≤ _ := by rw [sum_add_distrib, ← Weight.map_sum]; exact add_le_add (sum n le_rfl) ((μ n).le_const b)
    obtain ⟨y, new, le⟩ : ∃ y, (∀ l < n, c y ≠ c (z l)) ∧ Φ y ≤ 3 * C * (n + 1) := by
      by_contra! no
      have m := (μ n).markov (f := Φ) (s := (⋃ l ∈ range n, {y | c y = c (z l)})ᶜ) (fun _ => by positivity) (fun y m => (no y (by simpa using m)).le)
      have u := ((μ n).prob_biUnion_le (range n) _).trans (sum_le_sum fun l _ => small n (z l))
      rw [Weight.prob_compl, Weight.IsMean.mass_eq] at m
      rw [sum_const, card_range, nsmul_eq_mul] at u
      have : (1 - n * η) * (3 * C * (n + 1)) ≤ 3 * C * n + C := le_trans (by gcongr) (m.trans mean)
      nlinarith [mul_le_mul_of_nonneg_left e o.le, show 0 ≤ C * η * (n + 1) by positivity]
    have old {k} (le : k ≤ n) (i) : ∑ l ∈ range k, (x i (Function.update z n y l) - μ l (x i)) = ∑ l ∈ range k, (x i (z l) - μ l (x i)) :=
      sum_congr rfl (by grind)
    refine ⟨Function.update z n y, by grind, fun k l => ?_⟩
    obtain l | rfl := Nat.of_le_succ l
    · simpa only [old l] using sum k l
    · simpa only [sum_range_succ, old le_rfl, Function.update_self, Nat.cast_succ] using le

end RankTwoForms.Integers.Jensen
