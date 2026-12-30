import Mathlib

namespace Maass.HardSubspace₂.Permutations
open Finset Equiv
variable {α κ V : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype V]

theorem exists_greedy [Nonempty V] (r : V → V → Prop) [DecidableRel r] (symm : ∀ v w, r v w → r w v) {d : ℝ} (p : 0 < d)
    (h : ∀ v, #{w | r v w} ≤ d) (l : Fintype.card α * d ≤ Fintype.card V) : ∃ f : α → V, Pairwise fun a b => ¬r (f a) (f b) := by
  classical
  suffices ∀ s : Finset α, ∃ f : α → V, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬r (f a) (f b) by simpa [Pairwise] using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    obtain ⟨f, e⟩ := ih
    have : (#(s.biUnion fun b => {w | r (f b) w}) : ℝ) < #(univ : Finset V) :=
      calc _ ≤ ∑ b ∈ s, (#{w | r (f b) w} : ℝ) := mod_cast card_biUnion_le
        _ ≤ #s * d := by simpa using sum_le_card_nsmul s _ _ fun b _ => h (f b)
        _ < _ := lt_of_lt_of_le (by gcongr; exact card_lt_univ_of_notMem n) l
    obtain ⟨w, -, m⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.1 this)
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at m
    exact ⟨fun b => if b = a then w else f b, by grind⟩

theorem card_ball_le (v : κ → Bool) : (#{w | 16 * hammingDist v w < Fintype.card κ} : ℝ) ≤ (4 / 3) ^ Fintype.card κ := by
  let g (k : κ) (b : Bool) : ℝ := 9 / 8 / if v k ≠ b then (9 / 8) ^ 16 else 1
  calc _ ≤ ∑ w : κ → Bool, ∏ k, g k (w k) := by
        rw [← sum_boole]; refine sum_le_sum fun w _ => ?_
        rw [prod_div_distrib, ← prod_filter, prod_const, prod_const, ← pow_mul]; split_ifs with h
        · exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) h.le)
        · positivity
    _ ≤ _ := by
      rw [← Fintype.prod_sum, ← card_univ, ← prod_const]; gcongr with k
      simp only [g]; cases v k <;> norm_num

theorem pow_le_factorial (q : ℕ) : (q / 3 : ℝ) ^ q ≤ q.factorial := by
  rw [div_pow, div_le_comm₀ (by positivity) (by positivity)]
  refine (Real.pow_div_factorial_le_exp _ q.cast_nonneg q).trans ?_
  rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le

theorem exists_code {r N : ℕ} (h : 8 ≤ Fintype.card κ) (a : Fintype.card α ≤ 2 ^ N) (l : 4 * N ≤ Fintype.card ((Fin r × (κ → Bool)) × κ)) :
    ∃ π : α → Perm (Fin r × (κ → Bool)), (∀ a i, (π a i).1 = i.1) ∧ Pairwise fun a b => Fintype.card ((Fin r × (κ → Bool)) × κ) ≤
      16 * hammingDist (fun k : _ × κ => (π a k.1).2 k.2) fun k => (π b k.1).2 k.2 := by
  set M := Fintype.card ((Fin r × (κ → Bool)) × κ)
  let w (p : Fin r → Perm (κ → Bool)) (k : (Fin r × (κ → Bool)) × κ) := p k.1.1 k.1.2 k.2
  have i : w.Injective := fun p q e => by ext j x k; exact congrFun e ((j, x), k)
  refine (exists_greedy (α := α) (fun p q => 16 * hammingDist (w p) (w q) < M) (fun _ _ => by rw [hammingDist_comm]; exact id)
    (d := (4 / 3) ^ M) (by positivity) (fun p => le_trans ?_ (card_ball_le (w p))) ?_).elim
    fun f e => ⟨fun a => prodCongrRight (f a), fun _ _ => rfl, fun _ _ n => not_lt.1 (e n)⟩
  · exact Nat.cast_le.2 (card_le_card_of_injOn w (fun q m => mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2⟩) i.injOn)
  have q : (5 / 3 : ℝ) ^ Fintype.card κ ≤ (2 ^ Fintype.card κ : ℕ) / 3 := by
    rw [le_div_iff₀ three_pos, Nat.cast_pow, show ((2 : ℕ) : ℝ) = 5 / 3 * (6 / 5) by norm_num, mul_pow]; gcongr
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) h)
  calc _ ≤ ((5 / 4 : ℝ) ^ 4) ^ N * (4 / 3) ^ M := by gcongr; exact (Nat.cast_le.2 a).trans (by push_cast; gcongr; norm_num)
    _ ≤ (5 / 4) ^ M * (4 / 3) ^ M := by rw [← pow_mul]; gcongr; norm_num
    _ = (((5 / 3) ^ Fintype.card κ) ^ 2 ^ Fintype.card κ) ^ r := by rw [← mul_pow, ← pow_mul, ← pow_mul]; norm_num [M]; ring
    _ ≤ ((2 ^ Fintype.card κ).factorial : ℝ) ^ r := by gcongr; exact le_trans (by gcongr) (pow_le_factorial _)
    _ = _ := by simp [Fintype.card_perm]

end Maass.HardSubspace₂.Permutations
