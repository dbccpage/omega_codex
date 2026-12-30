import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {α : Type*} [Fintype α] {Λ : ℝ}

theorem unnormalisedHull_mix [Complete Ω] {Q : Partition Ω α} {N A : α → Ω.Sub Unit} (h : k.Rich) (l : 0 ≤ Λ) (q : Q.In k.toClass) (kn : ∀ a, k (N a))
    (n : ∀ a, Q.Off (N a)) (o : ∀ a, Q.Off (A a)) : rawHull k Λ (Q.mix N) (Q.mix A) = ∑ a, rk (Q a) * rawHull k Λ (N a) (A a) := by
  classical
  apply le_antisymm
  · have i (a) := isMinimiser (kn a) l (A a)
    have m (a) : Q.Off (minimiser k Λ (N a) (A a)) := fun b => indep_minimiser l (n a b) (o a b)
    refine (rawHull_le l (q.mix fun a => (i a).mem)).trans_eq ?_
    rw [Q.excess_mix₂ n m, Q.excess_mix₂ m o, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [(i a).eq]; ring
  induction (univ : Finset α) using Finset.cons_induction generalizing A with
  | empty => exact unnormalisedHull_nonneg l
  | cons a s m e =>
    have c := q.mix kn
    grw [sum_cons, ← unnormalisedHull_inf_add_quot (q a) l (Q.mix N)]
    apply add_le_add
    · rw [unnormalisedHull_congr (A' := A a) (k.inf c (q a)) l (by rw [inf_assoc, inf_assoc, inf_comm (Q a), Q.mix_inf_event_unit, inf_comm (Q a)]), Q.mix_inf_event_unit]
      obtain ⟨S, x, y⟩ := n a a
      obtain ⟨T, x', y'⟩ := o a a
      rw [unnormalisedHull_inf_const (S := S ∪ T) h l (kn a) (q a) (On.inl x) (On.inr x') (by sites), mul_comm]
    refine le_trans (sum_congr rfl fun b i => ?_).le ((e (A := fun b => if b = a then ⊤ else A b) fun b => ?_).trans (unnormalisedHull_mono l le_rfl le_rfl (sup_le ?_ ?_)))
    · simp [ne_of_mem_of_not_mem i m]
    · split; exacts [Class.top _, o b]
    · exact Q.mix_mono fun b => by split <;> simp
    · simpa [pow_unit] using Q.inf_le_mix (fun b => if b = a then ⊤ else A b) a

namespace Sys
variable {X M : Sys Ω} {Y : α → Sys Ω} {p : α → ℝ}

namespace IsMix
variable (h : X.IsMix k p Y)
include h

theorem sum_eq (r : 0 < X.rank) : ∑ a, p a = 1 := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  choose n o e w using h
  refine mul_right_cancel₀ r.ne' ?_
  simp only [sum_mul, ← w, ← e]
  simp [Q.excess_mix₂ n o]

theorem nonneg (r : 0 < X.rank) (a) : 0 ≤ p a := by
  obtain ⟨Q, N, A, -, -, h⟩ := h
  exact nonneg_of_mul_nonneg_left ((h a).2.2.2 ▸ mul_nonneg (rk_nonneg _) (rank_nonneg _)) r

theorem «over» (l : k ≤ F) (y : ∀ a, (Y a).Over k F) : X.Over k F := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  choose n o e w using h
  simp only [← e, over_sys] at y
  obtain ⟨a, z⟩ := Q.exists_ne_bot
  refine over_sys.2 ⟨q.mix fun a => (y a).1, Partition.In.mix (fun a => l (q a)) fun a => (y a).2.1, ?_⟩
  rw [Q.excess_mix₂ n o]
  exact sum_pos' (fun _ _ => mul_nonneg (rk_nonneg _) (exc_nonneg ..)) ⟨a, mem_univ a, mul_pos (rk_bot.ge.trans_lt (rk_strictMono z.bot_lt)) (y a).2.2⟩

theorem mul_right (M : Sys Ω) : (X * M).IsMix k p fun a => Y a * M := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  choose n o e w using h
  obtain ⟨P, B, S, -, s, u, v, rfl⟩ := M.exists_apart (Sum.elim Q (Sum.elim N A))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at s
  have i : Q.In (On S) := s.1
  refine ⟨Q, fun a => N a ⊓ P, fun a => A a ⊔ B, q, ?_, fun a => ⟨Class.inf _ (n a) (i.off u), Class.sup _ (o a) (i.off v), ?_, ?_⟩⟩
  · rw [Q.mix_inf_const _ (i.off u), Q.mix_sup_const o (i.off v), sys_mul (i.mix s.2.1) (i.mix s.2.2) u v]
  · simp only [← e, sys_mul (s.2.1 a) (s.2.2 a) u v]
  · simp only [rank_mul, ← mul_assoc, w]

theorem mul_left (M : Sys Ω) : (M * X).IsMix k p fun a => M * Y a := by simpa only [mul_comm M] using h.mul_right M

variable [Complete Ω]

theorem hull (r : k.Rich) (y : ∀ a, k (Y a).source) (z : 0 < X.rank) (l : 0 ≤ Λ) : X.hull k Λ = ∑ a, p a * (Y a).hull k Λ := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  choose n o e w using h
  rw [hull_eq_div, div_eq_iff z.ne', raw_sys_eq_unnormalisedHull, unnormalisedHull_mix r l q (fun a => source_mem_sys.1 (e a ▸ y a)) n o, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_right_comm, ← w, mul_assoc, rank_mul_hull (y a) l, ← e, raw_sys_eq_unnormalisedHull]

theorem hull_mul {F' : SubField Ω} (r : k.Rich) (y : ∀ a, (Y a).Over k F) (m : M.Over k F') (l : 0 ≤ Λ) :
    (X * M).hull k Λ = ∑ a, p a * (Y a * M).hull k Λ :=
  (h.mul_right M).hull r (fun a => ((y a).top.mul m.top).source) ((h.over le_top fun a => (y a).top).mul m.top).pos l

end IsMix

theorem exists_isMix [Complete Ω] (h : k.HasPackings) (y : ∀ a, 0 < (Y a).rank) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1) : ∃ X : Sys Ω, X.IsMix k p Y := by
  choose N A e using fun a => (Y a).exists_rep
  obtain ⟨S, c, o⟩ := exists_on_family (Sum.elim N A)
  have w (a) : 0 ≤ p a / (Y a).rank := div_nonneg (p0 a) (y a).le
  obtain ⟨b, -, z⟩ := exists_lt_of_sum_lt (s := univ) (f := 0) (g := p) (by simp [p1])
  have t : 0 < ∑ a, p a / (Y a).rank := sum_pos' (fun a _ => w a) ⟨b, mem_univ b, div_pos z (y b)⟩
  obtain ⟨Q, r, q, i⟩ := h.exists_partition (fun a => div_nonneg (w a) t.le) (by rw [← sum_div, div_self t.ne']) c
  generalize ∑ a, p a / (Y a).rank = s at t r
  have n (a) : Q.Off (N a) := i.off_compl (o (.inl a))
  have m (a) : Q.Off (A a) := i.off_compl (o (.inr a))
  have f (a) : rk (Q a) * (Y a).rank = p a / s := by have := y a; rw [r]; field_simp
  refine ⟨_, Q, N, A, q, rfl, fun a => ⟨n a, m a, e a, ?_⟩⟩
  rw [rank_sys, Q.excess_mix₂ n m]
  simp only [← rank_sys, e, f, ← sum_div, p1, mul_one_div]

end Sys
end Maass
