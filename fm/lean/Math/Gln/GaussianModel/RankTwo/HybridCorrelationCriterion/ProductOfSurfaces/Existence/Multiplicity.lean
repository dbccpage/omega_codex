import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Absorption

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {Ω : Lin} [Tensor Ω] {k F G : SubField Ω} {X T Z : Sys Ω} {N A M B J K : Ω.Sub Unit} {S : Set Site} {Λ L δ ε : ℝ}

structure KeepsHulls (k F G : SubField Ω) : Prop where
  base : k.Rich
  rich : F.Rich
  le : k ≤ F
  hull {N A : Ω.Sub Unit} {Λ : ℝ} : k N → G A → 0 ≤ Λ → rawHull k Λ N A ≤ rawHull F Λ N A

variable [Complete Ω]

namespace KeepsHulls
variable (h : KeepsHulls k F G)
include h

theorem step (l : 0 ≤ L) (kn : k N) (km : k M) (fa : F A) (gb : G B) (n : On S N) (a : On S A) (m : On Sᶜ M) (b : On Sᶜ B) (c : k K) :
    rawHull k L M B * exc N A ≤ exc (N ⊓ M) (A ⊔ K) + L * exc K (A ⊔ B) := by
  grw [h.hull km gb l, ← unnormalisedHull_inf_sup_const h.rich l (h.le km) (h.le kn) fa m b (by simpa) (by simpa), rawHull_le l (Class.sup _ fa (h.le c))]
  · rw [inf_comm, sup_comm B, show exc (A ⊔ K) (A ⊔ B) = exc K (A ⊔ B) by simp only [exc]; ac_rfl]
  exact exc_nonneg ..

theorem raw_mul_excess_le_raw_mul (l : 0 ≤ Λ) (i : IsMinimiser k L M B J) (g : G (B ⊔ J)) (kn : k X.source) (fa : F X.kernel) :
    X.raw k Λ * exc M J ≤ (sys M (B ⊔ J) * X).raw k (Λ * L) := by
  obtain ⟨N, A, S, m, b, j, -, n, a, rfl⟩ := X.exists_apart₄ M B J J
  rw [← compl_compl S] at m b j
  simp only [Sys.source_mem_sys, Sys.kernel_mem_sys] at kn fa
  rw [mul_comm (sys ..), sys_mul n a m (Class.sup _ b j), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, ← unnormalisedHull_inf_sup_const h.base l kn i.source i.mem n a m j]
  refine le_unnormalisedHull_of_le (k.inf kn i.source) (mul_nonneg l i.nonneg) fun K c le => ?_
  have s := h.step i.nonneg kn i.source fa g n a m (Class.sup _ b j) (Class.sup _ i.mem c)
  rw [i.unnormalisedHull_quot i.source le_rfl le_rfl, ← sup_assoc, exc_sup_eq_sub_of_le le, excess_inf_sup_of_on_compl₂ n a m j,
    show exc (J ⊔ K) (A ⊔ (B ⊔ J)) = exc K (A ⊔ (B ⊔ J)) by simp only [exc]; ac_rfl] at s
  linear_combination rawHull_le (N := N ⊓ M) (A := A ⊔ J) l c + Λ * s

theorem mul_rank_mul_raw_le_raw_mul (l : 0 ≤ Λ) (l' : 0 ≤ L) (kn : k X.source) (km : k T.source) (fa : F X.kernel) (gb : G T.kernel)
    (x : X.raw k Λ = Λ * X.rank) : Λ * X.rank * T.raw k L ≤ (X * T).raw k (Λ * L) := by
  obtain ⟨N, A, M, B, S, -, n, a, m, b, rfl, rfl⟩ := Sys.exists_pair X T
  simp only [Sys.source_mem_sys, Sys.kernel_mem_sys, sys_mul n a m b, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at *
  refine le_unnormalisedHull_of_le (k.inf kn km) (mul_nonneg l l') fun K c le => ?_
  have s := h.step l' kn km fa gb n a m b c
  have t := rawHull_le (N := N ⊓ M) (A := A) l c
  rw [exc_sup_eq_sub_of_le le, excess_inf_eq_mul_rk₂ n a m] at s
  rw [unnormalisedHull_inf_const h.base l kn km n a m, x] at t
  linear_combination t + Λ * s

theorem hull_mul (h' : KeepsHulls k G F) (x : X.Over k F) (t : T.Over k G) (l : 0 ≤ Λ) (l' : 0 ≤ L) : X.hull k Λ * T.hull k L ≤ (X * T).hull k (Λ * L) := by
  simp only [Sys.hull_eq_div, div_mul_div_comm, ← Sys.rank_mul]
  refine div_le_div_of_nonneg_right ?_ (Sys.rank_nonneg _)
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  have i := isMinimiser n l A
  generalize minimiser k Λ N A = J at i
  have lo := h'.raw_mul_excess_le_raw_mul l' i (Class.sup _ a (h.le i.mem)) t.source t.kernel
  have hi := h.mul_rank_mul_raw_le_raw_mul (X := sys J A) l l' (by simpa using i.mem) t.source (by simpa) t.kernel (by simpa using i.unnormalisedHull_self l le_rfl le_rfl)
  rw [mul_comm L] at lo
  rw [Sys.rank_sys] at hi
  rw [Sys.raw_sys_eq_unnormalisedHull, i.eq]
  linear_combination lo + hi + Sys.mul_add_quot i.mem (mul_nonneg l l') i.le A T

end KeepsHulls

theorem hull_mul_le_mul {c : ℝ} (x : X.Over k F) (t : T.Over k F) (l : 0 ≤ Λ) (p : 0 < c) (d : 0 < δ) (h : T.hull k (c / δ) ≤ c) :
    (X * T).hull k (Λ * c) ≤ (X.hull k Λ + δ * Λ) * c := by
  obtain ⟨N, A, M, B, S, -, n, a, m, b, rfl, rfl⟩ := Sys.exists_pair X T
  obtain ⟨kn, -, r⟩ := Sys.over_sys.1 x
  obtain ⟨km, -, s⟩ := Sys.over_sys.1 t
  have i := isMinimiser kn l A
  have j := isMinimiser km (div_pos p d).le B
  rw [Sys.hull_sys, div_le_iff₀ s] at h
  have share : exc (minimiser k (c / δ) M B) B ≤ δ * exc M B := le_of_mul_le_mul_left ((j.mul_share_le.trans h).trans_eq (by field_simp)) (div_pos p d)
  rw [sys_mul n a m b, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n a m b, i.eq]
  grw [unnormalisedHull_inf_sup_le (mul_nonneg l p.le) kn km i.mem j.mem n a (on_minimiser l n a) m b (on_minimiser j.nonneg m b), share, j.corank_le_unnormalisedHull, h]
  exacts [le_of_eq (by field_simp; ring), exc_nonneg .., exc_nonneg ..]

theorem hull_prod_le_prod {α : Type} {s : Finset α} {X : α → Sys Ω} {c : α → ℝ} (x : ∀ a, (X a).Over k F) (l : 0 ≤ Λ) (p : ∀ a, 0 < c a) (d : 0 < δ)
    (h : ∀ a, (X a).hull k (c a / δ) ≤ c a) : (∏ a ∈ s, X a).hull k (Λ * ∏ a ∈ s, c a) ≤ (1 + s.card * δ * Λ) * ∏ a ∈ s, c a := by
  induction s using Finset.cons_induction with
  | empty => simp [Sys.hull_one l]
  | cons a s m ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comm (X a), mul_comm (c a), ← mul_assoc]
    grw [hull_mul_le_mul (.prod fun a _ => x a) (x a) (mul_nonneg l (Finset.prod_pos fun a _ => p a).le) (p a) d (h a), ih]
    exacts [le_of_eq (by simp; ring), (p a).le]

theorem exists_pow_covers (r : k.Rich) (x : X.Over k F) (z : Z.Over k F) (e : 0 < ε)
    (h : ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → X.rank * ((X * M).hull k Λ - M.hull k Λ - ε / 2 * Λ) ≤ (Z * M).hull k Λ - M.hull k Λ) :
    ∃ m, Sys.Covers k ε (Z ^ (m : ℕ)) X := by
  obtain ⟨m, big⟩ := exists_lt_nsmul (mul_pos x.pos (half_pos e)) 1
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at big))
  refine ⟨m, fun M o Λ l => le_of_mul_le_mul_left ?_ (mul_pos m0 x.pos)⟩
  have os (s : ℕ) := (z.top.pow s).mul o
  have := Finset.card_nsmul_le_sum (.range m) (fun s => (Z ^ (s + 1) * M).hull k Λ - (Z ^ s * M).hull k Λ)
    (X.rank * ((X * M).hull k Λ - (Z ^ m * M).hull k Λ - ε / 2 * Λ)) fun s i => by
      obtain ⟨t, rfl⟩ := exists_add_of_le (Finset.mem_range.1 i).le
      rw [pow_succ', mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub ?_ ?_) _) x.pos.le) (h _ (os s) Λ l)
      · exact (Sys.hull_le_mul r (x.top.mul o).source (z.pow s) l).trans_eq (by ac_rfl)
      · exact (Sys.hull_le_mul r (os s).source (z.pow t) l).trans_eq (by rw [pow_add]; ac_rfl)
  rw [Finset.sum_range_sub fun s => (Z ^ s * M).hull k Λ, Finset.card_range] at this
  rw [nsmul_eq_mul] at this big
  linear_combination this + (os m).hull_le l + (Z ^ 0 * M).hull_nonneg (k := k) l + Λ * big.le

end RankTwoForms.Hybrid
