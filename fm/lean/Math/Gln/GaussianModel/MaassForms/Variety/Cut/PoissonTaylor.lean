import Gln.GaussianModel.MaassForms.Variety.Cut.Systems
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

namespace Maass.Cut
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {α : Type} {k F : SubField Ω} {V X Y C : Sys Ω} {J : α → Ω.Sub Unit} {N A B K : Ω.Sub Unit} {η ε σ P Λ Λ' : ℝ} {j : ℕ}

theorem sys_sup (b : Knife k V J) {u : Finset α} (n : ∀ l ∈ u, Indep N (J l)) (a : ∀ l ∈ u, Indep A (J l)) :
    sys N (A ⊔ u.sup J) = sys N A * V.fill k ^ #u := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons l u m h =>
    rw [forall_mem_cons] at n a
    have i : Indep (J l) (u.sup J) := indep_sup fun _ p => b.indep _ _ (ne_of_mem_of_not_mem p m).symm
    rw [card_cons, pow_succ, ← mul_assoc, ← h n.2 a.2, ← b.copy l, sup_cons, sup_comm (J l)]
    generalize u.sup J = E at i
    rw [Cut.sys_mul (by sites [n.1, a.1]), inf_top_eq, sup_assoc]

variable [Complete Ω]

theorem hull_fill (r : k.Rich) (v : k V.source) (x : k X.source) (m : ℕ) (l : 0 ≤ Λ) : (X * V.fill k ^ m).hull k Λ = (X * V ^ m).hull k Λ := by
  induction m generalizing X with
  | zero => rfl
  | succ m h =>
    rw [pow_succ', ← mul_assoc, h (Sys.source_mem_mul (Y := V.fill k) x (Sys.source_mem_sys.2 k.top)), pow_succ', mul_assoc, mul_left_comm, mul_left_comm X]
    exact ((spans_fill r v).mul_right (Sys.source_mem_mul x (source_pow v m))).hull_eq l

theorem isCut_fill (r : k.Rich) (v : k V.source) (x : k X.source) {m : ℕ} (c : Sys.IsCut k V j η C (X * V.fill k ^ m)) :
    ∃ D, Sys.IsCut k V j η D (X * V ^ m) ∧ D.rank = C.rank ∧ ∀ Λ, 0 ≤ Λ → D.hull k Λ = C.hull k Λ := by
  induction m generalizing X with
  | zero => exact ⟨C, c, rfl, by simp⟩
  | succ m h =>
    rw [pow_succ', ← mul_assoc] at c
    obtain ⟨D, c, e, f⟩ := h (Sys.source_mem_mul x (Sys.source_mem_sys.2 k.top)) c
    rw [mul_assoc, mul_left_comm] at c
    obtain ⟨E, c, e', f'⟩ := ((spans_fill r v).mul_right (Sys.source_mem_mul x (source_pow v m))).isCut c
    exact ⟨E, by rwa [pow_succ', mul_left_comm], e'.trans e, fun Λ l => (f' Λ l).trans (f Λ l)⟩

theorem unnormalisedHull_sup (r : k.Rich) (v : k V.source) (b : Knife k V J) (c : k N) {u : Finset α} (n : ∀ l ∈ u, Indep N (J l))
    (a : ∀ l ∈ u, Indep A (J l)) (l : 0 ≤ Λ) : rawHull k Λ N (A ⊔ u.sup J) = exc N A * V.rank ^ #u * (sys N A * V ^ #u).hull k Λ := by
  rw [← excess_mul_hull_eq_rawHull c l, ← Sys.rank_sys, sys_sup b n a, hull_fill r v (Sys.source_mem_sys.2 c) _ l]
  simp [rank_fill r v]

theorem unnormalisedHull_blade (r : k.Rich) (v : k V.source) (b : Knife k V J) (c : k N) {m} (n : Indep N (J m)) (a : Indep A (J m)) (l : 0 ≤ Λ) :
    rawHull k Λ N (A ⊔ J m) = exc N A * V.rank * (sys N A * V).hull k Λ := by
  simpa using unnormalisedHull_sup (A := A) r v b c (u := {m}) (by simpa) (by simpa) l

theorem poisson_step (c : k N) (m : k K) (n : Indep N B) (a : Indep A B) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') :
    rawHull k Λ (N ⊓ K) A + rawHull k Λ' N (A ⊔ B) ≤ rawHull k (rk B * Λ + (1 - rk B) * Λ') N A + (Λ + Λ') * exc K (A ⊔ B) := by
  have p : 0 ≤ rk B * Λ + (1 - rk B) * Λ' := by have := rk_nonneg B; have := sub_nonneg.2 (rk_le_one B); positivity
  have h := isMinimiser c p A
  have e := Cut.excess_sup_of_indep₃ (indep_minimiser (k := k) p n a) a
  generalize minimiser k _ N A = M at h e
  have u : exc (M ⊓ K) A ≤ rk B * exc M A + exc K (A ⊔ B) := by
    have q : exc (M ⊓ K ⊓ (A ⊔ B)) A ≤ exc (M ⊓ (A ⊔ B)) A := by gcongr; simp
    rw [excess_inf_left_of_le le_sup_left, excess_inf_left_of_le le_sup_left] at q
    linarith [excess_mono₃ (inf_le_right (a := M) (b := K)) (le_refl (A ⊔ B))]
  have w : exc (N ⊓ K) (M ⊓ K) + exc N (M ⊔ K) ≤ exc N M := by
    linarith [Hulls.excess_submodular₄ N M K K, excess_self₃ K, excess_mono₃ (le_sup_left (a := N) (b := K)) (le_refl (M ⊔ K))]
  grw [h.eq, rawHull_le l (k.inf h.mem m), rawHull_le l' (Class.sup _ h.mem m), u, excess_sup_le₂ M K, e]
  linarith

def mean (ε : ℝ) (s : Finset α) (p : Finset α → ℝ) : ℝ := ∑ u ∈ s.powerset, ε ^ #u * (1 - ε) ^ (#s - #u) * p u

theorem mean_mem {p : Finset α → ℝ} (e : ε ∈ Set.Icc 0 1) (s : Finset α) (h : ∀ u, p u ∈ Set.Icc 0 P) : mean ε s p ∈ Set.Icc 0 P :=
  (convex_Icc (𝕜 := ℝ) 0 P).sum_mem (t := s.powerset) (w := fun u => ε ^ #u * (1 - ε) ^ (#s - #u))
    (fun _ _ => by have := e.1; have := sub_nonneg.2 e.2; positivity) (by simp [sum_pow_mul_eq_add_pow]) fun u _ => h u

variable [DecidableEq α]

theorem mean_insert {s : Finset α} {l} (m : l ∉ s) (p) : mean ε (insert l s) p = (1 - ε) * mean ε s p + ε * mean ε s fun u => p (insert l u) := by
  simp only [mean, sum_powerset_insert m, mul_sum, card_insert_of_notMem m]
  congr 1 <;> refine sum_congr rfl fun u h => ?_ <;> rw [mem_powerset] at h
  · rw [Nat.sub_add_comm (card_le_card h)]; ring
  · rw [card_insert_of_notMem (notMem_mono h m), Nat.add_sub_add_right]; ring

theorem sum_split {s : Finset α} {l} (m : l ∉ s) (f : Finset α → Finset α → ℝ) : ∑ u ∈ (insert l s).powerset, f u (insert l s \ u) =
    ∑ u ∈ s.powerset, f u (insert l (s \ u)) + ∑ u ∈ s.powerset, f (insert l u) (s \ u) := by
  rw [sum_powerset_insert m]
  congr 1 <;> refine sum_congr rfl fun u h => congrArg _ ?_ <;> grind

theorem poisson_sum {K : α → Ω.Sub Unit} (b : Knife k V J) (kk : ∀ l, k (K l)) (i : ∀ l m, l ≠ m → Indep (K l) (J m)) (s : Finset α)
    (p : Finset α → ℝ) (c : k N) (n : ∀ l ∈ s, Indep N (J l)) (a : ∀ l ∈ s, Indep A (J l)) (h : ∀ u, p u ∈ Set.Icc 0 P) :
    ∑ u ∈ s.powerset, rawHull k (p u) (N ⊓ (s \ u).inf K) (A ⊔ u.sup J) ≤
      rawHull k (mean V.rank s p) N A + 2 * P * (1 + V.rank) ^ #s * ∑ l ∈ s, exc (K l) (A ⊔ J l) := by
  have e : V.rank ∈ Set.Icc 0 1 := ⟨V.rank_nonneg, V.rank_le_size.trans V.size_le_one⟩
  induction s using Finset.induction generalizing N A p with
  | empty => simp [mean]
  | insert l s m ih =>
    rw [forall_mem_insert] at n a
    have ne {x} (q : x ∈ s) : l ≠ x := (ne_of_mem_of_not_mem q m).symm
    have x := ih p (k.inf c (kk l)) (fun x q => (n.2 x q).inf_left (i _ _ (ne q))) a.2 h
    have y := ih (fun u => p (insert l u)) c n.2 (fun x q => (a.2 x q).sup_left (b.indep _ _ (ne q))) fun _ => h _
    have u := mean_mem e s h
    have v := mean_mem e s fun u => h (insert l u)
    have z := poisson_step c (kk l) n.1 a.1 u.1 v.1
    have f : ∑ x ∈ s, exc (K x) (A ⊔ J l ⊔ J x) = (∑ x ∈ s, exc (K x) (A ⊔ J x)) * V.rank := by
      rw [sum_mul]
      exact sum_congr rfl fun x q => by rw [sup_right_comm, b.excess_sup_eq_mul_rank l (i _ _ (ne q).symm) (a.1.sup_left (b.indep _ _ (ne q).symm))]
    have g : mean V.rank s p + mean V.rank s (fun u => p (insert l u)) ≤ 2 * P * (1 + V.rank) ^ (#s + 1) := by
      nlinarith [u.1, u.2, v.2, one_le_pow₀ (n := #s + 1) (le_add_of_nonneg_right e.1 : 1 ≤ 1 + V.rank)]
    rw [b.rk_eq, sub_sub_cancel] at z
    rw [sum_split m fun u w => rawHull k (p u) (N ⊓ w.inf K) (A ⊔ u.sup J), mean_insert m, sum_insert m, card_insert_of_notMem m]
    simp only [inf_insert, sup_insert, ← inf_assoc, ← sup_assoc]
    rw [f] at y
    linear_combination x + y + z + mul_le_mul_of_nonneg_right g (exc_nonneg (K l) (A ⊔ J l))

theorem poisson (h : Sys.IsCut k V j η C X) (r : k.Rich) (v : k V.source) (x : k X.source) (p : ℕ → ℝ) (l : ∀ m, p m ∈ Set.Icc 0 P) :
    C.rank * ∑ m ∈ range (j + 1), j.choose m * V.rank ^ m * (C * V ^ m).hull k (p m) ≤
      X.rank * (X.hull k (∑ m ∈ range (j + 1), j.choose m * V.rank ^ m * (1 - V.rank) ^ (j - m) * p m) + 2 * P * (1 + V.rank) ^ j * η) := by
  obtain ⟨J, C, N, A, b, h, rfl, rfl⟩ := h
  obtain ⟨K, c, le, i, s⟩ := h.rel
  rw [Sys.source_mem_sys] at x
  have q := poisson_sum b c i univ (p #·) x (fun l _ => h.source l) (fun l _ => h.kernel l) fun _ => l _
  have lo (u : Finset (Fin j)) : exc C A * V.rank ^ #u * (sys C A * V ^ #u).hull k (p #u) ≤ rawHull k (p #u) (N ⊓ (univ \ u).inf K) (A ⊔ u.sup J) := by
    obtain ⟨g, f, o⟩ := exists_off ![N ⊓ (univ \ u).inf K, A] (fun _ : Unit => C) (fun m : u => J m) <| Fin.forall_fin_two.2
      ⟨fun m => (h.source m).inf_left (indep_inf fun l p => (i l m (by grind)).symm).symm, fun m => h.kernel m⟩
    have fa : perm g A = A := f 1
    have e := unnormalisedHull_sup r v b (k.perm_mem g h.const) (fun m p => o () ⟨m, p⟩) (fun m _ => h.kernel m) (l #u).1
    rw [← sys_perm g, ← (perm g).excess_hom_eq, fa, ← e]
    exact unnormalisedHull_mono (l _).1 le_rfl (le_of_le_of_eq ((perm g).le_iff.2 (le_inf h.le (Finset.le_inf fun m _ => le m))) (f 0)) le_rfl
  rw [← excess_mul_hull_eq_rawHull x (mean_mem ⟨V.rank_nonneg, V.rank_le_size.trans V.size_le_one⟩ _ fun _ => l _).1] at q
  have p0 : 0 ≤ P := (l 0).1.trans (l 0).2
  have := V.rank_nonneg
  grw [← sum_le_sum fun u _ => lo u, s, mean, sum_powerset_apply_card fun m => exc C A * V.rank ^ m * (sys C A * V ^ m).hull k (p m),
    sum_powerset_apply_card fun m => V.rank ^ m * (1 - V.rank) ^ (#(univ : Finset (Fin j)) - m) * p m] at q
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Sys.rank_sys, mul_sum, mul_assoc, mul_left_comm _ (exc C A)] at q ⊢
  linarith

omit [DecidableEq α] in
theorem share_minimiser (r : k.Rich) (v : k V.source) (b : Knife k V J) (c : k N) {m} (n : Indep N (J m)) (a : Indep A (J m)) (l : 0 ≤ Λ) (lt : Λ < Λ')
    (h : (sys N A * V).hull k Λ' ≤ (sys N A * V).hull k Λ + σ * (Λ' - Λ)) : exc (minimiser k Λ' N (A ⊔ J m)) (A ⊔ J m) ≤ V.rank * σ * exc N A := by
  have t := (isMinimiser c (l.trans lt.le) (A ⊔ J m)).tangent l
  rw [unnormalisedHull_blade r v b c n a l, unnormalisedHull_blade r v b c n a (l.trans lt.le)] at t
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 lt)
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (exc_nonneg N A) V.rank_nonneg)]

omit [DecidableEq α] in
theorem isCut_minimiser (r : k.Rich) (v : k V.source) (b : Knife k V J) (c : k N) {s : Finset α} (n : ∀ m ∈ s, Indep N (J m))
    (a : ∀ m ∈ s, Indep A (J m)) (l : 0 ≤ Λ) (lt : Λ < Λ') (h : (sys N A * V).hull k Λ' ≤ (sys N A * V).hull k Λ + σ * (Λ' - Λ)) :
    Sys.IsCut k V #s (#s * V.rank * σ) (sys (N ⊓ s.inf fun m => minimiser k Λ' N (A ⊔ J m)) A) (sys N A) := by
  have l' := l.trans lt.le
  have mem (m) := (isMinimiser c l' (A ⊔ J m)).mem
  refine IsCut.sys (α := s) ⟨k.inf c (Class.finsetInf _ fun m _ => mem m), inf_le_left, fun m => n m m.2, fun m => a m m.2, _, fun m => mem m,
    fun m => inf_le_of_right_le (inf_le m.2), fun m x ne => indep_minimiser l' (n x x.2) ((a x x.2).sup_left (b.indep _ _ (by simpa))), ?_⟩
    (b.comp Subtype.val_injective) (by simp)
  exact (sum_le_sum fun (m : s) _ => share_minimiser r v b c (n m m.2) (a m m.2) l lt h).trans (by simp [mul_assoc])

omit [DecidableEq α] in
theorem excess_finsetInf_le₈ (N : Ω.Sub Unit) (s : Finset α) (K : α → Ω.Sub Unit) : exc N (s.inf K) ≤ ∑ l ∈ s, exc N (K l) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons l s _ p => grw [inf_cons, sum_cons, excess_inf_le₂, p]

theorem exists_cut (r : k.Rich) (v : k V.source) (x : k X.source) (j : ℕ) (l : 0 ≤ Λ) (lt : Λ < Λ')
    (h : (X * V).hull k Λ' ≤ (X * V).hull k Λ + σ * (Λ' - Λ)) :
    ∃ C, Sys.IsCut k V j (j * V.rank * σ) C X ∧ X.size - C.size ≤ j * V.rank * (X * V).hull k Λ' * X.rank := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨J, b, i⟩ := exists_knife (Fin j) r v ![N, A]
  rw [Sys.source_mem_sys] at x
  have l' := l.trans lt.le
  refine ⟨_, by simpa only [card_univ, Fintype.card_fin] using isCut_minimiser (A := A) r v b x (s := univ) (fun m _ => i 0 m) (fun m _ => i 1 m) l lt h, ?_⟩
  have e (m) := (isMinimiser x l' (A ⊔ J m)).corank_le_unnormalisedHull.trans (unnormalisedHull_blade r v b x (i 0 m) (i 1 m) l').le
  rw [Sys.size_sys, Sys.size_sys, ← excess_eq_rank_sub_rank_inf₂]
  exact (excess_finsetInf_le₈ ..).trans ((sum_le_sum fun m _ => e m).trans (by simp; linarith))

theorem taylor_sum (J : α → Ω.Sub Unit) (n : k N) (l : 0 ≤ Λ) (s : Finset α) (c : k K) (le : K ≤ N) (A) : rawHull k Λ K A ≤
    ∑ u ∈ s.powerset, rawHull k Λ (K ⊓ (s \ u).inf fun m => minimiser k Λ N (A ⊔ u.sup J ⊔ J m)) (A ⊔ u.sup J) := by
  induction s using Finset.induction generalizing K A with
  | empty => simp
  | insert x s m ih =>
    have h := isMinimiser n l (A ⊔ J x)
    rw [sum_split m fun u w => rawHull k Λ (K ⊓ w.inf fun m => minimiser k Λ N (A ⊔ u.sup J ⊔ J m)) (A ⊔ u.sup J)]
    simp only [inf_insert, sup_insert, ← inf_assoc, ← sup_assoc]
    refine (rawHull_le_add_excess l K (K ⊓ minimiser k Λ N (A ⊔ J x)) A).trans (add_le_add ?_ ?_)
    · refine (ih (k.inf c h.mem) (inf_le_of_left_le le) A).trans (sum_le_sum fun u _ => ?_)
      gcongr
      exact minimiser_mono n n l le_rfl le_rfl (by gcongr; simp)
    · rw [Hulls.excess_self_inf₃]; exact (h.excess_le_rawHull c le).trans (ih c le _)

theorem taylor (r : k.Rich) (v : k V.source) (x : X.Over k F) (j m : ℕ) (l : 0 ≤ Λ) (lt : Λ < Λ') (s : 0 ≤ σ) (f : ℕ → ℝ)
    (h : ∀ i < m, (X * V ^ (i + 1)).hull k Λ' ≤ (X * V ^ (i + 1)).hull k Λ + σ * (Λ' - Λ))
    (le : ∀ i < m, ∀ C, Sys.IsCut k V j ((j + m : ℕ) * V.rank * σ) C (X * V ^ i) → C.rank * C.hull k Λ' ≤ f i * (X * V ^ i).rank) :
    X.hull k Λ' + ∑ i ∈ range m, (j + m).choose i * V.rank ^ i * (Λ' - f i) ≤ (1 + V.rank) ^ (j + m) * Λ' := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨J, b, i⟩ := exists_knife (Fin (j + m)) r v ![N, A]
  have ⟨c, _, pos⟩ := Sys.over_sys.1 x
  have l' := l.trans lt.le
  have v0 := V.rank_nonneg
  let g (i : ℕ) := V.rank ^ i * (Λ' - if i < m then Λ' - f i else 0)
  have t := (taylor_sum J c l' univ c le_rfl A).trans <| sum_le_sum (g := fun u => exc N A * g #u) fun u _ => by
    have e := sys_sup (N := N) (A := A) b (u := u) (fun l _ => i 0 l) fun l _ => i 1 l
    by_cases o : #u < m <;> simp only [g, o, ite_true, ite_false]
    · have q := isCut_minimiser (A := A ⊔ u.sup J) (σ := σ) r v b c (s := univ \ u) (fun l _ => i 0 l)
        (fun l p => (i 1 l).sup_left (indep_sup fun x q => b.indep l x (by grind)).symm) l lt <| by
          have y := Sys.source_mem_mul x.source v
          rw [e, mul_right_comm, hull_fill r v y _ l, hull_fill r v y _ l', mul_assoc, ← pow_succ']
          exact h _ o
      rw [e, card_univ_sdiff, Fintype.card_fin] at q
      obtain ⟨D, d, e, e'⟩ := isCut_fill r v x.source q
      have := le _ o D (d.mono (by gcongr; lia) (by lia))
      rw [e, e' _ l', Sys.rank_sys, excess_mul_hull_eq_rawHull (Sys.source_mem_sys.1 q.isSub.source) l'] at this
      exact this.trans (by simp; linarith)
    · grw [unnormalisedHull_mono l' le_rfl inf_le_left le_rfl, unnormalisedHull_le_mul c l', ← Sys.rank_sys, e]
      simp [rank_fill r v]; linarith
  rw [← mul_sum, ← excess_mul_hull_eq_rawHull c l', mul_le_mul_iff_right₀ pos, sum_powerset_apply_card g] at t
  have e : (range (j + m + 1)).filter (· < m) = range m := by grind
  grw [t, ← e, sum_filter, add_comm 1, add_pow, sum_mul, card_univ, Fintype.card_fin, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by simp only [g]; split <;> simp <;> linarith

end
end Maass.Cut
