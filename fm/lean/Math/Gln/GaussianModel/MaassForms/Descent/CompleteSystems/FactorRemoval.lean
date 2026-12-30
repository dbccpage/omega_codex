import Gln.GaussianModel.MaassForms.Descent.Vanishing
import Gln.GaussianModel.Foundations.Fibres.SortedChains

namespace Maass.Descent.Systems
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places Finset Filter Topology MeasureTheory

variable {Ω : Lin} [World Ω] [Sheaves Ω] {A P K : Ω.Sub Unit}

theorem sheaf_sup_indep (i : Indep A P) (a : Bdl A) (p : Bdl P) : sheaf (A ⊔ P) = sheaf A ⊔ sheaf P := by
  have e : sat (sheaf A ⊔ sheaf P) = A ⊔ P := by simp [a, p]
  rw [← e, sheaf_sat_eq_iff, e, height_sheaf_sup a p, i.ht_sup a p, i.ht_inf a p]; linarith

theorem sheaf_sorted {B : ℕ → Ω.Sub Unit} (b : ∀ i, Bdl (B i)) (h : (∀ i, Neutral (B i)) ∨ Pairwise fun i j => Indep (B i) (B j)) :
    ∀ j r, sheaf (sorted B j r) = sorted (fun i => sheaf (B i)) j r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | j + 1, r + 1 => by
    rw [sorted_succ fun i => sheaf (B i), ← sheaf_sorted b h j, ← sheaf_sorted b h j, ← sheaf_inf (Class.sorted _ fun i _ => b i) (b j)]
    obtain n | i := h
    exacts [sheaf_sup (Class.sorted _ fun i _ => n i) (Class.inf _ (Class.sorted _ fun i _ => n i) (n j)), Fibres.sheaf_sorted_succ b i j r]

variable [Places Ω] {J : Ω.Place → ℝ}

theorem van_sup_left (k : Bdl K) (a : Bdl A) (p : Bdl P) (i : Indep A K) (j : Indep A P) (h : IsIdeal J) :
    van J K (A ⊔ P) = (1 - rk A) * van J K P := by
  have e (F : Ω.Sheaf Unit) (s : Sheaf.Apart (sheaf A) F) v t :
      lenTo (sheaf A ⊔ F) v t = (1 - rk A) * lenTo F v t + lenTo (sheaf A) v t := by
    simp only [lenTo]
    rw [← integral_const_mul, ← integral_add ((integrableOn_sub_tail ..).const_mul _) (integrableOn_sub_tail ..)]
    congr 1; ext; simp [tail_sup s, tail_sheaf, sheafCorank_sheaf a]; ring
  rw [van, van, lenMod_sub h.1, lenMod_sub h.1, ← integral_const_mul, sheaf_sup_indep j a p, sup_left_comm]
  congr 1; ext
  rw [e _ ((apart_sheaf i).sup_right (apart_sheaf j)), e _ (apart_sheaf j)]; ring

theorem sum_van_sorted_le {K P : ℕ → Ω.Sub Unit} (h : IsIdeal J) (k : ∀ i, Neutral (K i)) (a : Bdl A) (p : ∀ i, Bdl (P i))
    (i : ∀ i, Indep A (P i)) (I : Pairwise fun i j => Indep (P i) (P j)) (j) :
    ∑ r ∈ range j, van J (sorted K j (r + 1)) (A ⊔ sorted P j (r + 1)) ≤ ∑ i ∈ range j, van J (K i) (A ⊔ P i) := by
  have s r : Bdl (sorted P j r) := Class.sorted _ fun i _ => p i
  simp only [van_eq h (Class.sup _ a (s _)), van_eq h (Class.sup _ a (p _)), sum_sub_distrib, ← sum_mul]
  refine sub_le_sub (le_trans (sum_le_sum fun r m => lenMod_mono h.1 ?_) (sum_sorted_le (fun _ => True) (lenMod J) (by simp) (by simp)
    (fun _ _ => lenMod_sup_add_inf h.1 _ _) (by simp))) (le_of_eq ?_)
  · rw [sheaf_sup_indep (Indep.sorted fun j _ => (i j).symm).symm a (s _), sheaf_sorted p (.inr I), sheaf_sorted (fun i => (k i).1) (.inl k)]
    simp only [sheaf_sup_indep (i _) a (p _)]
    exact sup_le (sorted_mono (fun _ _ => le_sup_left) _) (sup_le (le_sorted (fun _ _ => le_sup_of_le_right le_sup_left) (mem_range.1 m))
      (sorted_mono (fun _ _ => le_sup_of_le_right le_sup_right) _))
  · rw [← sum_rk_sorted]
    congr 1; refine sum_congr rfl fun r m => congrArg _ ?_
    simpa using sorted_sup_pow (fun j _ => i j) (k := r + 1) (mem_range.1 m)

theorem exists_remove {k : SubField Ω} (n : k.toClass ≤ Neutral) (h : IsIdeal J) (m : k K) (a : Bdl A) (p : Bdl P) (i : Indep A P) {Λ H : ℝ}
    (Λ0 : 0 ≤ Λ) (l : 1 - rk K + Λ * van J K (A ⊔ P) < (1 - rk P) * H) : ∃ K', k K' ∧ 1 - rk K' + Λ * van J K' A < H := by
  have pos (K B : Ω.Sub Unit) : 0 ≤ 1 - rk K + Λ * van J K B := add_nonneg (sub_nonneg.2 (rk_le_one _)) (mul_nonneg Λ0 (van_nonneg h ..))
  have H0 := (pos_of_mul_pos_right ((pos ..).trans_lt l) (sub_nonneg.2 (rk_le_one _))).le
  have J0 := h.integral_nonneg
  contrapose! l
  obtain ⟨S, T, hS, hT, d, oA, oP⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ hS hT hS d
  have key ε (e : ε > 0) : H - ((rk P + ε) * H + ε * (Λ * ∫ v, J v)) ≤ 1 - rk K + Λ * van J K (A ⊔ P) := by
    obtain ⟨j, large, j0⟩ := ((eventually_sum_min_binTail e).and (eventually_gt_atTop 0)).exists
    specialize large (rk P) H (Λ * ∫ v, J v) (rk_nonneg _) (rk_le_one _) H0 (by positivity)
    have ranks := sum_rk_sorted (fun i => perm (g i) K) j
    have errors := sum_van_sorted_le h (fun i => n (k.perm_mem (g i) m)) a (fun i => (subbundle_perm_iff (g i)).2 p) (c.indep_shared oA oP) (c.indep oP oP) j
    have same i : van J (perm (g i) K) (A ⊔ perm (g i) P) = van J K (A ⊔ P) := by
      rw [← van_perm (g i) J K, Hom.map_sup, On.fixed oA (c.fix _)]
    simp only [same, Emb.rk_eq] at ranks errors
    set X := sorted (fun i => perm (g i) K) j
    set B := sorted (fun i => perm (g i) P) j
    have := sum_le_sum fun r (_ : r ∈ range j) => show H - min H (Λ * (∫ v, J v) * binTail (rk P) j (r + 1)) ≤
        1 - rk (X (r + 1)) + Λ * van J (X (r + 1)) (A ⊔ B (r + 1)) by
      have : van J (A ⊔ B (r + 1)) A ≤ binTail (rk P) j (r + 1) * ∫ v, J v := by
        grw [van_le_excess_mul_integral h (Class.sup _ a (Class.sorted _ (by simp [p]))) a, excess_sup_le₂, excess_self₃, excess_le_rk₂, c.rk_sorted oP, zero_add]
      refine sub_le_comm.1 (le_min (by linarith [pos (X (r + 1)) (A ⊔ B (r + 1))]) ?_)
      have t := l (X (r + 1)) (Class.sorted _ fun i _ => k.perm_mem _ m)
      grw [van_triangle h _ (A ⊔ B (r + 1)), this] at t; linarith
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this ranks errors
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 j0)
    linarith [mul_le_mul_of_nonneg_left errors Λ0]
  refine le_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds ?_) (eventually_nhdsWithin_of_forall key)
  exact Continuous.tendsto' (by fun_prop) _ _ (by ring)

end Maass.Descent.Systems
